"""An overflow can suggest a checked safe subset without proving the original claim."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from test_indexed_arithmetic import CASES, update
from ap import kernel, native_fill, pair_repair, related_inputs, verified
from ap.core import Project
from ap.frontends import adapters

CELL = "each(values, start, stop)"


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class RepairTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def example(self, lang, sign, *clauses):
        name, symbol = CASES[lang]
        raw = update(lang, sign)
        (self.db.root / name).write_bytes(raw)
        parsed = native_fill.inspect_fill(raw, lang, symbol)
        return name, symbol, parsed[-1], parsed[-2][:-1]+list(clauses)

    def test_repair_exact(self):
        for lang, sign, clauses, expected in [
            ("c", "+=", ["value >= 0", f"{CELL} <= 2147483648 - value"],
             [f"{CELL} <= 2147483647 - value"]),
            ("cpp", "-=", ["value >= 0", f"{CELL} >= value - 2147483649"],
             [f"{CELL} >= -2147483648 + value"]),
            ("java", "= values[i] +", [f"-2147483648 <= {CELL} <= 2147483647", "-10 <= value <= 10"],
             [f"{CELL} >= -2147483648 - value", f"{CELL} <= 2147483647 - value"]),
        ]:
            args = self.example(lang, sign, *clauses)
            original = args[-1].copy()
            result = verified.check(self.db, *args)
            self.assertEqual(result["status"], "proof_withheld")
            self.assertEqual(result["counterexample_check"], "kernel_checked")
            self.assertEqual(result["requires"], original)
            self.assertFalse({"proof", "save_args", "proposed_requires"} & result.keys())
            subset = result["safe_subset"]
            self.assertEqual(subset["append_requires"], expected)
            self.assertEqual(subset["caller_check"], "unchecked")
            self.assertEqual(subset["check"], "kernel_checked")
            accepted = verified.check(self.db, *args[:-1], original+expected)
            self.assertEqual(accepted["status"], "kernel_checked", accepted.get("reason"))

    def test_repair_replay(self):
        args = self.example("rust", "+=", "value >= 0", f"{CELL} <= 2147483648 - value")
        result = verified.check(self.db, *args)
        result["counterexample_proof"].pop("theorem")
        path = self.db.root / "failure.json"
        for edit in [None, {"caller_check": "kernel_checked"}, {"append_requires": ["value == 0"]},
                     {"theorem_sha256": "0"*64}, "legacy"]:
            report = copy.deepcopy(result)
            if edit == "legacy":
                report.pop("safe_subset")
            elif edit:
                report["safe_subset"].update(edit)
            path.write_text(json.dumps(report))
            replay = verified.check(self.db, *args, replay_path=path.name)
            self.assertEqual("replay" in replay, not edit or edit == "legacy", edit)
            self.assertEqual(replay["status"], "proof_withheld")
            if edit:
                self.assertNotIn("safe_subset", replay)

    def test_repair_limits(self):
        args = self.example("rust", "-=", f"{CELL} == -2147483648", "value == 1")
        result = verified.check(self.db, *args)
        self.assertEqual(result["counterexample_check"], "kernel_checked")
        self.assertNotIn("safe_subset", result)
        args = self.example("rust", "-=", f"{CELL} >= value - 2147483649", "value >= 0")
        with patch.object(pair_repair, "suggestion", side_effect=ValueError("checker unavailable")):
            result = verified.check(self.db, *args)
        self.assertEqual(result["counterexample_check"], "kernel_checked")
        self.assertNotIn("safe_subset", result)

    def test_repair_drift(self):
        # A stricter condition can prove safety while silently excluding valid callers.
        _, sym, _, rules = self.example("rust", "-=", f"{CELL} >= value - 2147483649", "value >= 0")
        raw = update("rust", "-=")
        parsed = native_fill.inspect_fill(raw, "rust", sym)
        extra = [f"{CELL} >= value"]
        problem = related_inputs.analyze(parsed, rules + extra)
        self.assertIsNone(problem.fault)
        text, names = pair_repair.module(raw, "rust", sym, parsed, rules, extra, problem)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(text, names)
