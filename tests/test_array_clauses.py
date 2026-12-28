"""Preserve each original clause and its side, including during replay."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from test_indexed_arithmetic import CASES, update
from ap import contracts, kernel, native_fill, planner, verified
from ap.core import Project
from ap.frontends import adapters

CELL = "each(values, start, stop)"


class ClauseTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def example(self, lang, sign, *clauses):
        name, symbol = CASES[lang]
        raw = update(lang, sign)
        (self.db.root / name).write_bytes(raw)
        *_, domain, claim = native_fill.inspect_fill(raw, lang, symbol)
        return name, symbol, claim, domain[:-1]+list(clauses)

    def test_clauses_domain(self):
        for lang in CASES:
            args = self.example(lang, "*=", "value > -1", f"0 <= {CELL}", "value <= 10",
                                f"{CELL} < 256", "value == 4")
            name, symbol, claim, rules = args
            raw = (self.db.root / name).read_bytes()
            parsed = native_fill.prepare(raw, lang, symbol, claim, rules)
            self.assertEqual(native_fill.element_bounds(parsed, rules), (0, 255, 4, 4))
            for extra in ["value > 4", f"256 <= {CELL}"]:
                with patch.object(kernel, "check_lean_module") as check:
                    report = verified.check(self.db, name, symbol, claim, rules+[extra])
                    self.assertEqual(report.get("category"), "inconsistent_array_range")
                    self.assertEqual(report["status"], "proof_withheld")
                    self.assertFalse({"proof", "proposed_requires", "counterexample"} & report.keys())
                    check.assert_not_called()
            for wrong in [rules[1:], rules+["stop < 10"], rules+["each(values, 0, stop) >= 0"],
                          rules+[f"value <= {i}" for i in range(10, 19)]]:
                with self.assertRaises(ValueError):
                    native_fill.prepare(raw, lang, symbol, claim, wrong)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_clauses_source(self):
        for lang, op, clauses in [
            ("rust", "*=", ["0 <= value", "value < 2"]),
            ("java", "-=", [f"-2 < {CELL}", f"{CELL} < 0"]),
            ("cpp", "+=", ["value <= 0", f"{CELL} >= 0", "value >= -100", f"{CELL} < 256"]),
            ("c", "= values[i] *", [f"0 <= {CELL} <= 255", "value <= 2", "value >= -2"]),
        ]:
            args = self.example(lang, op, *clauses)
            result = verified.check(self.db, *args)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertEqual(result["requires"], args[-1])
            self.assertIn("clausesNormalize", result["proof"]["theorem"])
            self.assertNotIn("proposed_requires", result)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_clauses_infer(self):
        args = self.example("java", "-=", "value >= 0", "value < 256")
        report = verified.check(self.db, *args)
        self.assertEqual(report["status"], "proof_withheld")
        self.assertEqual(report.get("proposed_requires"),
                         args[-1]+[f"-2147483393 <= {CELL} <= 2147483647"], report.get("reason"))
        self.assertEqual(report["range_proof"]["status"], "kernel_checked")
        self.assertNotIn("save_args", report)
        report["range_proof"].pop("theorem")
        path = self.db.root / "proposal.json"
        path.write_text(json.dumps(report))
        self.assertIn("replay", verified.check(self.db, *args, replay_path=path.name))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_clauses_fault(self):
        args = self.example("c", "+=", f"{CELL} >= 0", "value > 0", f"2147483647 <= {CELL}", "value <= 2")
        report = verified.check(self.db, *args)
        self.assertEqual(report["status"], "proof_withheld")
        self.assertEqual(report.get("counterexample_check"), "kernel_checked", report.get("counterexample_reason"))
        self.assertEqual(report["arithmetic_example"], dict(element=2147483647, operand=1, result=2147483648))
        report["counterexample_proof"].pop("theorem")
        path = self.db.root / "counterexample.json"
        path.write_text(json.dumps(report))
        self.assertIn("replay", verified.check(self.db, *args, replay_path=path.name))
        changed = args[-1][:-2]+args[-1][-2:][::-1]
        self.assertNotIn("replay", verified.check(self.db, *args[:-1], changed, replay_path=path.name))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_clauses_drift(self):
        name, symbol, claim, rules = self.example("rust", "*=", "value >= 0", "value <= 2")
        raw = (self.db.root / name).read_bytes()
        parsed = native_fill.inspect_fill(raw, "rust", symbol)
        with patch.object(native_fill, "element_bounds", return_value=(-2147483648, 2147483647, 0, 1)):
            cert = native_fill.module(raw, "rust", symbol, claim, rules, parsed)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(*cert)
        rules[-1] = "value < 2"
        text, names = native_fill.module(raw, "rust", symbol, claim, rules, parsed)
        for changed in [text.replace("(false, (.compare .ge", "(true, (.compare .ge"),
                        text.replace(str(list(b"value < 2")), str(list(b"value < 3")))]:
            self.assertNotEqual(text, changed)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(changed, names)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_clauses_append(self):
        name, symbol, claim, rules = self.example("rust", "*=", "value >= 0")
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, symbol, requires=rules, ensures=[claim])
        contracts.specify(self.db, name, symbol, requires=["value < 2"])
        plan = planner.source_plan(self.db, name, symbol, claim)
        self.assertEqual(plan["assumptions"], rules+["value < 2"])
        result = contracts.save_proof(self.db, **plan["certify_args"])
        self.assertTrue(result.get("saved"), result.get("reason"))
        contracts.replay_lean.cache_clear()
        self.assertEqual(contracts.state(contracts.load(self.db, name)["units"][symbol]), "checked")
        contracts.specify(self.db, name, symbol, requires=["value >= 2"])
        self.assertNotEqual(contracts.state(contracts.load(self.db, name)["units"][symbol]), "checked")
