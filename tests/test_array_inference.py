"""A proof for an inferred domain never silently discharges the original claim."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from test_indexed_arithmetic import CASES, update
from ap import array_inference, contracts, kernel, native_fill, planner, verified
from ap.core import Project
from ap.frontends import adapters


class ArrayInferenceTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def example(self, lang, op, rule):
        name, symbol = CASES[lang]
        raw = update(lang, op)
        (self.db.root / name).write_bytes(raw)
        *_, domain, claim = native_fill.inspect_fill(raw, lang, symbol)
        return name, symbol, claim, domain[:-1]+[rule]

    def test_widest_inputs(self):
        low, high = -(2**31), 2**31-1
        for op in ("add", "sub", "mul"):
            for missing in (True, False):
                for l, h in [(low, high), (low, low), (-1, 1), (0, 0), (1, high), (-15, -2), (2, 37)]:
                    a, b = array_inference.widest(op, missing, l, h)
                    for x in (a-1, a, b, b+1, 0):
                        safe = low <= x <= high
                        for y in [l, (l+h)//2, h]:
                            v, k = (x, y) if missing else (y, x)
                            safe &= low <= {"add": v+k, "sub": v-k, "mul": v*k}[op] <= high
                        self.assertEqual(safe, a <= x <= b, (op, missing, l, h, x))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_widest_source(self):
        cell = "each(values, start, stop)"
        for lang, sign, known, extra in [
            ("rust", "*=", f"0 <= {cell} < 256", "-8421504 <= value <= 8421504"),
            ("cpp", "*=", "value == -2", f"-1073741823 <= {cell} <= 1073741824"),
            ("java", "-=", "-128 <= value < 128", f"-2147483521 <= {cell} <= 2147483519"),
            ("c", "+=", f"{cell} == 1", "-2147483648 <= value <= 2147483646"),
            ("c", "-=", f"-2147483648 <= {cell} <= 2147483647", "0 <= value <= 0"),
        ]:
            with self.subTest(lang=lang, sign=sign):
                name, symbol, _, rules = self.example(lang, sign, known)
                report = verified.check(self.db, name, symbol, None, rules)
                self.assertEqual(report["status"], "proof_withheld")
                self.assertEqual(report.get("category"), "missing_array_range", report.get("reason"))
                self.assertEqual(report["range_proof"]["status"], "kernel_checked")
                self.assertIn("checkedWidest", report["range_proof"]["theorem"])
                self.assertEqual(report["requires"], rules)
                self.assertEqual(report["proposed_requires"], rules+[extra])
                self.assertFalse({"proof", "save_args", "counterexample"} & report.keys())

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_widest_stored(self):
        name, symbol, claim, rules = self.example("rust", "*=", "value == -1")
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, symbol, requires=rules, ensures=[claim])
        record = contracts.file_for(self.db, name)
        before = record.read_bytes()
        plan = planner.source_plan(self.db, name, symbol, claim)
        result = contracts.source_proof(self.db, **plan["certify_args"])
        self.assertEqual(result.get("inferred_requirement"),
                         "-2147483647 <= each(values, start, stop) <= 2147483647", result.get("reason"))
        self.assertNotIn("save_args", result)
        self.assertEqual(record.read_bytes(), before)
        contracts.specify(self.db, name, symbol, requires=[result["inferred_requirement"]])
        plan = planner.source_plan(self.db, name, symbol, claim)
        self.assertEqual(plan["assumptions"], result["proposed_requires"])
        saved = contracts.save_proof(self.db, **plan["certify_args"])
        self.assertTrue(saved.get("saved"), saved.get("reason"))
        contracts.replay_lean.cache_clear()
        self.assertEqual(contracts.state(contracts.load(self.db, name)["units"][symbol]), "checked")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_widest_drift(self):
        name, symbol, _, rules = self.example("rust", "*=", "value == 2")
        raw = (self.db.root / name).read_bytes()
        parsed = native_fill.inspect_fill(raw, "rust", symbol)
        # Safe, but excludes many valid elements. A safety-only check would pass.
        narrower = rules+["0 <= each(values, start, stop) <= 1"]
        cert = array_inference.module(raw, "rust", symbol, parsed, narrower, True)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(*cert)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_widest_replay(self):
        # Adding zero now needs no extra rule. Reconstruct the former proposal
        # to ensure it can still be replayed without upgrading its assurance.
        args = self.example("c", "+=", "value == 0")
        name, symbol, _, rules = args
        raw = (self.db.root / name).read_bytes()
        parsed = native_fill.inspect_fill(raw, "c", symbol)
        result = array_inference.report(raw, "c", symbol, parsed, rules, array_inference.proposal(parsed, rules))
        path = self.db.root / "proposal.json"

        def replay(report):
            path.write_text(json.dumps(report))
            return verified.check(self.db, *args, replay_path=path.name)

        result["range_proof"].pop("theorem")
        checked = replay(result)
        self.assertIn("replay", checked, checked.get("reason"))
        self.assertEqual(checked["status"], "proof_withheld")
        self.assertNotIn("save_args", checked)
        for change in [dict(status="kernel_checked"), dict(inferred_requirement="True"),
                       dict(proposed_requires=args[-1]), dict(save_args={}),
                       dict(range_proof=dict(result["range_proof"], theorem="untrusted"))]:
            altered = replay(dict(result, **change))
            self.assertNotIn("replay", altered)
            self.assertNotIn("range_proof", altered)

    def test_widest_unavailable(self):
        args = self.example("java", "+=", "value == 4")
        name, symbol, claim, rules = args
        with patch.object(kernel, "check_lean_module", side_effect=kernel.CheckerUnavailable("offline")):
            report = verified.check(self.db, *args)
            self.assertEqual(report["status"], "proof_withheld")
            self.assertNotIn("range_proof", report)
            self.assertNotIn("inferred_requirement", report)
        with patch.object(kernel, "check_lean_module") as checker:
            for wrong, supplied in [(claim, rules[1:]), (claim, rules+["value == 5"]),
                                    (claim.replace("add_range", "sub_range"), rules)]:
                self.assertNotIn("range_proof", verified.check(self.db, name, symbol, wrong, supplied))
            checker.assert_not_called()
        with patch.object(kernel, "check_lean_module",
                          side_effect=lambda *_: (self.db.root / name).write_bytes(b"")):
            changed = verified.check(self.db, *args)
            self.assertNotIn("range_proof", changed)
            self.assertIn("changed", changed["reason"])
