"""One-sided signed comparisons must retain the declared type, spelling and input slot."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from test_indexed_arithmetic import CASES, update
from ap import contracts, kernel, native_fill, planner, verified
from ap.core import Project
from ap.frontends import adapters


class HalfBoundsTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def example(self, lang, sign, *conditions):
        name, symbol = CASES[lang]
        raw = update(lang, sign)
        (self.db.root / name).write_bytes(raw)
        *_, domain, claim = native_fill.inspect_fill(raw, lang, symbol)
        return name, symbol, claim, domain[:-1]+list(conditions)

    def test_half_forms(self):
        lo, hi = -2147483648, 2147483647
        for op, expected, reversed_bounds in [
            ("<", (lo, 2), (4, hi)), ("<=", (lo, 3), (3, hi)),
            (">", (4, hi), (lo, 2)), (">=", (3, hi), (lo, 3)),
        ]:
            self.assertEqual(native_fill.input_interval(f"value {op} 3", "value").bounds, expected)
            self.assertEqual(native_fill.input_interval(f"3 {op} value", "value").bounds, reversed_bounds)
        for rule in ["0 < value and value <= 0", "value > 2147483647", "value < -2147483648",
                     "value >= -0", "value <= 03", "value < 2 or True", "value < 2 and other > 0",
                     " and ".join(["value > 0"]*9), "value < 0\n", "value < 1; pass"]:
            with self.assertRaises(ValueError):
                native_fill.input_interval(rule, "value")
        rules = ["value > -2147483649", "2147483648 > value"] * 4
        self.assertEqual(native_fill.input_interval(" and ".join(rules), "value").bounds, (lo, hi))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_half_source(self):
        cell = "each(values, start, stop)"
        for lang, op, conditions in [
            ("rust", "*=", ["value >= 0 and 2 > value"]),
            ("cpp", "+=", ["value <= 0", f"0 <= {cell}"]),
            ("c", "-=", [f"{cell} >= 0", "value > -1"]),
            ("java", "*=", [f"{cell} < 2 and -1 < {cell}"]),
            ("rust", "*=", ["2147483648 > value", f"{cell} == 1"]),
        ]:
            with self.subTest(lang=lang, conditions=conditions):
                args = self.example(lang, op, *conditions)
                result = verified.check(self.db, *args)
                self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
                self.assertEqual(result["requires"], args[-1])
                self.assertIn("signedNormalize", result["proof"]["theorem"])
                self.assertEqual(result["end_to_end"], "not established")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_half_fault(self):
        args = self.example("c", "+=", "2147483647 <= each(values, start, stop)", "value > 0")
        report = verified.check(self.db, *args)
        self.assertEqual(report["status"], "proof_withheld")
        self.assertEqual(report.get("counterexample_check"), "kernel_checked", report.get("counterexample_reason"))
        self.assertEqual(report["arithmetic_example"], dict(element=2147483647, operand=1, result=2147483648))
        report["counterexample_proof"].pop("theorem")
        path = self.db.root / "fault.json"
        path.write_text(json.dumps(report))
        self.assertIn("replay", verified.check(self.db, *args, replay_path=path.name))
        changed = args[-1][:-1]+["value > 1"]
        self.assertNotIn("replay", verified.check(self.db, *args[:-1], changed, replay_path=path.name))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_half_inference(self):
        args = self.example("java", "-=", "value >= 0")
        result = verified.check(self.db, *args)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertEqual(result.get("inferred_requirement"),
                         "-1 <= each(values, start, stop) <= 2147483647", result.get("reason"))
        self.assertEqual(result["range_proof"]["status"], "kernel_checked")
        self.assertNotIn("save_args", result)
        with patch.object(kernel, "check_lean_module", side_effect=kernel.CheckerUnavailable("offline")):
            failed = verified.check(self.db, *args)
            self.assertNotIn("range_proof", failed)
            self.assertNotIn("inferred_requirement", failed)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_half_drift(self):
        name, symbol, claim, rules = self.example("rust", "*=", "value >= 0 and value <= 2")
        raw = (self.db.root / name).read_bytes()
        parsed = native_fill.inspect_fill(raw, "rust", symbol)
        # A broken parser excludes the permitted multiplier 2.
        with patch.object(native_fill, "element_bounds", return_value=(-2147483648, 2147483647, 0, 1)):
            cert = native_fill.module(raw, "rust", symbol, claim, rules, parsed)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(*cert)
        rules[-1] = "value >= 0 and value < 2"
        text, names = native_fill.module(raw, "rust", symbol, claim, rules, parsed)
        changed = text.replace(str(list(rules[-1].encode())), str(list(b"value >= 0 and value < 3")))
        self.assertNotEqual(text, changed)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(changed, names)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_half_stored(self):
        name, symbol, claim, rules = self.example("cpp", "+=", "value <= 0", "each(values, start, stop) >= 0")
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, symbol, requires=rules, ensures=[claim])
        plan = planner.source_plan(self.db, name, symbol, claim)
        saved = contracts.save_proof(self.db, **plan["certify_args"])
        self.assertTrue(saved.get("saved"), saved.get("reason"))
        contracts.replay_lean.cache_clear()
        self.assertEqual(contracts.state(contracts.load(self.db, name)["units"][symbol]), "checked")
