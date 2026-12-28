"""An unsafe arithmetic domain can have a checked witness, never a positive receipt."""
import tempfile
from pathlib import Path
import unittest
from unittest.mock import patch

from test_arm_adjust import OBJECTS
from test_indexed_arithmetic import CASES, update
from ap import arm_object, contracts, jvm_array, kernel, native_fill, planner, verified
from ap.core import Project
from ap.frontends import adapters


class OverflowTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def example(self, lang, op, mode, x, v):
        name, symbol = CASES[lang]
        raw = update(lang, op, mode)
        (self.db.root / name).write_bytes(raw)
        *_, rules, claim = native_fill.inspect_fill(raw, lang, symbol)
        lo = "start" if mode == "interval" else "0"
        hi = "len(values)" if mode == "whole" else "stop"
        rules = rules[:-1]+[f"{x} <= each(values, {lo}, {hi}) <= {x}", f"{v} <= value <= {v}"]
        return name, symbol, claim, rules

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_overflow_witness(self):
        for lang, op, mode, x, v, y in [
            ("c", "+=", "leading", 2147483647, 1, 2147483648),
            ("cpp", "= values[i] -", "interval", -2147483648, 1, -2147483649),
            ("java", "*=", "whole", -2147483648, -1, 2147483648),
            ("rust", "= values[i] *", "interval", -2147483648, -2147483648, 2**62),
        ]:
            with self.subTest(lang=lang):
                name, symbol, claim, rules = self.example(lang, op, mode, x, v)
                result = verified.check(self.db, name, symbol, None, rules)
                self.assertEqual(result["status"], "proof_withheld")
                self.assertEqual(result["claim"], claim)
                self.assertEqual(result["counterexample_check"], "kernel_checked", result.get("counterexample_reason"))
                self.assertIn("refuteBounds", result["counterexample_proof"]["theorem"])
                args = {"values": [x], "value": v}
                if mode == "interval":
                    args["start"] = 0
                if mode != "whole":
                    args["stop"] = 1
                self.assertEqual(result["counterexample"], dict(inputs=args, index=0, mathematical_result=y))
                self.assertFalse({"proof", "save_args"} & result.keys())

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_overflow_drift(self):
        name, symbol, claim, rules = self.example("rust", "*=", "whole", -46341, -46341)
        raw = (self.db.root / name).read_bytes()
        parsed = native_fill.inspect_fill(raw, "rust", symbol)
        with self.assertRaises(native_fill.UnsafeElementRange) as caught:
            native_fill.element_bounds(parsed, rules)
        bad = caught.exception
        for field, value in (("result", 2147488282), ("element", -46342), ("operand", 1)):
            with patch.dict(bad.example, {field: value}):
                cert = native_fill.overflow_module(raw, "rust", symbol, claim, rules, bad)
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    kernel.check_lean_module(*cert)
        changed = rules[:-1]+["-46340 <= value <= -46340"]
        cert = native_fill.overflow_module(raw, "rust", symbol, claim, changed, bad)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(*cert)

    def test_overflow_withheld(self):
        args = self.example("rust", "*=", "interval", -46341, -46341)
        with patch.object(kernel, "check_lean_module", side_effect=kernel.CheckerUnavailable("offline")):
            result = verified.check(self.db, *args)
            self.assertEqual(result["counterexample_check"], "unchecked")
            self.assertNotIn("counterexample_proof", result)
            self.assertEqual(result["status"], "proof_withheld")
        name, symbol, claim, rules = args
        other = verified.check(self.db, name, symbol, claim.replace("mul_range", "add_range"), rules)
        self.assertNotIn("counterexample", other)
        source = self.db.root / name
        with patch.object(kernel, "check_lean_module", side_effect=lambda *_: source.write_bytes(b"")):
            stale = verified.check(self.db, *args)
        self.assertIn("changed", stale["reason"])
        self.assertNotIn("counterexample_proof", stale)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_overflow_stored(self):
        name, symbol, claim, rules = self.example("rust", "*=", "interval", -46341, -46341)
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, symbol, requires=rules, ensures=[claim])
        before = contracts.file_for(self.db, name).read_bytes()
        plan = planner.source_plan(self.db, name, symbol, claim)
        result = contracts.source_proof(self.db, **plan["certify_args"])
        self.assertEqual(result["status"], "proof_withheld")
        self.assertEqual(result["counterexample_check"], "kernel_checked")
        self.assertNotIn("save_args", result)
        batch = contracts.certify_file(self.db, name)
        self.assertEqual(batch["checked"], 0)
        self.assertNotIn("theorem", batch["results"][0]["counterexample_proof"])
        self.assertEqual(contracts.file_for(self.db, name).read_bytes(), before)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_overflow_binary(self):
        for lang, binary, check in [("c", "fill.o", arm_object.check),
                                    ("java", "Fills.class", jvm_array.check)]:
            name, symbol, claim, rules = self.example(lang, "+=", "leading", 2147483647, 1)
            # Deliberately unrelated bytes cannot earn a binary certificate.
            (self.db.root / binary).write_bytes(OBJECTS["c-leading-f+"])
            result = check(self.db, name, binary, symbol, claim, rules)
            self.assertEqual(result["binary_check"], "not attempted")
            self.assertEqual(result["status"], "proof_withheld")
            self.assertEqual(result["counterexample_check"], "kernel_checked")
            self.assertNotIn("proof", result)
