"""Exact integer ranges at signed boundaries, from source through object checks."""
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import test_jvm_adjust
from test_arm_adjust import OBJECTS
from test_indexed_arithmetic import CASES, update
from ap import arm_object, jvm_array, kernel, native_fill, verified
from ap.core import Project
from ap.frontends import adapters


class IntervalTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def test_interval_forms(self):
        for lang, (_, symbol) in CASES.items():
            raw = update(lang, "*=")
            parsed = native_fill.inspect_fill(raw, lang, symbol)
            base = parsed[-2][:-1]
            cell = "each(values, start, stop)"
            for left in ("<", "<="):
                for right in ("<", "<="):
                    rules = base+[f"-10 {left} {cell} {right} 20", "value == -3"]
                    self.assertEqual(native_fill.element_bounds(parsed, rules),
                                     (-10+(left == "<"), 20-(right == "<"), -3, -3))
            full = base+[f"-2147483649 < {cell} < 2147483648", "value == 1"]
            self.assertEqual(native_fill.element_bounds(parsed, full), (-2147483648, 2147483647, 1, 1))
            for bad in [f"1 < {cell} < 2", f"{cell} == -0", f"0 <= {cell} < 2147483649",
                        f"{cell} == 2147483648", f"0 < {cell} <= 0", "each(values, 0, stop) == 3"]:
                with self.assertRaises(ValueError):
                    native_fill.prepare(raw, lang, symbol, parsed[-1], base+[bad, "value == 1"])

    def test_interval_offline(self):
        for lang, (name, symbol) in CASES.items():
            raw = update(lang, "+=")
            (self.db.root / name).write_bytes(raw)
            *_, domain, claim = native_fill.inspect_fill(raw, lang, symbol)
            rules = domain[:-1]+["0 <= each(values, start, stop) < 256", "value == 2"]
            with patch.object(kernel, "check_lean_module", side_effect=kernel.CheckerUnavailable("offline")):
                result = verified.check(self.db, name, symbol, claim, rules)
                self.assertEqual(result["status"], "proof_withheld")
                self.assertEqual(result["reason"], "offline")
                self.assertNotIn("proposed_requires", result)
                wrong = verified.check(self.db, name, symbol, claim.replace("add_range", "sub_range"), rules)
                self.assertEqual(wrong["category"], "unsupported_array_claim")
                missing = verified.check(self.db, name, symbol, claim, rules[:-1])
                self.assertEqual(missing["proposed_requires"], domain)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_interval_source(self):
        for lang, sign in [("c", "+="), ("cpp", "-="), ("java", "*="), ("rust", "= values[i] *")]:
            symbol = CASES[lang][1]
            raw = update(lang, sign)
            *_, domain, claim = native_fill.inspect_fill(raw, lang, symbol)
            rules = domain[:-1]+["0 <= each(values, start, stop) < 256", "value == -2"]
            result = verified.prove(raw, lang, symbol, claim, rules)
            self.assertEqual(result["status"], "kernel_checked")
            self.assertEqual(result["proof"]["derived_requires"], domain)
            self.assertIn("InputInterval.normalize", result["proof"]["theorem"])
            self.assertEqual(result["requires"], rules)
            changed = domain[:-1]+["0 <= each(values, start, stop) <= 255", "value == -2"]
            with self.assertRaises(ValueError):
                verified.prove(raw, lang, symbol, claim, changed, replay=result)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_interval_overflow(self):
        name, symbol = CASES["cpp"]
        raw = update("cpp", "*=")
        (self.db.root / name).write_bytes(raw)
        *_, domain, claim = native_fill.inspect_fill(raw, "cpp", symbol)
        rules = domain[:-1]+["-2147483649 < each(values, start, stop) < 0", "-2 < value <= -1"]
        report = verified.check(self.db, name, symbol, claim, rules)
        self.assertEqual(report["status"], "proof_withheld")
        self.assertEqual(report.get("counterexample_check"), "kernel_checked", report.get("counterexample_reason"))
        self.assertEqual(report["arithmetic_example"], dict(element=-2147483648, operand=-1, result=2147483648))
        self.assertEqual(report["requires"], rules)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_interval_drift(self):
        raw = update("rust", "*=", "whole")
        parsed = native_fill.inspect_fill(raw, "rust", "fill")
        rules = ["each(values, 0, len(values)) == -2147483648", "-2 < value < 1"]
        # Off-by-one normalization wrongly excludes the overflowing multiplier.
        with patch.object(native_fill, "element_bounds", return_value=(-2147483648, -2147483648, 0, 0)):
            cert = native_fill.module(raw, "rust", "fill", parsed[-1], rules, parsed)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(*cert)
        with self.assertRaises(native_fill.UnsafeElementRange) as caught:
            native_fill.element_bounds(parsed, rules)
        changed = rules[:-1]+["-1 < value < 1"]
        cert = native_fill.overflow_module(raw, "rust", "fill", parsed[-1], changed, caught.exception)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(*cert)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_interval_object(self):
        raw = update("c", "+=", "leading")
        (self.db.root / "fill.c").write_bytes(raw)
        (self.db.root / "fill.o").write_bytes(OBJECTS["c-leading-f+"])
        *_, domain, claim = native_fill.inspect_fill(raw, "c", "fill")
        rules = domain[:-1]+["0 <= each(values, 0, stop) < 256", "value == 1"]
        report = arm_object.check(self.db, "fill.c", "fill.o", "fill", claim, rules)
        self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
        self.assertEqual(report["domain_proof"]["derived_requires"], domain)
        self.assertIn("exactIntervals", report["domain_proof"]["theorem"])

    @unittest.skipUnless(kernel.LEAN.is_file() and shutil.which("javac"), "Requires Lean and javac")
    def test_interval_class(self):
        compiler = test_jvm_adjust.AdjustClassTests()
        compiler.setUp()
        self.addCleanup(compiler.doCleanups)
        raw = update("java", "*=", "whole")
        compiler.compile(raw)
        *_, domain, claim = native_fill.inspect_fill(raw, "java", "Fills.fill")
        rules = domain[:-1]+["-128 <= each(values, 0, len(values)) < 128", "-5 < value < 5"]
        report = jvm_array.check(compiler.db, "Fills.java", "Fills.class", "Fills.fill", claim, rules)
        self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
        self.assertEqual(report["requires"], rules)
        self.assertIn("exactIntervals", report["domain_proof"]["theorem"])
