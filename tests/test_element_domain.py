"""Caller ranges must imply the exact arithmetic premise for every permitted pair."""
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import test_jvm_adjust
from test_arm_adjust import OBJECTS
from test_indexed_arithmetic import CASES, update
from ap import arm_object, contracts, jvm_array, kernel, native_fill, planner, verified
from ap.core import Project
from ap.frontends import adapters


class DomainTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def test_element_limits(self):
        for lang, (name, symbol) in CASES.items():
            raw = update(lang, "*=")
            (self.db.root / name).write_bytes(raw)
            *_, rules, claim = native_fill.inspect_fill(raw, lang, symbol)
            bounds = rules[:-1]+["-2147483648 <= each(values, start, stop) <= 10", "-1 <= value <= 0"]
            report = verified.check(self.db, name, symbol, claim, bounds)
            self.assertEqual(report["status"], "proof_withheld")
            self.assertEqual(report["category"], "unsafe_element_range")
            self.assertEqual(report["arithmetic_example"], dict(element=-2147483648, operand=-1, result=2147483648))
            for invalid in ["4 <= each(values, start, stop) <= 3", "-0 <= each(values, start, stop) <= 5",
                            "0 <= each(values, 0, stop) <= 30", "0 <= each(values, start, stop) <= 2147483648"]:
                with self.assertRaises(ValueError):
                    verified.infer(raw, lang, symbol, rules[:-1]+[invalid, bounds[-1]])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_element_proofs(self):
        for lang, sign in [("c", "*="), ("cpp", "-="), ("java", "+="), ("rust", "= values[i] *")]:
            symbol = CASES[lang][1]
            raw = update(lang, sign)
            *_, rules, claim = native_fill.inspect_fill(raw, lang, symbol)
            bounds = rules[:-1]+["-1073741824 <= each(values, start, stop) <= 10", "-1 <= value <= 2"]
            self.assertEqual(verified.infer(raw, lang, symbol, bounds), claim)
            result = verified.prove(raw, lang, symbol, claim, bounds)
            self.assertEqual(result["proof"]["derived_requires"], rules)
            self.assertEqual(result["requires"], bounds)
            self.assertEqual(result["end_to_end"], "not established")
            self.assertIn("boundedAgreement", result["proof"]["theorem"])
            with self.assertRaises(ValueError):
                verified.prove(raw, lang, symbol, claim, bounds[:-1]+["0 <= value <= 1"], replay=result)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_element_drift(self):
        raw = update("rust", "*=", "whole")
        parsed = native_fill.inspect_fill(raw, "rust", "fill")
        rules = ["-2147483648 <= each(values, 0, len(values)) <= 0", "-1 <= value <= 0"]
        # A broken proposer can either miss overflow or substitute safer limits.
        for a in (-2147483648, -10):
            with patch.object(native_fill, "element_bounds", return_value=(a, 0, -1, 0)):
                cert = native_fill.module(raw, "rust", "fill", parsed[-1], rules, parsed)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(*cert)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_element_arm(self):
        raw = update("c", "+=", "leading")
        (self.db.root / "fill.c").write_bytes(raw)
        (self.db.root / "fill.o").write_bytes(OBJECTS["c-leading-f+"])
        *_, rules, claim = native_fill.inspect_fill(raw, "c", "fill")
        bounds = rules[:-1]+["0 <= each(values, 0, stop) <= 255", "-128 <= value <= 127"]
        result = arm_object.check(self.db, "fill.c", "fill.o", "fill", claim, bounds)
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.assertEqual(result["requires"], bounds)
        self.assertEqual(result["domain_proof"]["derived_requires"], rules)
        self.assertIn("checkedDomain", result["domain_proof"]["theorem"])
        self.assertNotIn("save_args", result)

    @unittest.skipUnless(kernel.LEAN.is_file() and shutil.which("javac"), "Requires Lean and javac")
    def test_element_java(self):
        compiler = test_jvm_adjust.AdjustClassTests()
        compiler.setUp()
        self.addCleanup(compiler.doCleanups)
        raw = update("java", "*=", "whole")
        compiler.compile(raw)
        *_, rules, claim = native_fill.inspect_fill(raw, "java", "Fills.fill")
        bounds = rules[:-1]+["-255 <= each(values, 0, len(values)) <= 255", "-128 <= value <= 127"]
        result = jvm_array.check(compiler.db, "Fills.java", "Fills.class", "Fills.fill", claim, bounds)
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.assertEqual(result["domain_proof"]["derived_requires"], rules)
        self.assertEqual(result["requires"], bounds)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_element_save(self):
        name, symbol = CASES["rust"]
        raw = update("rust", "*=")
        (self.db.root / name).write_bytes(raw)
        *_, rules, claim = native_fill.inspect_fill(raw, "rust", symbol)
        bounds = rules[:-1]+["0 <= each(values, start, stop) <= 255", "-2 <= value <= 2"]
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, symbol, requires=bounds, ensures=[claim])
        plan = planner.source_plan(self.db, name, symbol, claim)
        saved = contracts.save_proof(self.db, **plan["certify_args"])
        self.assertTrue(saved.get("saved"), saved.get("reason"))
        contracts.replay_lean.cache_clear()
        unit = contracts.load(self.db, name)["units"][symbol]
        self.assertEqual(contracts.state(unit), "checked")
