"""Omitted intervals must genuinely cover all signed inputs under the source model."""
import json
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


class TypedArrayTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def example(self, lang, op, rule, mode="interval"):
        name, symbol = CASES[lang]
        raw = update(lang, op, mode)
        (self.db.root / name).write_bytes(raw)
        *_, domain, claim = native_fill.inspect_fill(raw, lang, symbol)
        return name, symbol, claim, domain[:-1]+[rule]

    def test_typed_domain(self):
        cell = "each(values, start, stop)"
        for lang in CASES:
            for op, safe, unsafe in [("*=", "0 <= value < 2", "-1 <= value <= 1"),
                                     ("+=", "value == 0", "value == 1"),
                                     ("-=", f"{cell} == -1", f"{cell} == 0"),
                                     ("*=", f"0 <= {cell} <= 1", f"0 <= {cell} <= 2")]:
                name, symbol, claim, rules = self.example(lang, op, safe)
                raw = (self.db.root / name).read_bytes()
                self.assertEqual(verified.infer(raw, lang, symbol, rules), claim)
                for wrong in [rules[:-1]+[unsafe], rules[:-1], rules[1:], rules+["True"]]:
                    with self.assertRaises(ValueError):
                        native_fill.prepare(raw, lang, symbol, claim, wrong)
        with patch.object(kernel, "check_lean_module", side_effect=kernel.CheckerUnavailable("offline")):
            result = verified.check(self.db, name, symbol, claim, rules)
            self.assertEqual(result["status"], "proof_withheld")
            self.assertNotIn("proposed_requires", result)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_typed_source(self):
        for lang, op, rule in [("rust", "*=", "0 <= value <= 1"),
                               ("c", "+=", "value == 0"),
                               ("cpp", "= values[i] *", "each(values, start, stop) == 0"),
                               ("java", "-=", "each(values, start, stop) == -1")]:
            args = self.example(lang, op, rule)
            result = verified.check(self.db, *args)
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
            self.assertEqual(result["requires"], args[-1])
            self.assertNotIn("proposed_requires", result)
            self.assertIn("typedAgreement", result["proof"]["theorem"])
            self.assertIn("typedMeaning", result["proof"]["theorem"])
            self.assertEqual(result["end_to_end"], "not established")
        unsafe = self.example("java", "-=", "each(values, start, stop) == 0")
        report = verified.check(self.db, *unsafe)
        self.assertEqual(report["status"], "proof_withheld")
        self.assertEqual(report["inferred_requirement"], "-2147483647 <= value <= 2147483647")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_typed_drift(self):
        name, symbol, claim, rules = self.example("rust", "*=", "value == -1")
        raw = (self.db.root / name).read_bytes()
        parsed = native_fill.inspect_fill(raw, "rust", symbol)
        # An off-by-one frontend bug would silently exclude the failing INT_MIN input.
        with patch.object(native_fill, "element_bounds", return_value=(-2147483647, 2147483647, -1, -1)):
            cert = native_fill.module(raw, "rust", symbol, claim, rules, parsed)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(*cert)
        text, names = native_fill.module(raw, "rust", symbol, claim, rules[:-1]+["value == 1"], parsed)
        altered = text.replace(str(list(b"value == 1")), str(list(b"value == 2")))
        self.assertNotEqual(altered, text)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(altered, names)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_typed_stored(self):
        args = self.example("rust", "*=", "value == 0")
        name, symbol, claim, rules = args
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, symbol, requires=rules, ensures=[claim])
        plan = planner.source_plan(self.db, name, symbol, claim)
        result = contracts.source_proof(self.db, **plan["certify_args"])
        self.assertEqual(result["save_args"]["requires"], rules)
        saved = contracts.save_proof(self.db, **result["save_args"])
        self.assertTrue(saved.get("saved"), saved.get("reason"))
        contracts.replay_lean.cache_clear()
        self.assertEqual(contracts.state(contracts.load(self.db, name)["units"][symbol]), "checked")
        path = self.db.root / "typed.json"
        result["proof"].pop("theorem")
        path.write_text(json.dumps(result))
        self.assertIn("replay", verified.check(self.db, *args, replay_path=path.name))
        changed = rules[:-1]+["value == 1"]
        self.assertNotIn("replay", verified.check(self.db, name, symbol, claim, changed, replay_path=path.name))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_typed_object(self):
        name, symbol, claim, rules = self.example("c", "+=", "value == 0", "leading")
        (self.db.root / "fill.o").write_bytes(OBJECTS["c-leading-f+"])
        report = arm_object.check(self.db, name, "fill.o", symbol, claim, rules)
        self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
        self.assertEqual(report["requires"], rules)
        self.assertIn("typedMeaning", report["domain_proof"]["theorem"])

    @unittest.skipUnless(kernel.LEAN.is_file() and shutil.which("javac"), "Requires Lean and javac")
    def test_typed_class(self):
        compiler = test_jvm_adjust.AdjustClassTests()
        compiler.setUp()
        self.addCleanup(compiler.doCleanups)
        raw = update("java", "*=", "whole")
        compiler.compile(raw)
        *_, domain, claim = native_fill.inspect_fill(raw, "java", "Fills.fill")
        rules = domain[:-1]+["each(values, 0, len(values)) == 1"]
        result = jvm_array.check(compiler.db, "Fills.java", "Fills.class", "Fills.fill", claim, rules)
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.assertEqual(result["requires"], rules)
        self.assertIn("typedAgreement", result["domain_proof"]["theorem"])
