"""A checked call is not a proof for every input of the helper."""
from pathlib import Path
import tempfile
import unittest

from test_array_call import CASES, CELL, example
from test_call_bindings import renamed
from ap import contracts, kernel, planner, verified
from ap.core import Project
from ap.frontends import adapters


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class ArrayHelper(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def test_helper_source_scope(self):
        for lang, (name, helper) in CASES.items():
            with self.subTest(lang=lang):
                _, raw, _, access = renamed(lang)
                if lang == "java":
                    raw = b"package org.cart;\npublic " + raw
                (self.db.root / name).write_bytes(raw)
                rules = access + ["value >= 0", f"{CELL} >= value"]
                report = verified.check(self.db, name, helper, None, rules)
                self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
                self.assertEqual(report["claim"], "values == sub_range(old(values), start, stop, value)")
                self.assertEqual(report["proof"]["format"], "anyproof-lean-array-helper-v1")
                self.assertEqual(report["end_to_end"], "not established")
                text = report["proof"]["theorem"]
                self.assertIn("checkedWordAdjustment", text)
                self.assertIn(str(list(raw)), text)
                changed = raw.replace(b"data, lo, hi, bias);", b"data, hi, lo, bias);")
                self.assertNotEqual(raw, changed)
                names = {line.split()[-1] for line in text.splitlines() if line.startswith("#print axioms ")}
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    kernel.check_lean_module(text.replace(str(list(raw)), str(list(changed))), names)

    def test_helper_domain_separation(self):
        name, raw, caller, access, claim = example("c")
        (self.db.root / name).write_bytes(raw)
        contracts.refresh(self.db, name)
        helper_rules = access + ["value >= 0"]
        caller_rules = helper_rules + [f"{CELL} >= value"]
        contracts.specify(self.db, name, "fill", requires=helper_rules, ensures=[claim])
        contracts.specify(self.db, name, caller, requires=caller_rules, ensures=[claim])
        before = contracts.file_for(self.db, name).read_bytes()
        self.assertEqual(verified.check(self.db, name, caller, claim, caller_rules)["status"], "kernel_checked")
        result = verified.check(self.db, name, "fill", claim, helper_rules)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertNotIn("save_args", result)
        self.assertEqual(contracts.file_for(self.db, name).read_bytes(), before)

    def test_helper_overflow(self):
        name, raw, _, access, claim = example("cpp")
        (self.db.root / name).write_bytes(raw)
        rules = access + [f"-2147483648 <= {CELL} <= -2147483648", "1 <= value <= 1"]
        report = verified.check(self.db, name, "fill", claim, rules)
        self.assertEqual(report["status"], "proof_withheld")
        self.assertEqual(report.get("counterexample_check"), "kernel_checked", report.get("reason"))
        self.assertEqual(report["counterexample"]["mathematical_result"], -2147483649)
        self.assertNotIn("save_args", report)

    def test_helper_storage(self):
        name, raw, _, access, claim = example("rust")
        path = self.db.root / name
        path.write_bytes(raw)
        contracts.refresh(self.db, name)
        rules = access + ["value >= 0", f"{CELL} >= value"]
        contracts.specify(self.db, name, "fill", requires=rules, ensures=[claim])
        plan = planner.source_plan(self.db, name, "fill", claim)
        self.assertEqual(plan["origin"], "source_contract")
        saved = contracts.save_proof(self.db, **plan["certify_args"])
        self.assertTrue(saved.get("saved"), saved.get("reason"))
        contracts.replay_lean.cache_clear()
        self.assertEqual(contracts.state(contracts.load(self.db, name)["units"]["fill"]), "checked")
        changed = raw.replace(b"apply(", b"forward(")
        self.assertNotEqual(changed, raw)
        path.write_bytes(changed)
        contracts.refresh(self.db, name)
        self.assertNotEqual(contracts.state(contracts.load(self.db, name)["units"]["fill"]), "checked")
