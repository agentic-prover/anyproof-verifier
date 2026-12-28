"""A checked restriction must preserve all compatible inputs without changing intent."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from test_array_call import CASES, example
from test_call_bindings import renamed
from ap import array_call, caller_repair, contracts, kernel, verified
from ap.core import Project
from ap.frontends import adapters


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class RepairTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def fixture(self, lang, *clauses):
        name, raw, sym, access = renamed(lang)
        (self.db.root / name).write_bytes(raw)
        parsed = array_call.split(raw, lang, sym)[0]
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, CASES[lang][1], requires=access+list(clauses))
        rules = parsed[-2][:-1]+["bias >= 0", "each(data, lo, hi) >= bias"]
        return name, sym, parsed[-1], rules

    def test_compatible_subset(self):
        for lang, conditions, additions in [
            ("c", ["value > 0"], ["bias > 0"]),
            ("cpp", ["value >= 1", "value >= 2", "each(values, start, stop) > value"],
             ["bias >= 2", "each(data, lo, hi) > bias"]),
            ("java", ["each(values, start, stop) > value"], ["each(data, lo, hi) > bias"]),
        ]:
            args = self.fixture(lang, *conditions)
            path = contracts.file_for(self.db, args[0])
            before = path.read_bytes()
            original = args[-1].copy()
            report = verified.check(self.db, *args)
            self.assertEqual(report["status"], "proof_withheld")
            self.assertEqual(report["counterexample_check"], "kernel_checked")
            self.assertEqual(report["requires"], original)
            self.assertFalse({"save_args", "proof", "proposed_requires"} & report.keys())
            repair = report["compatible_subset"]
            self.assertEqual(repair["check"], "kernel_checked")
            self.assertEqual(repair["caller_check"], "unchecked")
            self.assertEqual(repair["append_requires"], additions)
            fixed = verified.check(self.db, *args[:-1], original+additions)
            self.assertEqual(fixed["status"], "kernel_checked", fixed.get("reason"))
            self.assertEqual(before, path.read_bytes())

    def test_compatible_empty(self):
        name, raw, sym, access, claim = example("rust")
        (self.db.root / name).write_bytes(raw)
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, "fill", requires=access+["value >= 0"])
        rules = access+["each(values, start, stop) == value", "each(values, start, stop) >= 0"]
        report = verified.check(self.db, name, sym, claim, rules)
        self.assertEqual(report["counterexample"]["inputs"]["values"], [])
        self.assertEqual(report["compatible_subset"]["append_requires"], ["value >= 0"])
        # For a nonempty slice this also implies value >= 0, but excludes valid zeros.
        cert = caller_repair.module(raw, "rust", sym, claim, rules, access+["value >= 0"], ["value > 0"])
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(*cert)

    def test_compatible_disjoint(self):
        args = self.fixture("rust", "value < 0")
        result = verified.check(self.db, *args)
        self.assertEqual(result["counterexample_check"], "kernel_checked")
        self.assertNotIn("compatible_subset", result)
        args = self.fixture("java", "value > 0")
        with patch.object(caller_repair, "suggestion", side_effect=ValueError("timeout")):
            report = verified.check(self.db, *args)
        self.assertEqual(report["counterexample_check"], "kernel_checked")
        self.assertNotIn("compatible_subset", report)

    def test_compatible_replay(self):
        args = self.fixture("rust", "value > 0")
        original = verified.check(self.db, *args)
        original["counterexample_proof"].pop("theorem")
        path = self.db.root / "incompatible.json"
        for edit in [None, {"append_requires": ["bias >= 99"]}, {"caller_check": "kernel_checked"}, "legacy"]:
            report = copy.deepcopy(original)
            if edit == "legacy":
                report.pop("compatible_subset")
            elif edit:
                report["compatible_subset"].update(edit)
            path.write_text(json.dumps(report))
            result = verified.check(self.db, *args, replay_path=path.name)
            self.assertEqual(result["status"], "proof_withheld")
            self.assertEqual("replay" in result, edit is None or edit == "legacy", edit)
            self.assertEqual("compatible_subset" in result, edit is None, edit)
