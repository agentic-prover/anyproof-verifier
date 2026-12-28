"""Failures concern helper preconditions, never the output equation or runtime."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from test_array_call import CASES, example
from test_call_bindings import renamed
from ap import array_call, caller_witness, contracts, kernel, verified
from ap.core import Project
from ap.frontends import adapters


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class WitnessTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def fixture(self, lang, mode, failed):
        name, raw, sym, access = renamed(lang, mode)
        (self.db.root / name).write_bytes(raw)
        parsed = array_call.split(raw, lang, sym)[0]
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, CASES[lang][1], requires=access+["value >= 0", failed])
        lo = "lo" if mode == "interval" else "0"
        hi = "len(data)" if mode == "whole" else "hi"
        rules = parsed[-2][:-1]+["bias >= 0", f"each(data, {lo}, {hi}) >= bias"]
        return name, sym, parsed[-1], rules

    def test_caller_mismatch(self):
        for lang, mode, failed in [
            ("java", "whole", "value > 0"),
            ("rust", "interval", "each(values, start, stop) > value"),
            ("c", "leading", "each(values, 0, stop) >= 1"),
            ("cpp", "interval", "value >= 1 and value <= 5"),
        ]:
            args = self.fixture(lang, mode, failed)
            path = contracts.file_for(self.db, args[0])
            before = path.read_bytes()
            result = verified.check(self.db, *args)
            self.assertEqual(result["status"], "proof_withheld")
            self.assertEqual(result.get("category"), "array_call_mismatch", result.get("reason"))
            self.assertEqual(result["counterexample_check"], "kernel_checked")
            self.assertFalse({"proof", "save_args"} & result.keys())
            witness = result["counterexample"]
            self.assertEqual(witness["unmet_requirement"], failed)
            xs = [0] if "each(" in failed else []
            self.assertEqual(witness["inputs"]["data"], xs)
            self.assertEqual(witness["helper_inputs"]["values"], xs)
            self.assertEqual(witness["inputs"]["bias"], witness["helper_inputs"]["value"])
            if mode != "whole":
                self.assertEqual(witness["inputs"]["hi"], len(xs))
            self.assertEqual(before, path.read_bytes())

    def test_caller_empty(self):
        name, raw, sym, access, claim = example("rust")
        (self.db.root / name).write_bytes(raw)
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, "fill", requires=access+["value >= 0"])
        rules = access+["each(values, start, stop) == value", "each(values, start, stop) >= 0"]
        result = verified.check(self.db, name, sym, claim, rules)
        point = result["counterexample"]["inputs"]
        self.assertEqual(point["values"], [])
        self.assertLess(point["value"], 0)
        fixed = verified.check(self.db, name, sym, claim, rules+["value >= 0"])
        self.assertEqual(fixed["status"], "kernel_checked")
        self.assertNotIn("counterexample", fixed)

    def test_caller_replay(self):
        args = self.fixture("rust", "interval", "value > 0")
        report = verified.check(self.db, *args)
        report["counterexample_proof"].pop("theorem")
        path = self.db.root / "mismatch.json"
        path.write_text(json.dumps(report))
        checked = verified.check(self.db, *args, replay_path=path.name)
        self.assertIn("replay", checked)
        bad = copy.deepcopy(report)
        bad["counterexample"]["inputs"]["bias"] = False
        path.write_text(json.dumps(bad))
        self.assertNotIn("replay", verified.check(self.db, *args, replay_path=path.name))
        path.write_text(json.dumps(report))
        contracts.specify(self.db, args[0], "fill", requires=["value <= 10"])
        with patch.object(kernel, "check_lean_module") as check:
            rejected = verified.check(self.db, *args, replay_path=path.name)
            check.assert_not_called()
        self.assertNotIn("replay", rejected)
        self.assertNotIn("counterexample", rejected)

    def test_caller_forgery(self):
        args = self.fixture("java", "whole", "each(values, 0, len(values)) > value")
        name, sym, claim, rules = args
        raw = (self.db.root / name).read_bytes()
        inputs = array_call.requirements(raw, "java", sym, contracts.load(self.db, name))
        prepared = array_call.prepare(raw, "java", sym, claim, rules, inputs)
        # The first clause holds. Empty slices meet every cell requirement.
        for failure in [caller_witness.Failure(0, 0, 0), caller_witness.Failure(1, None, 0),
                        caller_witness.Failure(1, -1, 0)]:
            cert = caller_witness.module(raw, "java", sym, claim, rules, inputs, prepared, failure)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(*cert)
        with patch.object(kernel, "check_lean_module", side_effect=ValueError("unavailable")):
            report = verified.check(self.db, *args)
        self.assertNotIn("counterexample", report)
        self.assertEqual(report["status"], "proof_withheld")
