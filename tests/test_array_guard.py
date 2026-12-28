"""A skipped call cannot supply a counterexample to a helper requirement."""
from pathlib import Path
import json
import tempfile
import unittest

from test_array_call import CASES, example
from test_array_chain import chain
from ap import array_chain, contracts, kernel, verified
from ap.core import Project
from ap.frontends import adapters


def guarded(raw, target, condition, rust=False):
    opening = b"{ " + target + b"("
    start = raw.index(opening)
    end = raw.index(b";", start)+1
    test = condition if rust else b"(" + condition + b")"
    return raw[:start] + b"{ if " + test + b" " + raw[start:end] + b" }" + raw[end:]


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class GuardedCalls(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def setup_case(self, lang, mode, condition, minimum=0):
        name, raw, entry, access, claim = example(lang, mode)
        raw = guarded(raw, b"fill", condition, lang == "rust")
        (self.db.root / name).write_bytes(raw)
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, CASES[lang][1], requires=access+[f"value >= {minimum}"])
        lo = "start" if mode == "interval" else "0"
        hi = "len(values)" if mode == "whole" else "stop"
        cell = f"each(values, {lo}, {hi})"
        return name, raw, entry, access+[f"{cell} >= 0", f"{cell} == value"], claim

    def test_guarded_slice_languages(self):
        for lang, mode, condition in [
            ("c", "interval", b"start < stop"), ("cpp", "leading", b"stop > 0"),
            ("java", "whole", b"values.length > 0"), ("rust", "whole", b"0 < values.len()"),
        ]:
            with self.subTest(lang=lang):
                name, _, entry, rules, claim = self.setup_case(lang, mode, condition)
                result = verified.check(self.db, name, entry, None, rules)
                self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
                self.assertEqual(result["claim"], claim)
                self.assertIn("guardSound", result["proof"]["theorem"])
                self.assertEqual(result["end_to_end"], "not established")

    def test_guarded_slice_mismatch(self):
        name, _, entry, rules, claim = self.setup_case("java", "leading", b"0 < stop", 1)
        result = verified.check(self.db, name, entry, claim, rules)
        self.assertEqual(result.get("counterexample_check"), "kernel_checked", result.get("reason"))
        self.assertEqual(result["counterexample"]["inputs"], {"values": [0], "stop": 1, "value": 0})
        self.assertNotIn("save_args", result)
        report = self.db.root / "failure.json"
        report.write_text(json.dumps(result))
        self.assertTrue(verified.check(self.db, name, entry, claim, rules, report.name).get("replay"))

    def test_guarded_slice_boundary(self):
        name, raw, entry, access = chain("rust")
        raw = guarded(raw, b"fill", b"lo < hi", True)
        (self.db.root / name).write_bytes(raw)
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, "fill", requires=access+["value >= 0"])
        scopes, index = array_chain.resolve(raw, "rust", entry)
        bounds = scopes[index][-2][:-1]
        claim = scopes[index][-1]
        rules = bounds + ["each(data, lo, hi) >= 0", "each(data, lo, hi) == bias"]
        ok = verified.check(self.db, name, entry, claim, rules)
        self.assertEqual(ok["status"], "kernel_checked", ok.get("reason"))
        contracts.specify(self.db, name, "apply", requires=bounds+["bias >= 0"])
        failure = verified.check(self.db, name, entry, claim, rules)
        self.assertEqual(failure.get("counterexample_check"), "kernel_checked", failure.get("reason"))
        self.assertEqual(failure["counterexample"]["helper"], "apply")
        self.assertEqual(failure["counterexample"]["inputs"]["data"], [])

    def test_guarded_slice_drift(self):
        name, raw, entry, rules, claim = self.setup_case("cpp", "interval", b"start < stop")
        helpers = array_chain.requirements(raw, "cpp", entry, contracts.load(self.db, name))
        case = array_chain.prepare(raw, "cpp", entry, claim, rules, helpers)
        text, names = array_chain.module(raw, "cpp", entry, claim, rules, case)
        kernel.check_lean_module(text, names)
        for test in [b"start > stop", b"start <= stop", b"value < stop"]:
            other = raw.replace(b"start < stop", test)
            with self.assertRaises(ValueError):
                array_chain.resolve(other, "cpp", entry)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text.replace(str(list(raw)), str(list(other))), names)
