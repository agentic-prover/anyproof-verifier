"""Entry requirements must cover every call, even through renamed parameters."""
import json
from pathlib import Path
import tempfile
import unittest

from test_array_call import CASES, CELL, example
from test_call_bindings import renamed
from ap import array_chain, contracts, kernel, native_fill, planner, verified
from ap.core import Project
from ap.frontends import adapters


def chain(lang, depth=2):
    name, raw, _, access = renamed(lang)
    split = raw.rindex(b"}", 0, raw.index(b"apply(")) + 1
    wrap = raw[split:-1] if lang == "java" else raw[split:]
    previous = b"apply"
    body = raw[:split] + wrap
    for i in range(1, depth):
        fn = f"outer{i}".encode()
        body += wrap.replace(b"apply(", fn+b"(").replace(b"fill(", previous+b"(")
        previous = fn
    if lang == "java":
        body = b"package org.cart;\npublic " + body + b"}"
    qualify = "Fills." if lang == "java" else ""
    return name, body, qualify+previous.decode(), access


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class ArrayChain(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def setup_chain(self, lang, depth=2, extra="value >= 0"):
        name, raw, entry, access = chain(lang, depth)
        (self.db.root / name).write_bytes(raw)
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, CASES[lang][1], requires=access+[extra])
        scopes, index = array_chain.read(raw, lang, entry)
        rules = scopes[index][-2][:-1]+["bias >= 0", "each(data, lo, hi) >= bias"]
        return name, raw, entry, rules, scopes[index][-1]

    def test_chain_languages(self):
        for lang in CASES:
            with self.subTest(lang=lang):
                name, raw, entry, rules, claim = self.setup_chain(lang, 3)
                report = verified.check(self.db, name, entry, None, rules)
                self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
                self.assertEqual(report["claim"], claim)
                self.assertEqual(report["proof"]["helper"], ["fill", "apply", "outer1"])
                self.assertIn("chainSound", report["proof"]["theorem"])
                self.assertEqual(report["end_to_end"], "not established")
                self.assertIn(str(list(raw)), report["proof"]["theorem"])

    def test_chain_independent(self):
        name, raw, entry, rules, claim = self.setup_chain("java", 3)
        base = ["values != null", "0 <= start <= stop <= len(values)", "value >= 0", f"{CELL} >= value"]
        for key, pre in [("Fills.fill", base), ("Fills.apply", rules), ("Fills.outer1", rules)]:
            with self.subTest(key=key):
                report = verified.check(self.db, name, key, None, pre)
                self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
                if key == "Fills.fill":
                    self.assertIn("checkedWordAdjustment", report["proof"]["theorem"])
                else:
                    self.assertEqual(report["claim"], claim)

    def test_chain_rejection(self):
        name, raw, entry, rules, claim = self.setup_chain("java", extra="value > 0")
        before = contracts.file_for(self.db, name).read_bytes()
        result = verified.check(self.db, name, entry, claim, rules)
        self.assertEqual(result.get("counterexample_check"), "kernel_checked", result.get("reason"))
        self.assertEqual(result["counterexample"]["helper"], "Fills.fill")
        self.assertEqual(result["counterexample"]["inputs"]["data"], [])
        self.assertEqual(result["counterexample"]["inputs"]["bias"], 0)
        self.assertNotIn("save_args", result)
        path = self.db.root / "failure.json"
        path.write_text(json.dumps(result))
        self.assertTrue(verified.check(self.db, name, entry, claim, rules, path.name).get("replay"))
        result["counterexample"]["inputs"]["bias"] = 1
        path.write_text(json.dumps(result))
        self.assertNotIn("replay", verified.check(self.db, name, entry, claim, rules, path.name))
        self.assertEqual(before, contracts.file_for(self.db, name).read_bytes())

    def test_chain_saved(self):
        name, raw, entry, rules, claim = self.setup_chain("c")
        middle = "apply"
        contracts.specify(self.db, name, middle, requires=rules[:2]+["each(data, lo, hi) >= 0"])
        proposal = native_fill.review(self.db, contracts.load(self.db, name))[1]
        self.assertEqual(proposal["symbol"], entry)
        self.assertIn("bias >= 0", proposal["requires"])
        contracts.specify(self.db, name, entry, requires=rules, ensures=[claim])
        plan = planner.source_plan(self.db, name, entry, claim)
        save = contracts.save_proof(self.db, **plan["certify_args"])
        self.assertTrue(save.get("saved"), save.get("reason"))
        contracts.replay_lean.cache_clear()
        self.assertEqual(contracts.state(contracts.load(self.db, name)["units"][entry]), "checked")
        contracts.specify(self.db, name, middle, requires=rules[:2]+["each(data, lo, hi) > 0"])
        self.assertNotEqual(contracts.state(contracts.load(self.db, name)["units"][entry]), "checked")
        result = verified.check(self.db, name, entry, claim, rules)
        self.assertEqual(result.get("counterexample_check"), "kernel_checked", result.get("reason"))
        self.assertEqual(result["counterexample"]["helper"], middle)
        self.assertEqual(result["counterexample"]["inputs"]["data"], [0])

    def test_chain_drift(self):
        name, raw, entry, rules, claim = self.setup_chain("rust")
        for old, new in [(b"apply(data,", b"fill(data,"), (b"fill(data,", b"outer1(data,"),
                         (b"data, lo, hi, bias);", b"data, hi, lo, bias);")]:
            wrong = raw.replace(old, new, 1)
            self.assertNotEqual(wrong, raw)
            with self.assertRaises(ValueError):
                array_chain.read(wrong, "rust", entry)
        parsed = array_chain.prepare(raw, "rust", entry, claim, rules, [[], []])
        text, names = array_chain.module(raw, "rust", entry, claim, rules, parsed)
        kernel.check_lean_module(text, names)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(text.replace(str(list(raw)), str(list(wrong))), names)
