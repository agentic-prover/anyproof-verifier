"""Only reachable forwarding contracts can constrain an entry."""
from pathlib import Path
import tempfile
import unittest

from test_array_chain import chain
from test_array_call import CASES, CELL
from ap import array_chain, contracts, kernel, native_fill, verified
from ap.core import Project
from ap.frontends import adapters


def siblings(lang):
    name, raw, entry, access = chain(lang, 4)
    # fill <- apply <- outer2, and fill <- outer1 <- outer3.
    raw = raw.replace(b"{ apply(", b"{ fill(").replace(b"{ outer1(", b"{ apply(")
    raw = raw.replace(b"{ outer2(", b"{ outer1(")
    return name, raw, entry, access


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class ArrayPaths(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Project(Path(tmp.name).resolve(), adapters())

    def build(self, lang):
        name, raw, entry, access = siblings(lang)
        (self.db.root / name).write_bytes(raw)
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, CASES[lang][1], requires=access+["value >= 0"])
        prefix = "Fills." if lang == "java" else ""
        scopes, depth = array_chain.resolve(raw, lang, entry)
        self.assertEqual(depth, 2)
        bounds = scopes[depth][-2][:-1]
        contracts.specify(self.db, name, prefix+"apply", requires=bounds+["bias > 0"])
        contracts.specify(self.db, name, prefix+"outer1", requires=bounds+["bias >= 0"])
        return name, raw, entry, bounds+["bias >= 0", "each(data, lo, hi) >= bias"], scopes[depth][-1]

    def test_path_languages(self):
        for lang in CASES:
            with self.subTest(lang=lang):
                name, _, entry, rules, claim = self.build(lang)
                proposal = native_fill.review(self.db, contracts.load(self.db, name))[1]
                self.assertNotIn("bias > 0", proposal["requires"])
                report = verified.check(self.db, name, entry, None, rules)
                self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
                self.assertEqual(report["claim"], claim)
                self.assertEqual(report["proof"]["helper"], ["fill", "outer1"])
                self.assertIn("pathMatches", report["proof"]["theorem"])

    def test_path_failure(self):
        name, raw, entry, rules, claim = self.build("java")
        other = entry.replace("outer3", "outer2")
        bad = verified.check(self.db, name, other, claim, rules)
        self.assertEqual(bad.get("counterexample_check"), "kernel_checked", bad.get("reason"))
        self.assertEqual(bad["counterexample"]["helper"], "Fills.apply")
        self.assertEqual(bad["counterexample"]["inputs"]["bias"], 0)
        self.assertNotIn("save_args", bad)
        base = ["values != null", "0 <= start <= stop <= len(values)", "value >= 0", f"{CELL} >= value"]
        report = verified.check(self.db, name, "Fills.fill", None, base)
        self.assertEqual(report["status"], "kernel_checked", report.get("reason"))

    def test_path_invalidation(self):
        name, _, entry, rules, claim = self.build("c")
        contracts.specify(self.db, name, entry, requires=rules, ensures=[claim])
        saved = contracts.save_proof(self.db, name, entry, claim, rules)
        self.assertTrue(saved.get("saved"), saved.get("reason"))
        contracts.specify(self.db, name, "apply", requires=rules[:2]+["bias > 2"])
        contracts.replay_lean.cache_clear()
        self.assertEqual(contracts.state(contracts.load(self.db, name)["units"][entry]), "checked")
        contracts.specify(self.db, name, "outer1", requires=rules[:2]+["bias > 2"])
        self.assertNotEqual(contracts.state(contracts.load(self.db, name)["units"][entry]), "checked")

    def test_path_drift(self):
        name, raw, entry, rules, claim = self.build("rust")
        args = array_chain.requirements(raw, "rust", entry, contracts.load(self.db, name))
        prepared = array_chain.prepare(raw, "rust", entry, claim, rules, args)
        text, names = array_chain.module(raw, "rust", entry, claim, rules, prepared)
        kernel.check_lean_module(text, names)
        # A valid call to the other branch must not validate the old route.
        other = raw.replace(b"{ outer1(", b"{ apply(")
        self.assertNotEqual(raw, other)
        self.assertEqual(array_chain.resolve(other, "rust", entry)[0][1][0]["fn"], "apply")
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(text.replace(str(list(raw)), str(list(other))), names)
        # Keep the raw source and forge only the selected path.
        forged = text.replace("[scope1, scope2]", "[sibling1, scope2]")
        self.assertNotEqual(forged, text)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(forged, names)
        for target in [b"outer3", b"unknown", b"outer2"]:
            with self.assertRaises(ValueError):
                array_chain.resolve(raw.replace(b"{ fill(", b"{ "+target+b"(", 1), "rust", entry)
