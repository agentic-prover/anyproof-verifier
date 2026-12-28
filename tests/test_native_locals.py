"""Every initializer must be safe even if the result does not depend on it."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, kernel, planner, verified
from ap.core import Project
from ap.frontends import adapters


def source(lang, body):
    if lang == "rust":
        return ("pub fn count(n: i32, used: i32) -> i32 { " + body + " }").encode()
    text = "static int count(int n, int used) { " + body + " }"
    if lang == "java":
        text = "class Count { " + text + " }"
    return text.encode()


LANGS = ("c", "cpp", "java", "rust")
RULES = ["0 <= used <= n <= 100000"]
CLAIM = "result == 2 * n - 2 * used"


class NativeLocalTests(unittest.TestCase):
    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_native_assignments(self):
        for lang in LANGS:
            with self.subTest(lang=lang):
                body = ("let rest: i32 = n-used; let bytes = rest*2; bytes" if lang == "rust" else
                        "int rest = n-used; int bytes = rest*2; return bytes;")
                raw = source(lang, body)
                symbol = "Count.count" if lang == "java" else "count"
                report = verified.prove(raw, lang, symbol, CLAIM, RULES)
                self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
                self.assertEqual(report["proof"]["machine_theorem"], "nativeLocalContract")
                self.assertIn("theorem stepsInRange", report["proof"]["theorem"])
                self.assertFalse(report["proof"]["direct_return"])
                self.assertEqual(report["end_to_end"], "not established")
                self.assertEqual(verified.infer(raw, lang, symbol), "result == n * 2 - used * 2")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_native_local_bound(self):
        raw = source("rust", "let remaining = n-used; 2*remaining")
        args = raw, "rust", "count", "0 <= result <= 2 * n", RULES
        report = verified.prove(*args)
        self.assertEqual(report["proof"]["machine_theorem"], "nativeLocalBound")
        self.assertIn("theorem nativeLocalBound", report["proof"]["theorem"])
        replayed = verified.prove(*args, replay=report)
        self.assertEqual(replayed["proof"]["theorem_sha256"], report["proof"]["theorem_sha256"])
        with self.assertRaisesRegex(ValueError, "mismatch"):
            verified.prove(raw.replace(b"n-used", b"n+used"), *args[1:], replay=report)

    def test_unused_overflow(self):
        for lang in LANGS:
            body = ("let unused = n+1; n" if lang == "rust" else "int unused = n+1; return n;")
            with self.subTest(lang=lang):
                report = verified.prove(source(lang, body), lang, "count", "result == n", [])
                self.assertEqual(report["status"], "proof_withheld")
                self.assertEqual(report["model_witness"]["n"], 2147483647)
                self.assertIn("intermediate", report["reason"])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_initializer_drift(self):
        # Simulate a faulty solver that omits every intermediate range check.
        raw = source("cpp", "int unused = n+1; return n;")
        true_obligation = verified.obligation
        def omit(*args):
            fields = list(true_obligation(*args))
            fields[6] = []
            return tuple(fields)
        with patch.object(verified, "obligation", omit), self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(raw, "cpp", "count", "result == n", [])
        # A dropped unused declaration must also break the source theorem.
        original = verified.native_source
        def drop(*args):
            names, node = original(*args)
            node._initializers = node._initializers[1:]
            return names, node
        raw = source("c", "int first = n+1; int second = n-used; return second;")
        with patch.object(verified, "native_source", drop), patch.object(verified, "native_reference", drop), \
                self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(raw, "c", "count", "result == n-used", RULES)

    def test_unsupported_locals(self):
        for body in ("int n = used; return n;", "int x = x+1; return x;",
                     "int x = n; x = used; return x;", "int x = n; int x = used; return x;",
                     "int x = n, y = used; return x;", "int x; return n;",
                     "long x = n; return n;", "int x = n++; return x;", "int x = n; return x; used++;"):
            with self.subTest(body=body), self.assertRaises(ValueError):
                verified.native_source(source("c", body), "c", "count")
        for body in ("let mut a = n; a", "let n = used; n", "let x: u32 = 4; n",
                     "let x = n; x;", "let x = n; let y = x; y += 1; y"):
            with self.subTest(body=body), self.assertRaises(ValueError):
                verified.native_source(source("rust", body), "rust", "count")

    def test_native_local_plan(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            for lang, name in (("c", "count.c"), ("cpp", "count.cpp"), ("rust", "count.rs"), ("java", "Count.java")):
                body = ("let remaining = n-used; 2*remaining" if lang == "rust" else
                        "int remaining = n-used; return 2*remaining;")
                (root / name).write_bytes(source(lang, body))
                symbol = "Count.count" if lang == "java" else "count"
                contracts.refresh(db, name)
                contracts.specify(db, name, symbol, requires=RULES, ensures=[CLAIM, "0 <= result <= 2*n"])
                path = contracts.file_for(db, name)
                before = path.read_bytes()
                for claim in (CLAIM, "0 <= result <= 2*n"):
                    with self.subTest(lang=lang, claim=claim):
                        plan = planner.plan(db, name, symbol, claim)
                        self.assertEqual(plan.get("origin"), "source_contract")
                        self.assertFalse(plan["requires_execution"])
                        self.assertEqual(plan["certify_args"], dict(path=name, symbol=symbol, claim=claim, requires=RULES))
                self.assertEqual(path.read_bytes(), before)
                (root / name).write_bytes(source(lang, body.replace("2", "3")))
                self.assertIsNone(planner.source_plan(db, name, symbol, CLAIM))
