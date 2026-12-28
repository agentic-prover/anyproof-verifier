"""Integration tests for source-bound guarded contracts, inference and replay."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import conditional, contracts, kernel, planner, verified
from ap.core import Project
from ap.frontends import adapters

CASES = {
    "count.py": "def count(n: int, used: int):\n    if n == used:\n        return 0\n    return 2 * (n - used)\n",
    "count.c": "static int count(int n, int used) { if (n == used) return 0; return 2 * (n - used); }",
    "count.cpp": "static int count(int n, int used) { if (n == used) return 0; return 2 * (n - used); }",
    "Count.java": "class Count { static int count(int n, int used) { if (n == used) return 0; return 2 * (n - used); } }",
    "count.rs": "pub fn count(n: i32, used: i32) -> i32 { if n == used { 0 } else { 2 * (n - used) } }",
}
CLAIM = "result == 2 * n - 2 * used"
RULES = ["0 <= used <= n <= 100000"]


class GuardedChecks(unittest.TestCase):
    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_guarded_certification(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            for name, text in CASES.items():
                with self.subTest(name=name):
                    (root / name).write_text(text)
                    symbol = "Count.count" if name.endswith(".java") else "count"
                    contracts.refresh(db, name)
                    contracts.specify(db, name, symbol, requires=RULES, ensures=[CLAIM])
                    path = contracts.file_for(db, name)
                    before = path.read_bytes()
                    plan = planner.source_plan(db, name, symbol, CLAIM)
                    self.assertEqual(plan["origin"], "source_contract")
                    report = contracts.source_proof(db, **plan["certify_args"])
                    self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
                    self.assertEqual(report["proof"]["format"], conditional.FORMAT)
                    self.assertEqual("bytecode_proof" in report, name.endswith(".py"))
                    self.assertEqual(report["end_to_end"], "not established")
                    self.assertEqual(before, path.read_bytes())

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_guarded_range(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            (root / "delay.py").write_text("def delay(n: int):\n    if n < 0:\n        return 0\n    return n\n")
            report = verified.check(db, "delay.py", "delay")
            self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
            self.assertEqual(report["claim"], "result == (0 if n < 0 else n)")
            self.assertEqual(report["inferred_bound"]["claim"], "0 <= result")
            self.assertEqual(report["inferred_bound"]["status"], "kernel_checked")
            self.assertTrue(report["review_intent"])
            self.assertIn("bytecode_proof", report)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_guarded_replay(self):
        raw = b"int add(int n) { if (n == 2147483647) return n; return n+1; }"
        args = raw, "c", "add", "n <= result <= 2147483647", []
        result = verified.prove(*args)
        self.assertEqual(result["status"], "kernel_checked")
        self.assertEqual(verified.prove(*args, replay=result)["proof"]["theorem_sha256"],
                         result["proof"]["theorem_sha256"])
        with self.assertRaises(ValueError):
            verified.prove(raw.replace(b"==", b"!="), *args[1:], replay=result)
        result["proof"]["theorem"] += "-- changed"
        with self.assertRaises(ValueError):
            verified.prove(*args, replay=result)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            (root / "add.c").write_bytes(raw)
            contracts.refresh(db, "add.c")
            contracts.specify(db, "add.c", "add", ensures=[args[3]])
            saved = contracts.save_proof(db, "add.c", "add", args[3], [])
            self.assertEqual(saved["status"], "kernel_checked", saved.get("reason"))
            contracts.replay_lean.cache_clear()
            unit = contracts.load(db, "add.c")["units"]["add"]
            record = next(c["evidence"] for c in unit["clauses"] if c["text"] == args[3])
            self.assertEqual(record["status"], "proved")
            self.assertIsInstance(record["certificate"], contracts.LeanReceipt)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_guarded_translator_drift(self):
        raw = CASES["count.cpp"].encode()
        original = conditional.parse
        def wrong(*args):
            names, test, yes, no = original(*args)
            return names, test, no, yes
        with patch.object(conditional, "parse", wrong), self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(raw, "cpp", "count", "result >= 0", RULES)

    def test_guarded_violations(self):
        for guard, yes, no in [("n+1 > 0", "n", "n"), ("n == 2147483647", "n+1", "n"),
                               ("n != 2147483647", "n", "n+1")]:
            raw = f"int f(int n) {{ if ({guard}) return {yes}; return {no}; }}".encode()
            result = verified.prove(raw, "c", "f", "result >= n", [])
            self.assertEqual(result["model_witness"], {"n": verified.HI})
            self.assertEqual(result["status"], "proof_withheld")
        for name, source in CASES.items():
            lang = verified.LANG[Path(name).suffix]
            self.assertEqual(verified.infer(source.encode(), lang, "count", RULES), "result == 2 * (n - used)")
            result = verified.prove(source.replace("==", "!=").encode(), lang, "count", CLAIM, RULES)
            self.assertEqual(result["status"], "proof_withheld")
            self.assertNotEqual(result["model_witness"]["n"], result["model_witness"]["used"])
            with self.assertRaises(ValueError):
                verified.prove(source.encode(), lang, "count", CLAIM, ["n < n"])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_guarded_braces(self):
        raw = (b"int wait_seconds(int deadline, int now) {\n    if (now >= deadline) {\n"
               b"        return 0;\n    }\n    return deadline - now;\n}\n")
        rules = ["0 <= deadline <= 86400", "0 <= now <= 86400"]
        for lang in ("cpp", "c", "java"):
            source = b"class Clock { static " + raw + b"}" if lang == "java" else raw
            args = lang, "wait_seconds", "0 <= result <= deadline", rules
            with self.subTest(lang=lang):
                result = verified.prove(source, *args)
                self.assertEqual(result["status"], "kernel_checked")
                for replacement in (b"now++; return 0;", b"return 0; return 1;", b""):
                    with self.assertRaises(ValueError):
                        verified.prove(source.replace(b"return 0;", replacement), *args)
