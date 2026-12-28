"""Require proof replay and refusal on drift in a counted loop."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import contracts, kernel, loop, planner, verified
from ap.core import Project
from ap.frontends import adapters
from test_counted_loop import SOURCES

RULES = ["0 <= used <= n <= 100000"]
CLAIM = "result == 2 * n - 2 * used"


class LoopDiagnostics(unittest.TestCase):
    def test_unsupported_loop_feedback(self):
        py = SOURCES["python"]
        cases = [
            ("count.py", py.replace("+= 2", "+= i * i")),
            ("count.py", py.replace("+= 2", "+= n + i")),
            ("count.py", py.replace("range(n - used)", "range(1, n)")),
            ("count.py", py.replace("total += 2", "if i == 4: break")),
            ("count.py", py.replace("for i in range(n - used):", "while total < n:")),
            ("count.py", py.replace("total += 2", "for j in range(n): total += 2")),
            ("count.c", SOURCES["c"].replace("i <", "i <=")),
            ("count.cpp", SOURCES["cpp"].replace("i++", "i += 2")),
            ("Count.java", SOURCES["java"].replace("total += 2", "total += i * i")),
            ("count.rs", SOURCES["rust"].replace("0..", "0..=")),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            for name, raw in cases:
                symbol = "Count.count" if name.endswith(".java") else "count"
                (root / name).write_text(raw)
                for claim in (CLAIM, None):
                    with self.subTest(name=name, raw=raw, claim=claim):
                        r = verified.check(db, name, symbol, claim, RULES)
                        self.assertEqual(r["status"], "proof_withheld")
                        self.assertEqual(r.get("category"), "unsupported_loop", str(r)[:300])
                        self.assertNotIn("proof", r)
                        self.assertNotIn("model_witness", r)
            self.assertFalse((root / ".anyproof/contracts").exists())

    def test_unresolved_loop_caller(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            helper = "def twice(n: int) -> int:\n    total = 0\n    for i in range(2):\n        total += n + 0\n    return total\n"
            caller = "from fees import twice\n\ndef checkout(n: int) -> int:\n    return twice(n)\n"
            for name, symbol, raw in [("fees.py", "twice", helper), ("checkout.py", "checkout", caller)]:
                (root / name).write_text(raw)
                contracts.refresh(db, name)
                contracts.specify(db, name, symbol, requires=["n >= 0"], ensures=["result == n * 2"])
                data, _ = contracts.refresh(db, name)
            self.assertEqual(data["units"]["checkout"]["boundaries"][0]["status"], "proved")
            before = {p:p.read_bytes() for p in (root / ".anyproof/contracts").glob("*.json")}
            report = contracts.certify_file(db, "checkout.py")
            row = report["results"][0]
            self.assertEqual(row["status"], "proof_withheld")
            self.assertEqual(row["category"], "unresolved_dependency")
            gap, = row["unresolved_dependencies"]
            self.assertEqual((gap["path"], gap["symbol"], gap["category"]), ("fees.py", "twice", "unsupported_loop"))
            self.assertNotIn("save_args", row)
            self.assertTrue(all(p.read_bytes() == b for p,b in before.items()))
            (root / "fees.py").write_text("def twice(n: int) -> int: return n * 2")
            self.assertFalse(contracts.unresolved_outputs(db, data["units"]["checkout"]))

    def test_loop_feedback_boundaries(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            (root / "count.c").write_text(SOURCES["c"])
            r = verified.check(db, "count.c", "count", CLAIM, ["n == 1073741824", "used == 0"])
            self.assertIn("model_witness", r)
            self.assertNotIn("category", r)
            self.assertIsNone(loop.unsupported_reason(b"int f(int x) { /* while */ return x; }", "c", "f"))
            self.assertIsNone(loop.unsupported_reason(SOURCES["python"].encode(), "python", "count"))
            self.assertIsNone(loop.unsupported_reason(SOURCES["c"].encode(), "c", "other"))


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class LoopChecks(unittest.TestCase):
    def test_loop_languages(self):
        for lang, source in SOURCES.items():
            with self.subTest(lang=lang):
                raw = source.encode()
                symbol = "Count.count" if lang == "java" else "count"
                claim = verified.infer(raw, lang, symbol, RULES)
                self.assertEqual(claim, "result == (n - used) * 2")
                r = verified.prove(raw, lang, symbol, claim, RULES)
                self.assertEqual(r["status"], "kernel_checked")
                self.assertEqual(r["end_to_end"], "not established")
                self.assertEqual("bytecode_proof" in r, lang == "python")
                code = r["proof"]["theorem"]
                self.assertIn("#print axioms AffineVC.traceUnique", code)
                self.assertIn("#print axioms AffineVC.guardCorrespondence", code)
                self.assertIn("guardedExecution", code.split("theorem checkedLoop :")[1])
                self.assertEqual(r["proof"]["format"], "anyproof-lean-counted-loop-v2")

    def test_loop_signed_updates(self):
        for lang, source in SOURCES.items():
            symbol = "Count.count" if lang == "java" else "count"
            for update in ("total -= 2", "total = total + 2", "total = total - 2"):
                with self.subTest(lang=lang, update=update):
                    raw = source.replace("total += 2", update).encode()
                    equation = verified.infer(raw, lang, symbol, RULES)
                    expected = "result == " + ("0 - " if "-" in update else "") + "(n - used) * 2"
                    self.assertEqual(equation, expected)
                    r = verified.prove(raw, lang, symbol, equation, RULES)
                    self.assertEqual(r["status"], "kernel_checked", r.get("reason"))
                    self.assertIn("readUpdatedLoop", r["proof"]["theorem"])
                    self.assertIn("subtractionAgreement", r["proof"]["theorem"])
                    self.assertEqual("bytecode_proof" in r, lang == "python")

    def test_loop_update_drift(self):
        raw = SOURCES["python"].replace("total += 2", "total -= 2").encode()
        words = loop.compiled(raw, "count", ["n", "used"])
        self.assertIn("(122, 23)", words)
        with patch.object(loop, "compiled", return_value=words.replace("(122, 23)", "(122, 0)")):
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                verified.prove(raw, "python", "count", "result == 0 - (n - used) * 2", RULES)
        raw = SOURCES["c"].replace("total += 2", "total = total - 2").encode()
        names, start, stop, _ = loop.parse(raw, "c", "count")
        with patch.object(loop, "parse", return_value=(names, start, stop, 2)):
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                verified.prove(raw, "c", "count", CLAIM, RULES)
        for lang, source in SOURCES.items():
            symbol = "Count.count" if lang == "java" else "count"
            with self.assertRaises(ValueError):
                loop.parse(source.replace("total += 2", "total = used - 2").encode(), lang, symbol)
            if lang != "python":
                bad = source.replace("total += 2", "total -= 2").encode()
                r = verified.prove(bad, lang, symbol, "result == 0 - (n - used) * 2",
                                   ["n == 1073741825", "used == 0"])
                self.assertEqual(r["status"], "proof_withheld")
                self.assertIn("32-bit", r["reason"])

    def test_loop_empty_range(self):
        raw = SOURCES["python"].encode()
        claim = verified.infer(raw, "python", "count", [])
        self.assertIn("if", claim)
        r = verified.prove(raw, "python", "count", claim, [])
        self.assertEqual(r["status"], "kernel_checked")
        r = verified.prove(raw, "python", "count", CLAIM, [])
        self.assertEqual(r["status"], "proof_withheld")
        self.assertLess(r["model_witness"]["n"], r["model_witness"]["used"])

    def test_loop_overflow(self):
        for lang in ("rust", "cpp", "c", "java"):
            raw = SOURCES[lang].encode()
            for rules in [["n == 1073741824", "used == 0"], ["n == 2147483647", "used == -1"]]:
                result = verified.prove(raw, lang, "count", CLAIM, rules)
                self.assertEqual(result["status"], "proof_withheld")
                self.assertIn("32-bit", result["reason"])

    def test_loop_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            name = "count.rs"
            (root / name).write_text(SOURCES["rust"])
            contracts.refresh(db, name)
            claim = "0 <= result <= 200000"
            contracts.specify(db, name, "count", requires=RULES, ensures=[claim])
            plan = planner.source_plan(db, name, "count", claim)
            result = contracts.save_proof(db, **plan["certify_args"])
            self.assertTrue(result.get("saved"), result.get("reason"))
            contracts.replay_lean.cache_clear()
            self.assertEqual(contracts.state(contracts.load(db, name)["units"]["count"]), "checked")
            result["proof"]["theorem_sha256"] = "0" * 64
            with self.assertRaisesRegex(ValueError, "mismatch"):
                verified.prove(SOURCES["rust"].encode(), "rust", "count", claim, RULES, replay=result)
            (root / name).write_text(SOURCES["rust"].replace("+= 2", "+= 3"))
            self.assertNotEqual(contracts.state(contracts.load(db, name)["units"]["count"]), "checked")

    def test_loop_instruction_drift(self):
        raw = SOURCES["python"].encode()
        original = loop.compiled(raw, "count", ["n", "used"])
        for old, new in [("(122, 10)", "(122, 0)"), ("(93, 7)", "(93, 6)")]:
            self.assertIn(old, original)
            with patch.object(loop, "compiled", return_value=original.replace(old, new)):
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    verified.prove(raw, "python", "count", CLAIM, RULES)

    def test_loop_source_drift(self):
        raw = SOURCES["c"].encode()
        names, start, limit, _ = loop.parse(raw, "c", "count")
        with patch.object(loop, "parse", return_value=(names, start, limit, 3)):
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                verified.prove(raw, "c", "count", "result == 3 * (n - used)", RULES)

    def test_loop_guard_drift(self):
        raw = SOURCES["c"].encode()
        names, _, _, _, _, body, lean, post, _ = loop.prepare(raw, "c", "count", CLAIM, RULES)
        code, inventory = loop.module(raw, "c", "count", names, RULES, CLAIM, [0, 0, 0], body, lean, post)
        # Both branches of the operational semantics now use an inclusive guard.
        wrong = code.replace("exit : ¬ i < limit", "exit : ¬ i ≤ limit").replace(
            "enter : i < limit", "enter : i ≤ limit")
        self.assertEqual(wrong.count("i ≤ limit)"), code.count("i ≤ limit)") + 2)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            kernel.check_lean_module(wrong, inventory)
