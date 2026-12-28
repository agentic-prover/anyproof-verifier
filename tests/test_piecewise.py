"""A code-derived formula is a proposal. Lock it before testing a changed implementation."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import conditional, contracts, kernel, planner, verified
from ap.core import Project
from ap.frontends import adapters

RULES = ["0 <= deadline <= 86400", "0 <= now <= 86400"]
EXACT = "result == (0 if now >= deadline else deadline - now)"
BOUND = "0 <= result <= deadline"
NATIVE = b"int wait_seconds(int deadline, int now) { if (now >= deadline) { return 0; } return deadline - now; }"
SOURCES = {
    "c": NATIVE,
    "cpp": NATIVE,
    "java": b"class Clock { static " + NATIVE + b" }",
    "rust": b"fn wait_seconds(deadline: i32, now: i32) -> i32 { if now >= deadline { 0 } else { deadline - now } }",
    "python": b"def wait_seconds(deadline: int, now: int):\n    if now >= deadline:\n        return 0\n    return deadline - now\n",
}


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class PiecewiseTests(unittest.TestCase):
    def test_piecewise_languages(self):
        for lang, raw in SOURCES.items():
            with self.subTest(lang=lang):
                inferred = verified.infer(raw, lang, "wait_seconds", RULES)
                self.assertEqual(inferred, EXACT)
                result = verified.prove(raw, lang, "wait_seconds", inferred, RULES)
                self.assertEqual(result["status"], "kernel_checked")
                self.assertIn("guardedContract : pieceContract", result["proof"]["theorem"])
                self.assertEqual("bytecode_proof" in result, lang == "python")
                self.assertEqual(result["end_to_end"], "not established")
                changed = raw.replace(b"deadline - now", b"deadline - now - 1")
                violation = verified.prove(changed, lang, "wait_seconds", inferred, RULES)
                self.assertEqual(violation["status"], "proof_withheld")
                witness = violation["model_witness"]
                self.assertGreater(witness["deadline"], witness["now"])

    def test_piecewise_regression(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            path = "wait_seconds.cpp"
            file = root / path
            file.write_bytes(NATIVE)
            first = verified.check(db, path, "wait_seconds", requires=RULES)
            self.assertTrue(first["review_intent"])
            self.assertEqual(first["claim"], EXACT)
            self.assertEqual(first["status"], "kernel_checked")
            self.assertFalse(contracts.file_for(db, path).exists())
            contracts.refresh(db, path)
            contracts.specify(db, path, "wait_seconds", requires=RULES, ensures=[first["claim"]])
            plan = planner.plan(db, path, "wait_seconds", EXACT)
            self.assertEqual(plan["origin"], "source_contract")
            saved = contracts.save_proof(db, **plan["certify_args"])
            self.assertTrue(saved.get("saved"), saved.get("reason"))
            contracts.replay_lean.cache_clear()
            unit = contracts.load(db, path)["units"]["wait_seconds"]
            clause = next(c for c in unit["clauses"] if c["text"] == EXACT)
            self.assertEqual(clause["evidence"]["status"], "proved")
            file.write_bytes(NATIVE.replace(b"deadline - now", b"deadline - now - 1"))
            contracts.refresh(db, path)
            before = contracts.file_for(db, path).read_bytes()
            loose = verified.check(db, path, "wait_seconds", BOUND, RULES)
            self.assertEqual(loose["status"], "kernel_checked")
            result = contracts.source_proof(db, **plan["certify_args"])
            self.assertEqual(result["status"], "proof_withheld")
            self.assertIn("model_witness", result, result.get("reason"))
            self.assertEqual(before, contracts.file_for(db, path).read_bytes())

    def test_piecewise_claim_binding(self):
        # A different order and split point are allowed if results agree, including at equality.
        args = NATIVE, "cpp", "wait_seconds", "result == (deadline - now if deadline >= now else 0)", RULES
        proved = verified.prove(*args)
        self.assertEqual(proved["status"], "kernel_checked")
        with self.assertRaises(ValueError):
            verified.prove(*args[:3], EXACT, RULES, replay=proved)
        # Simulate mistranslating the requested formula as one the code actually satisfies.
        encode = conditional.encode_choice
        def swapped(test, yes, no, env):
            if getattr(yes, "value", None) == 1:
                yes.value = 0
            return encode(test, yes, no, env)
        wrong = EXACT.replace("(0 if", "(1 if")
        with patch.object(conditional, "encode_choice", swapped), self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(*args[:3], wrong, RULES)
        with self.assertRaises(ValueError):
            verified.prove(*args[:3], EXACT + " or True", RULES)
