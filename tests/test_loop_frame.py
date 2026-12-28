"""Check observable outcomes separately from the arithmetic result."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, kernel, loop, planner, verified
from ap.core import Project
from ap.frontends import adapters
from test_counted_loop import SOURCES
from test_param_loop import CLAIM, RULES, source

PURE = "No side effects"
NORMAL = "No exceptions for valid inputs"


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class FrameChecks(unittest.TestCase):
    def test_loop_observations(self):
        for lang in SOURCES:
            symbol = "Count.count" if lang == "java" else "count"
            for raw, claim in ((source(lang), NORMAL), (SOURCES[lang].replace("+= 2", "-= 2").encode(), PURE)):
                with self.subTest(lang=lang, claim=claim):
                    r = verified.prove(raw, lang, symbol, claim, RULES)
                    self.assertEqual(r["status"], "kernel_checked", r.get("reason"))
                    self.assertEqual(r["proof"]["format"], loop.FRAME)
                    self.assertIn("AffineVC.loopObservation", r["proof"]["theorem"])
                    self.assertEqual(r["end_to_end"], "not established")
                    self.assertEqual("bytecode_proof" in r, lang == "python")
            if lang != "python":
                for claim in (PURE, NORMAL):
                    r = verified.prove(source(lang), lang, symbol, claim, ["n == 2", "used == 2147483647"])
                    self.assertEqual(r["status"], "proof_withheld")
                    self.assertNotIn("proof", r)

    def test_loop_frame_drift(self):
        raw = source("python")
        r = verified.prove(raw, "python", "count", PURE, [])
        text = r["proof"]["theorem"]
        names = {line.split()[-1] for line in text.splitlines() if line.startswith("#print axioms")}
        for old, new in (("a h es (some a) h es", "a h es (some a) h []"),
                         ("(124, 1), (122, 13)", "(124, 1), (122, 23)"),
                         (str(list(PURE.encode())), str(list(NORMAL.encode()))),
                         ("(bad : ¬ (branchSafe", "(bad : (branchSafe")):
            self.assertEqual(text.count(old), 1)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check_lean_module(text.replace(old, new), names)
        with self.assertRaises(ValueError):
            verified.prove(raw, "python", "count", NORMAL, [], replay=r)
        for update in (b"print(used)", b"total += f(used)", b"raise ValueError()", b"used += 1"):
            with self.assertRaises(ValueError):
                verified.prove(raw.replace(b"total += used", update), "python", "count", PURE, [])

    def test_loop_frame_receipts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            db = Project(root, adapters())
            for lang, name, claim in (("python", "count.py", PURE), ("c", "count.c", NORMAL)):
                raw = source(lang)
                (root / name).write_bytes(raw)
                contracts.refresh(db, name)
                contracts.specify(db, name, "count", requires=RULES, ensures=[CLAIM],
                                  **{loop.OUTCOMES[claim]: [claim]})
                plan = planner.source_plan(db, name, "count", claim)
                self.assertIsNotNone(plan)
                saved = contracts.save_proof(db, **plan["certify_args"])
                self.assertTrue(saved.get("saved"), saved.get("reason"))
                contracts.replay_lean.cache_clear()
                unit = contracts.load(db, name)["units"]["count"]
                self.assertEqual(contracts.state(unit), "unchecked")
                clause = next(c for c in unit["clauses"] if c["text"] == claim)
                self.assertIsInstance(clause["evidence"]["certificate"], contracts.LeanReceipt)
                result = contracts.save_proof(db, name, "count", CLAIM, RULES)
                self.assertTrue(result.get("saved"), result.get("reason"))
                contracts.replay_lean.cache_clear()
                self.assertEqual(contracts.state(contracts.load(db, name)["units"]["count"]), "checked")
                (root / name).write_bytes(raw.replace(b"+= used", b"+= n"))
                self.assertEqual(contracts.state(contracts.load(db, name)["units"]["count"]), "stale")
            (root / "other.py").write_bytes(source("python"))
            contracts.refresh(db, "other.py")
            contracts.specify(db, "other.py", "count", requires=RULES, ensures=[PURE])
            self.assertIsNone(planner.source_plan(db, "other.py", "count", PURE))
            r = contracts.source_proof(db, "other.py", "count", PURE, RULES)
            self.assertEqual(r["status"], "proof_withheld")
            self.assertNotIn("save_args", r)
