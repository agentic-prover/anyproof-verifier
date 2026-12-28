"""No event or normal return claims without full source, safety and scope checks."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, kernel, native_frame, planner
from ap.core import Project
from ap.frontends import adapters
from test_piecewise import RULES, SOURCES

CLAIM = "No side effects"


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class NativeFrameTests(unittest.TestCase):
    def test_native_observations(self):
        for lang in ("c", "cpp", "java", "rust"):
            with self.subTest(lang=lang):
                symbol = "Clock.wait_seconds" if lang == "java" else "wait_seconds"
                raw = SOURCES[lang]
                result = native_frame.prove(raw, lang, symbol, CLAIM, RULES)
                self.assertEqual(result["status"], "kernel_checked")
                self.assertEqual(result["end_to_end"], "not established")
                self.assertIn("explicitFrame", result["proof"]["theorem"])
                cert = contracts.compact_proof(result)
                with self.assertRaises(ValueError):
                    native_frame.prove(raw, lang, symbol, "No exceptions for valid inputs", RULES, cert)
                with self.assertRaises(ValueError):
                    native_frame.prove(raw, lang, symbol, CLAIM, [])
                with self.assertRaises(ValueError):
                    native_frame.prove(raw.replace(b"deadline - now", b"do_log(now)"), lang, symbol, CLAIM, RULES)

    def test_closed_event_phrase(self):
        claim = "No side effects or allocations"
        r = native_frame.prove(SOURCES["java"], "java", "Clock.wait_seconds", claim, RULES)
        self.assertIn("theorem exactPhrase", r["proof"]["theorem"])
        for changed in (claim + " except logging", "No delays or writes", "No writes or I/O or reads"):
            with self.assertRaises(ValueError):
                native_frame.prove(SOURCES["java"], "java", "Clock.wait_seconds", changed, RULES)
        with self.assertRaises(ValueError):
            native_frame.prove(SOURCES["java"], "java", "Clock.wait_seconds", "No writes or I/O",
                               RULES, contracts.compact_proof(r))

    def test_native_frame_receipt(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            db = Project(root, adapters())
            name, symbol = "Clock.java", "Clock.wait_seconds"
            (root / name).write_bytes(SOURCES["java"])
            saved, _ = contracts.refresh(db, name)
            unit = saved["units"][symbol]
            for rule in RULES:
                contracts.add(unit, "requires", rule, "agent")
            claim = "No exceptions for valid inputs"
            contracts.add(unit, "raises", claim, "agent")
            contracts.store(db, saved)
            plan = planner.source_plan(db, name, symbol, claim)
            checked = contracts.source_proof(db, **plan["certify_args"])
            result = contracts.save_proof(db, **checked["save_args"])
            self.assertTrue(result.get("saved"), result.get("reason"))
            contracts.replay_lean.cache_clear()
            saved = contracts.load(db, name)
            unit = saved["units"][symbol]
            clause = unit["clauses"][-1]
            evidence = clause["evidence"]
            self.assertIsInstance(evidence["certificate"], contracts.LeanReceipt)
            altered = dict(clause, kind="effects")
            evidence = dict(evidence, obligation_sha256=contracts.obligation(unit, altered))
            with self.assertRaises(ValueError):
                contracts.restore_lean(SOURCES["java"], name, saved["sha256"], symbol, unit, altered, evidence, saved)
