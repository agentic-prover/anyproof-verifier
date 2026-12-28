"""Consecutive signed guards must agree with the full declaration and claim."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, kernel, planner, two_guards, verified
from ap.core import Project
from ap.frontends import adapters

C = b"""int clip(int value, int low, int high) {
  if (value > high) return high;
  if (value < low) { return low; }
  return value;
}"""
RUST = b"""// Ordered endpoints.
pub fn clip(value: i32, low: i32, high: i32) -> i32 {
  if value > high { return high; }
  if value < low { return low; }
  value
}"""
EXPECTED = "result == (low if value < low else (high if value > high else value))"
RULES = ["low <= high"]


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class TwoGuardTests(unittest.TestCase):
    def test_two_guard_document(self):
        splice = bytes([92, 10])
        raw = b"/* glib/gmacros.h example " + splice + b" * CLAMP(x, lo, hi) */\n" + C
        proof = verified.prove(raw, "c", "clip", EXPECTED, RULES)
        self.assertIn("theorem documentedTwo", proof["proof"]["theorem"])
        with self.assertRaises(ValueError):
            verified.prove(raw.replace(b"example", b"changed"), "c", "clip", EXPECTED, RULES, replay=proof)
        for prefix in (b"/* *" + splice + b"/ int extra; */", b"/* ??/\n */", b"/* /* */",
                       b"/* no end", b"/* */ int x;", b"/* */ // more\n", b"// ??/\n"):
            with self.assertRaises(ValueError):
                verified.prove(prefix + C, "c", "clip", EXPECTED, RULES)
        with patch.object(two_guards, "native_body", return_value=C):
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                verified.prove(b"/* */ int x;" + C, "c", "clip", EXPECTED, RULES)

    def test_two_guard_order(self):
        for lang, raw in (("c", C), ("cpp", C), ("rust", RUST)):
            r = verified.prove(raw, lang, "clip", EXPECTED, RULES)
            self.assertEqual(r["proof"]["machine_theorem"], "AffineVC.twoSound")
            self.assertEqual(r["end_to_end"], "not established")
            self.assertNotEqual(verified.infer(raw, lang, "clip"), EXPECTED)
            result = verified.prove(raw, lang, "clip", EXPECTED, [])
            self.assertEqual(result["status"], "proof_withheld")
            w = result["model_witness"]
            self.assertGreater(w["low"], w["high"])
            with self.assertRaises(ValueError):
                verified.prove(raw, lang, "clip", EXPECTED, RULES + ["low > high"])

    def test_two_guard_wrong_arm(self):
        changed = C.replace(b"return high", b"return low")
        bad = verified.prove(changed, "c", "clip", EXPECTED, RULES)
        self.assertEqual(bad["status"], "proof_withheld")
        w = bad["model_witness"]
        self.assertTrue(w["low"] < w["high"] < w["value"])
        bound = verified.prove(changed, "c", "clip", "low <= result <= high", RULES)
        self.assertEqual(bound["status"], "kernel_checked")
        for source in (C + b" int x;", C.replace(b"return high", b"return high++"),
                       C.replace(b"return low", b"return read()"), b"// error\\\n" + C):
            with self.assertRaises(ValueError):
                verified.prove(source, "c", "clip", EXPECTED, RULES)
        with self.assertRaises(ValueError):
            verified.prove(C, "c", "clip", EXPECTED + " or True", RULES)

    def test_two_guard_translation(self):
        original = two_guards.parse(C, "c", "clip")
        for target in (C.replace(b"return low", b"return high"), C.replace(b"value > high", b"value < high")):
            with patch.object(two_guards, "parse", return_value=original):
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    verified.prove(target, "c", "clip", EXPECTED, RULES)

    def test_two_guard_saved(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            db = Project(root, adapters())
            path = "clip.rs"
            (root / path).write_bytes(RUST)
            contracts.refresh(db, path)
            contracts.specify(db, path, "clip", requires=RULES, ensures=[EXPECTED], effects=["No side effects"])
            for text in (EXPECTED, "No side effects"):
                plan = planner.source_plan(db, path, "clip", text)
                saved = contracts.save_proof(db, **plan["certify_args"])
                self.assertTrue(saved.get("saved"), saved.get("reason"))
            contracts.replay_lean.cache_clear()
            self.assertEqual(contracts.state(contracts.load(db, path)["units"]["clip"]), "checked")
            (root / path).write_bytes(RUST.replace(b"return high", b"return low"))
            self.assertEqual(contracts.state(contracts.load(db, path)["units"]["clip"]), "stale")
