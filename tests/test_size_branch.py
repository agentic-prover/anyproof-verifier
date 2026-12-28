"""Unsigned capacities and independently read C++17 declarations."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, kernel, planner, size_branch, verified
from ap.core import Project
from ap.frontends import adapters

RAW = b"""#include <cstddef>

// Remaining capacity before the next chunk.
std::size_t remaining(std::size_t limit, std::size_t count) {
  if (count >= limit) return 0;
  return limit - count;
}
"""
CLAIM = "result == (0 if count >= limit else limit - count)"


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class SizeTests(unittest.TestCase):
    def test_size_exact_aliases(self):
        from ap import effects
        phrase = "none: pure function of limit and count"
        for text in (phrase, "None", "nothing", "No mutable state is read or changed."):
            r = size_branch.frame(RAW, "remaining", text, [])
            self.assertIn("theorem checkedSizeAlias", r["proof"]["theorem"])
            self.assertEqual(r["claim"], text)
            wrong = "effects" if text in ("None", "nothing") else "raises"
            self.assertFalse(effects.supported("remaining.cpp", {"kind": wrong, "text": text}))
        for invalid in (phrase + " or I/O", phrase.replace("limit", "size"),
                        "none: pure function of count and limit", "None\n#eval 1"):
            with self.assertRaises(ValueError):
                size_branch.frame(RAW, "remaining", invalid, [])
        with self.assertRaises(ValueError):
            size_branch.frame(RAW, "remaining", "No side effects", [], replay={
                k: r["proof"][k] for k in ("format", "parameters", "feasible_input", "theorem_sha256")})

    def test_size_full_domain(self):
        self.assertEqual(verified.infer(RAW, "cpp", "remaining"), CLAIM)
        r = verified.prove(RAW, "cpp", "remaining", CLAIM, [])
        self.assertEqual(r["status"], "kernel_checked")
        self.assertEqual(r["proof"]["machine_theorem"], "AffineVC.sizeSound")
        self.assertEqual(r["end_to_end"], "not established")
        wrong = CLAIM.replace("limit - count", "count - limit")
        maximum = size_branch.MAX
        bad = verified.prove(RAW, "cpp", "remaining", wrong, [f"limit == {maximum}", "count == 0"])
        self.assertEqual(bad["model_witness"], {"limit": maximum, "count": 0})
        wrap = RAW.replace(b"limit - count", b"count - limit")
        failed = verified.prove(wrap, "cpp", "remaining", wrong, [])
        self.assertIn("wrap", failed["reason"])
        self.assertEqual(failed["status"], "proof_withheld")
        with self.assertRaises(ValueError):
            verified.prove(RAW, "cpp", "remaining", CLAIM, [f"limit > {maximum}"])
        with self.assertRaises(ValueError):
            verified.prove(RAW, "cpp", "remaining", CLAIM, ["count == 0"], replay=r)

    def test_size_closed_syntax(self):
        for raw in (RAW.replace(b"// Remaining", b"// slash" + bytes([92]) + b"\n// Remaining"),
                    RAW.replace(b"<cstddef>", b'"cstddef"'), RAW.replace(b"std::size_t count", b"int count"),
                    RAW.replace(b"limit - count", b"limit - count - 1"), RAW + b"int other;",
                    RAW.replace(b"return 0", b"return other()")):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                size_branch.parse(raw, "remaining")

    def test_size_frame(self):
        claim = "No side effects"
        r = size_branch.frame(RAW, "remaining", claim, [])
        self.assertEqual(r["status"], "kernel_checked")
        self.assertEqual(r["end_to_end"], "not established")
        self.assertIn("sizeFrameSound", r["proof"]["theorem"])
        with self.assertRaises(ValueError):
            size_branch.frame(RAW, "remaining", "never", [], contracts.compact_proof(r))
        with self.assertRaises(ValueError):
            size_branch.frame(RAW.replace(b"limit - count", b"count - limit"), "remaining", claim, [])
        with self.assertRaises(ValueError):
            size_branch.frame(RAW.replace(b"return 0", b"throw 0"), "remaining", "No exceptions", [])

    def test_size_stored_claim(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            name = "remaining.cpp"
            db = Project(root, adapters())
            (root / name).write_bytes(RAW)
            saved, _ = contracts.refresh(db, name)
            unit = saved["units"]["remaining"]
            self.assertEqual([p["name"] for p in unit["interface"]["params"]], ["limit", "count"])
            contracts.add(unit, "ensures", CLAIM, "agent")
            contracts.store(db, saved)
            plan = planner.source_plan(db, name, "remaining", CLAIM)
            r = contracts.save_proof(db, **plan["certify_args"])
            self.assertTrue(r.get("saved"), r.get("reason"))
            contracts.replay_lean.cache_clear()
            self.assertEqual(planner.source_plan(db, name, "remaining", CLAIM)["saved_assurance"]["kernel"], "Lean 4")
            (root / name).write_bytes(RAW.replace(b">=", b"<="))
            self.assertIsNone(planner.source_plan(db, name, "remaining", CLAIM))
