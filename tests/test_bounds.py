"""Output inequalities must follow from a source-bound arithmetic theorem."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, kernel, verified
from ap.core import Project
from ap.frontends import adapters

FILES = {
    "count.c": "int count(int n,int used){return n-used;}",
    "count.cpp": "int count(int n,int used){return n-used;}",
    "count.rs": "pub fn count(n:i32,used:i32)->i32{n-used}",
    "Count.java": "class Count {static int count(int n,int used){return n-used;}}",
    "count.py": "def count(n: int, used: int): return n-used\n",
}
RULES = ["0 <= used <= n"]
CLAIM = "0 <= result <= n"


class BoundTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        for name, text in FILES.items():
            (self.root / name).write_text(text)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_output_bounds(self):
        for name in FILES:
            with self.subTest(name=name):
                r = verified.check(self.db, name, "count", CLAIM, RULES)
                self.assertEqual(r["status"], "kernel_checked", r.get("reason"))
                self.assertIn("theorem parsedBound", r["proof"]["theorem"])
                self.assertEqual(r["proof"]["format"], verified.BOUND_FORMAT)
                if name.endswith(".py"):
                    self.assertEqual(r["bytecode_claim"], "result == n - used")
                    self.assertIn("pythonSelection", r["proof"]["theorem"])

    def test_bad_bounds(self):
        for name in FILES:
            r = verified.check(self.db, name, "count", "0 < result <= n", RULES)
            self.assertEqual(r["status"], "proof_withheld")
            self.assertNotIn("proof", r)
            self.assertEqual(r["model_witness"]["used"], r["model_witness"]["n"])
        for claim in ["result <= result", "0 <= result < 2 < 3", "result < n # hi", "result <= used*n"]:
            self.assertEqual(verified.check(self.db, "count.py", "count", claim, RULES)["status"], "proof_withheld")
        overflow = verified.check(self.db, "count.c", "count", "result <= n", ["used >= 0"])
        self.assertIn("32-bit", overflow["reason"])
        impossible = verified.check(self.db, "count.py", "count", CLAIM, ["n < n"])
        self.assertIn("inconsistent", impossible["reason"])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_comparator_drift(self):
        original = verified.bound_terms

        def soften(tree, *args):
            tree.ops[0] = verified.ast.LtE()
            return original(tree, *args)

        with patch.object(verified, "bound_terms", soften):
            r = verified.check(self.db, "count.c", "count", "0 < result <= n", RULES)
        self.assertEqual(r["status"], "proof_withheld")
        self.assertIn("Lean rejected", r["reason"])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_bound_replay(self):
        args = self.db, "count.cpp", "count", "n + 1 > result >= 0", RULES
        report = verified.check(*args)
        self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
        p = self.root / "bound.json"
        p.write_text(json.dumps(report))
        with patch.object(verified.z3, "Solver", side_effect=AssertionError("solver used")):
            self.assertEqual(verified.check(*args, replay_path=p.name)["status"], "kernel_checked")
        wrong = verified.check(self.db, "count.cpp", "count", "n > result >= 0", RULES, p.name)
        self.assertEqual(wrong["status"], "proof_withheld")
        report["claim"] = "n > result >= 0"
        p.write_text(json.dumps(report))
        self.assertEqual(verified.check(self.db, "count.cpp", "count", report["claim"], RULES, p.name)["status"],
                         "proof_withheld")

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_saved_bound(self):
        name = "count.py"
        contracts.refresh(self.db, name)
        contracts.specify(self.db, name, "count", requires=RULES, ensures=[CLAIM])
        before = contracts.file_for(self.db, name).read_bytes()
        report = contracts.certify_file(self.db, name, exhaustive=True)
        self.assertEqual(report["status"], "all_claims_checked", str(report)[:480])
        self.assertEqual(report["results"][0]["certificate_format"], verified.BOUND_FORMAT)
        self.assertIn("bytecode_sha256", report["results"][0])
        self.assertEqual(before, contracts.file_for(self.db, name).read_bytes())

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_inferred_range(self):
        for name in ("count.py", "count.c"):
            r = verified.check(self.db, name, "count", None, RULES)
            self.assertEqual(r["status"], "kernel_checked", r.get("reason"))
            bound = r["inferred_bound"]
            self.assertTrue(bound["review_intent"])
            self.assertEqual(bound["claim"], CLAIM)
            self.assertEqual(bound["status"], "kernel_checked", bound.get("reason"))
            self.assertNotEqual(r["proof"]["theorem_sha256"], bound["proof"]["theorem_sha256"])
        p = self.root / "automatic.json"
        p.write_text(json.dumps(r))
        with patch.object(verified.z3, "Solver", side_effect=AssertionError("solver used")):
            replay = verified.check(self.db, "count.c", "count", CLAIM, RULES, p.name)
        self.assertEqual(replay["status"], "kernel_checked", replay.get("reason"))
        self.assertEqual(replay["claim"], CLAIM)
        with patch.object(verified, "infer_bound", return_value="0 < result <= n"):
            r = verified.check(self.db, "count.c", "count", None, RULES)
        self.assertEqual(r["status"], "kernel_checked")
        self.assertEqual(r["inferred_bound"]["status"], "proof_withheld")
        self.assertNotIn("proof", r["inferred_bound"])

    def test_numeric_range(self):
        raw = FILES["count.py"].encode()
        self.assertEqual(verified.infer_bound(raw, "python", "count", "result == n-used",
                                            RULES + ["n <= 100"]), "0 <= result <= 100")
        self.assertIsNone(verified.infer_bound(raw, "python", "count", "result == n-used", []))
