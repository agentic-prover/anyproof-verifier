import ast
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import contracts, kernel, verified
from ap.core import Project
from ap.frontends import adapters

FILES = {
    "units.py": "def size(n: int) -> int: return n*4+8",
    "units.c": "int size(int n) { return n*4+8; }",
    "units.cpp": "int size(int n) { return n*4+8; }",
    "units.rs": "pub fn size(n: i32) -> i32 { n*4+8 }",
    "Units.java": "public class Units { public static int size(int n) { return n*4+8; } }",
}
LAW = "result == 8 + 4*n"
BOUNDS = ["0 <= n <= 100"]


class VerifiedTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.db = Project(self.root, adapters())
        for name, text in FILES.items():
            (self.root/name).write_text(text)

    def test_all_frontends(self):
        for name, text in FILES.items():
            with self.subTest(name=name):
                lang = verified.LANG[Path(name).suffix]
                self.assertEqual(verified.infer(text.encode(), lang, "size"), "result == n * 4 + 8")
                result = verified.check(self.db, name, "size", "result == n*4+9", BOUNDS)
                self.assertEqual(result["status"], "proof_withheld")
                self.assertIn("model_witness", result)
                self.assertNotIn("proof", result)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_checked_modules(self):
        for name in FILES:
            with self.subTest(name=name):
                r = verified.check(self.db, name, "size", None, BOUNDS)
                self.assertEqual(r["status"], "kernel_checked", r.get("reason"))
                self.assertTrue(r["review_intent"])
                proof = r["proof"]
                self.assertEqual(proof["coefficients"], [4, 0, 0, 8])
                self.assertEqual(hashlib.sha256(proof["theorem"].encode()).hexdigest(), proof["theorem_sha256"])
                self.assertIn("theorem translationCorrect", proof["theorem"])
                self.assertIn("theorem boundContract", proof["theorem"])
                self.assertEqual("bytecode_proof" in r, name.endswith(".py"))
                if name.endswith(".py"):
                    self.assertNotIn("machine_theorem", proof)
                else:
                    self.assertEqual(proof["machine_theorem"], "machineContract")
                    self.assertIn("theorem machineAgreement", proof["theorem"])
                    self.assertEqual(r["inferred_bound"]["proof"]["machine_theorem"], "machineBound")
                self.assertEqual(r["end_to_end"], "not established")

    def test_overflow(self):
        for name, text in FILES.items():
            if name.endswith(".py"):
                continue
            (self.root/name).write_text(text.replace("n*4+8", "(n+1)-1"))
            r = verified.check(self.db, name, "size", "result == n", [])
            self.assertEqual(r["status"], "proof_withheld")
            self.assertEqual(r["model_witness"], {"n": 2147483647})
            self.assertNotIn("proof", r)
        r = verified.check(self.db, "units.c", "size", "result == n", ["n > 1", "n < 0"])
        self.assertIn("inconsistent", r["reason"])

    def test_unsupported(self):
        for name, text in [
            ("units.c", "int size(int n){return n++;}"),
            ("units.cpp", "int size(int n){return n*010;}"),
            ("units.c", "#define n 0\nint size(int n){return n;}"),
            ("units.rs", "fn size(n:u32)->u32 { n }"),
            ("units.rs", "fn size(n:i32)->i32 { n; }"),
            ("Units.java", "class Units {static int size(int n){return (int)Math.sqrt(n);}}"),
            ("units.c", "int size(int n){return n*n;}"),
            ("units.c", "int size(int n){return n;} int size(int m){return m;}")]:
            with self.subTest(text=text):
                (self.root/name).write_text(text)
                report = verified.check(self.db, name, "size", None, [])
                self.assertEqual(report["status"], "proof_withheld")
                self.assertNotIn("proof", report)

    def test_independent_parse(self):
        with patch.object(verified, "native_source", return_value=(["n"], ast.parse("n+8", mode="eval").body)):
            report = verified.check(self.db, "units.c", "size", LAW, BOUNDS)
        self.assertIn("parser disagreement", report["reason"])
        self.assertNotIn("proof", report)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_forged_certificate(self):
        with patch.object(verified, "solve_coefficients", return_value=[4, 0, 0, 7]):
            r = verified.check(self.db, "units.cpp", "size", LAW, BOUNDS)
        self.assertIn("Lean rejected", r["reason"])
        self.assertNotIn("proof", r)
        with patch.dict(kernel.OPS, {ast.Add: "-"}):
            r = verified.check(self.db, "units.rs", "size", LAW, BOUNDS)
        self.assertIn("Lean rejected", r["reason"])
        self.assertNotIn("proof", r)

    def test_missing_checker(self):
        with patch.object(kernel, "LEAN", self.root/"absent"):
            result = verified.check(self.db, "units.c", "size", LAW, BOUNDS)
        self.assertEqual(result["status"], "proof_withheld")
        self.assertIn("unavailable", result["reason"])

    def test_drift(self):
        def change(*_):
            (self.root/"units.c").write_text("int size(int n){return 0;}")
            return []
        with patch.object(kernel, "check_lean_module", change):
            result = verified.check(self.db, "units.c", "size", LAW, BOUNDS)
        self.assertIn("changed", result["reason"])
        self.assertNotIn("proof", result)

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_native_stored(self):
        for name in ["units.rs", "Units.java", "units.c", "units.cpp"]:
            with self.subTest(name=name):
                c, _ = contracts.refresh(self.db, name)
                symbol, = c["units"]
                contracts.specify(self.db, name, symbol, requires=BOUNDS, ensures=[LAW])
                before = contracts.file_for(self.db, name).read_bytes()
                r = contracts.certify_file(self.db, name)
                self.assertEqual(r["status"], "all_claims_checked", str(r)[:500])
                self.assertEqual(r["results"][0]["certificate_format"], verified.FORMAT)
                self.assertEqual(contracts.file_for(self.db, name).read_bytes(), before)

    def test_cli_rejection(self):
        p = subprocess.run([sys.executable, "-I", str(ROOT/"anyproof.py"), "vc", "units.c", "size", LAW],
                           cwd=self.root, text=True, capture_output=True)
        self.assertEqual(p.returncode, 2)
        self.assertIn("32-bit", json.loads(p.stdout)["reason"])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_replay(self):
        args = self.db, "units.c", "size", LAW, BOUNDS
        report = verified.check(*args)
        self.assertEqual(report["status"], "kernel_checked")
        path = self.root/"report.json"
        path.write_text(json.dumps(report))
        with patch.object(verified.z3, "Solver", side_effect=AssertionError("solver called during replay")):
            result = verified.check(*args, replay_path=path.name)
        self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
        self.assertIn("replay", result)
        with patch.object(kernel, "check_lean_module") as check:
            for claim, bounds in [(LAW, []), ("result == 0", BOUNDS), (None, BOUNDS)]:
                r = verified.check(self.db, "units.c", "size", claim, bounds, path.name)
                self.assertEqual(r["status"], "proof_withheld")
            report["proof"]["theorem"] += "\n#eval 1\n"
            path.write_text(json.dumps(report))
            self.assertEqual(verified.check(*args, replay_path=path.name)["status"], "proof_withheld")
            del report["proof"]["theorem"]
            report["proof"]["coefficients"][0] = True
            path.write_text(json.dumps(report))
            self.assertEqual(verified.check(*args, replay_path=path.name)["status"], "proof_withheld")
            check.assert_not_called()
