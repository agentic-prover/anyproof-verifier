"""Signed machine results require source binding and intermediate safety."""
import hashlib
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import kernel, verified

RAW = b"int f(int x){return x - 1;}"
ARGS = (RAW, "c", "f", "result == x - 1", ["x > -2147483648"])


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class MachineTests(unittest.TestCase):
    def test_machine_semantics(self):
        code = "".join((ROOT / "ap" / f).read_text() for f in ("Affine.lean", "Machine32.lean"))
        code += """
open AffineVC
theorem maxSigned : machineResult 2147483647 0 0 .x = 2147483647 := by decide
theorem minSigned : machineResult (-2147483648) 0 0 .x = -2147483648 := by decide
theorem wraps : machineResult 2147483647 0 0 (.plus .x (.lit 1)) = -2147483648 := by decide
theorem mixedOps : machineResult 10 4 0 (.minus (.left 2 .y) (.neg (.right .x 3))) = 38 := by decide
"""
        names = {"maxSigned", "minSigned", "wraps", "mixedOps", "AffineVC.machineAgreement"}
        code += "".join("#print axioms " + n + "\n" for n in sorted(names))
        kernel.check_lean_module(code, names)
        # Even if the final bit pattern is correct, an overflowing step is forbidden.
        r = verified.prove(b"int f(int x){return (x+1)-1;}", "c", "f", "result == x", [])
        self.assertEqual(r["status"], "proof_withheld")
        self.assertEqual(r["model_witness"], {"x": 2147483647})

    def test_word_drift(self):
        read = Path.read_text
        def drift(path, *args, **kwargs):
            text = read(path, *args, **kwargs)
            if path.name == "Machine32.lean":
                return text.replace("wordEval x y z a - wordEval", "wordEval x y z a + wordEval")
            return text
        with patch.object(Path, "read_text", drift), self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(*ARGS)

    def test_machine_replay(self):
        report = verified.prove(*ARGS)
        proof = report["proof"]
        self.assertEqual(proof["machine_theorem"], "machineContract")
        self.assertEqual(report["end_to_end"], "not established")
        current = verified.prove(*ARGS, replay=report)
        self.assertEqual(current["proof"]["theorem_sha256"], proof["theorem_sha256"])
        with patch.object(kernel, "check_lean_module", side_effect=AssertionError("modified evidence")):
            wrong = dict(report, proof=dict(proof, machine_semantics="16-bit"))
            with self.assertRaisesRegex(ValueError, "Machine model mismatch"):
                verified.prove(*ARGS, replay=wrong)
        suffix = (ROOT / "ap/Machine32.lean").read_text()
        legacy, sep, _ = proof["theorem"].partition(suffix)
        self.assertTrue(sep)
        old = dict(proof, theorem=legacy, theorem_sha256=hashlib.sha256(legacy.encode()).hexdigest())
        del old["machine_theorem"], old["machine_semantics"]
        upgraded = verified.prove(*ARGS, replay=dict(report, proof=old))
        self.assertEqual(upgraded["proof"]["theorem_sha256"], proof["theorem_sha256"])
        self.assertIn("theorem machineContract", upgraded["proof"]["theorem"])

    def test_signed_bound(self):
        r = verified.prove(RAW, "cpp", "f", "-2147483648 <= result < x", ["x > -2147483648"])
        self.assertEqual(r["status"], "kernel_checked", r.get("reason"))
        self.assertEqual(r["proof"]["machine_theorem"], "machineBound")
        self.assertIn("holdsBound x y z (machineResult x y z inputExpr)", r["proof"]["theorem"])
