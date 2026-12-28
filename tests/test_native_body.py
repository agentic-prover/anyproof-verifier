"""The native theorem must recover its own body from the original file."""
import hashlib
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import kernel, verified


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class NativeBodyTests(unittest.TestCase):
    def test_native_tokens(self):
        code = "".join((ROOT / "ap" / f).read_text() for f in
                       ("Affine.lean", "Syntax.lean", "Bindings.lean", "NativeBody.lean"))
        code += "\nopen AffineVC\n"
        cases = [
            ("c", "int f(int x){return - -x;}", "some ([[120]], .neg (.neg .x))"),
            ("cpp", "int f(int x){return --x;}", "none"),
            ("java", "class F {static int f(int x){return x++;}}", "none"),
            ("java", "class F {static int f(int x){return x;}}", "some ([[120]], .x)"),
            ("rust", "fn f(x:i32)->i32{return x;}", "some ([[120]], .x)"),
            ("rust", "fn f(x:i32)->i32{x}", "some ([[120]], .x)"),
            ("rust", "fn f(x:i32)->i32{x;}", "none"),
            ("rust", "fn f(x:i32)- >i32{x}", "none"),
            ("c", "int f(int x){return x;} int g(int x){return x;}", "none"),
            ("cpp", "int f(int x){return x; x++;}", "none"),
            ("c", "int f(int x){return x; x;}", "none"),
        ]
        names = set()
        for index, (lang, src, expected) in enumerate(cases):
            name = f"nativeToken{index}"
            names.add(name)
            code += (f"theorem {name} : readNative .{lang} [] [102] {list(src.encode())} = "
                     f"{expected} := by rfl\n#print axioms {name}\n")
        kernel.check_lean_module(code, names)

    def test_native_drift(self):
        # Simulate both host parsers mistaking pre-decrement for two negations.
        valid = b"int f(int x){return - -x;}"
        args = ("cpp", "f", "result == x", ["1 <= x <= 10"])
        with patch.object(verified, "obligation", return_value=verified.obligation(valid, *args)), \
                patch.object(verified, "return_bytes", return_value=b"- -x"), \
                self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(valid.replace(b"- -", b"--"), *args)

    def test_native_upgrade(self):
        args = (b"fn f(x:i32)->i32{x}", "rust", "f", "0 <= result", ["x >= 0"])
        report = verified.prove(*args)
        proof = report["proof"]
        self.assertIn("theorem nativeBound", proof["theorem"])
        previous, separator, _ = proof["theorem"].partition((ROOT / "ap/NativeBody.lean").read_text())
        self.assertTrue(separator)
        old = dict(proof, theorem=previous, theorem_sha256=hashlib.sha256(previous.encode()).hexdigest())
        upgraded = verified.prove(*args, replay=dict(report, proof=old))
        self.assertEqual(upgraded["proof"]["theorem_sha256"], proof["theorem_sha256"])
        with self.assertRaisesRegex(ValueError, "differs from reconstruction"):
            verified.prove(*args, replay=dict(report, proof=dict(old, theorem=previous + " ")))
