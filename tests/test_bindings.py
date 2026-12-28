"""Independent byte-level checks on selected declaration shapes."""
from pathlib import Path
import json
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import kernel, verified


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class BindingTests(unittest.TestCase):
    def test_swapped_parameters(self):
        # The claim, host tree and byte expression all agree when names are
        # swapped consistently. Only the original declaration exposes the drift.
        original = verified.obligation

        def swap(data, *args):
            return original(data.replace(b'int a,int b', b'int b,int a'), *args)

        raw = b'int f(int a,int b) { return a-b; }'
        with patch.object(verified, "obligation", swap), self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(raw, "c", "f", "result == a-b", ["0 <= a <= 100", "0 <= b <= 100"])

    def test_wrong_body(self):
        raw = b'int f(int a,int b) { return b-a; }'
        original = verified.obligation

        def drift(data, *args):
            return original(data.replace(b'b-a', b'a-b'), *args)

        with patch.object(verified, "obligation", drift), patch.object(
                verified, "return_bytes", return_value=b'a-b'), self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(raw, "cpp", "f", "result == a-b", ["0 <= a <= 100", "0 <= b <= 100"])

    def test_declaration_drift(self):
        # All three host extractors agree on the wrong program. The certificate
        # must still be rejected against the original bytes, even for bounds.
        original = verified.obligation
        for lang, raw in [
            ("c", b"int f(int a,int b){return b-a;}"),
            ("cpp", b"int f(int a,int b){return b-a;}"),
            ("rust", b"fn f(a:i32,b:i32)->i32{b-a}"),
            ("java", b"class K{static int f(int a,int b){return b-a;}}"),
        ]:
            swapped = raw.replace(b"b-a", b"a-b")
            altered = verified.declaration_bytes(swapped, lang, "f")
            parsed = verified.native_source(swapped, lang, "f")

            def drift(data, *args):
                return original(swapped, *args)
            with self.subTest(lang=lang), patch.object(verified, "obligation", drift), patch.object(
                    verified, "native_source", return_value=parsed), patch.object(
                    verified, "return_bytes", return_value=b"a-b"), patch.object(
                    verified, "declaration_bytes", return_value=altered), patch.object(
                    kernel, "check_lean_module", side_effect=AssertionError("unbound theorem submitted")):
                for claim in ("result == a-b", "0 <= result <= a"):
                    with self.assertRaisesRegex(ValueError, "differs from original source"):
                        verified.prove(raw, lang, "f", claim, ["0 <= b <= a"])
            with self.subTest(lang=lang), patch.object(verified, "return_bytes", return_value=None):
                with self.assertRaisesRegex(ValueError, "source-bound return"):
                    verified.prove(raw, lang, "f", "result == b-a", ["0 <= b <= a"])

        for doc in (b"", b'    """A direct function."""\n'):
            raw = b"def f(a: int, b: int):\n" + doc + b"    return b-a\n"
            with self.subTest(doc=doc), patch.object(verified, "return_bytes", return_value=None):
                with self.assertRaisesRegex(ValueError, "source-bound return"):
                    verified.prove(raw, "python", "f", "result == b-a", [])

    def test_rgb_offset(self):
        raw = (b"public class RgbOffset {\n"
               b"    public static int offset(int rowBase, int x, int band) {\n"
               b"        return rowBase + 3 * x + band;\n    }\n}\n")
        report = verified.prove(raw, "java", "RgbOffset.offset", "result == rowBase + 3*x + band",
                                ["0 <= rowBase <= 1000000", "0 <= x <= 10000", "0 <= band <= 2"])
        self.assertEqual(report["status"], "kernel_checked")
        self.assertEqual(report["proof"]["parameters"], ["rowBase", "x", "band"])
        self.assertIn("theorem parameterAgreement", report["proof"]["theorem"])

    def test_reserved_native_names(self):
        from ap import loop, native_names
        for name in ("true", "return", "None", "Some", "Ok", "Err", "async"):
            with self.assertRaises(ValueError):
                verified.native_source(f"fn f({name}:i32)->i32{{1}}".encode(), "rust", "f")
            with self.assertRaises(ValueError):
                verified.native_source(f"fn f(x:i32)->i32{{let {name}=x; x}}".encode(), "rust", "f")
            with self.assertRaises(ValueError):
                loop.parse(f"fn f(n:i32)->i32{{let mut x=0;for {name} in 0..n{{x+=1;}}x}}".encode(), "rust", "f")
        path = Path(verified.__file__).parent
        code = "".join((path / file).read_text() for file in ("Affine.lean", "Syntax.lean", "Bindings.lean"))
        code += "\nopen AffineVC\n"
        inventory = set()
        for lang, reserved in native_names.RESERVED.items():
            # Check both readers use exactly the same exclusions.
            name = "reserved_" + lang
            inventory.add(name)
            words = json.dumps(sorted(reserved))
            code += (f"theorem {name} : reservedNames .{lang} = {words} := by rfl\n"
                     f"#print axioms {name}\n")
        kernel.check_lean_module(code, inventory)

    def test_declaration_grammar(self):
        path = Path(verified.__file__).parent
        code = "".join((path / file).read_text() for file in ("Affine.lean", "Syntax.lean", "Bindings.lean"))
        code += "\nopen AffineVC\n"
        cases = [
            ("c", b"static int f(int a, int b){return a-b;}", True),
            ("cpp", b"int f(int a, int b){return a-b;}", True),
            ("java", b"public final class J{private static int f(int a,int b){return a-b;}}", True),
            ("rust", b"pub fn f(a:i32,b:i32)->i32{return a-b;}", True),
            ("rust", b"fn f(a:i32,b:i32)->i32{a-b}", True),
            ("python", b"def f(a:int, /, *, b:int=-1,)", True),
            ("python", b"def g(a:int, b:int)", False),
            ("python", b"def f(a:int, b:float)", False),
            ("java", b"class K{static int f(int a,int b){return a-b;}}", False),
            ("rust", b"fn f(None:i32,b:i32)->i32{a-b}", False),
            ("rust", b"fn f(true:i32,b:i32)->i32{a-b}", False),
            ("rust", b"fn f(a:i32,b:u32)->i32{a-b}", False),
            ("cpp", b"int f(int a, int a){return a-b;}", False),
            ("c", b"int f(int a,int b){return a-b;} int other;", False),
        ]
        inventory = set()
        for i, (lang, raw, ok) in enumerate(cases):
            owner = [74] if lang == "java" else []
            expected = "some [[97],[98]]" if ok else "none"
            inventory.add(f"binding{i}")
            code += (f"theorem binding{i} : declarationNames .{lang} {owner} [102] {list(raw)} "
                     f"[97,45,98] = {expected} := by rfl\n#print axioms binding{i}\n")
        kernel.check_lean_module(code, inventory)
