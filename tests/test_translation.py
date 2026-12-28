"""Differential checks only execute the fixed, reviewed expressions in this test."""
import ast
import itertools
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import affine_certificate, composition, contracts, examples, finite_certificate, planner
from ap.core import Project, python_source
from ap.frontends import Python, TranslationError, adapters
from ap.integers import Symbols


class TranslationTests(unittest.TestCase):
    def test_generator_semantics(self):
        # Only execute fixed, reviewed fixtures. A call produces a generator
        # even if every allowed argument skips the yield expression.
        for expr in ("(yield n)", "(yield from ())"):
            code = f"def f(n: int): return n if n >= 0 else {expr}\n".encode()
            namespace = {}
            exec(compile(code, "<generator regression>", "exec"), namespace)
            self.assertEqual(type(namespace["f"](1)).__name__, "generator")
            with self.assertRaises(affine_certificate.Unsupported):
                affine_certificate.source_expression(code, "f")
            with self.assertRaisesRegex(ValueError, "Generator"):
                composition.params(ast.parse(code).body[0])
            helper = f"def f(n: int):\n    if n >= 0: return n\n    return {expr}\n".encode()
            sources = (("f.py", helper), ("g.py", b"from f import f\ndef g(n: int): return f(n)\n"))
            for entry in ("f", "g"):
                for point, claim in ((None, "result == n"), ((1,), "result == 0")):
                    with self.assertRaisesRegex(finite_certificate.Unsupported, "Generator"):
                        finite_certificate.reconstruct(sources[:1] if entry == "f" else sources,
                            entry + ".py", entry, ("0 <= n <= 3",), claim, (("f.py", "f", ()),), point)

    def test_compile_before_verification(self):
        valid = b"def f(n: int): return n\n"
        for suffix in (b"return 42\n", b"def broken(a, a): return a\n",
                       b"from __future__ import annotations\n", b"break\n"):
            code = valid + suffix
            ast.parse(code)
            with self.assertRaises(SyntaxError):
                compile(code, "<invalid regression>", "exec", dont_inherit=True)
            with self.assertRaisesRegex(ValueError, "compilation failed"):
                python_source(code)
            with self.assertRaisesRegex(affine_certificate.Unsupported, "does not compile"):
                affine_certificate.source_form(code, "f")
            with self.assertRaisesRegex(finite_certificate.Unsupported, "does not compile"):
                finite_certificate.reconstruct((("f.py", code),), "f.py", "f",
                                               ("0 <= n <= 3",), "result == n")
            with tempfile.TemporaryDirectory() as temp:
                db = Project(Path(temp), adapters())
                (db.root / "f.py").write_bytes(code)
                with self.assertRaisesRegex(ValueError, "compilation failed"):
                    contracts.refresh(db, "f.py")
                self.assertFalse(contracts.file_for(db, "f.py").exists())

    def test_compilation_does_not_execute_source(self):
        code = b"raise RuntimeError('must never run')\ndef items(): yield 0\ndef f(n: int): return n\n"
        self.assertEqual(python_source(code), code.decode())
        self.assertEqual(affine_certificate.source_expression(code, "f")[0], ["n"])
        finite_certificate.reconstruct((("f.py", code),), "f.py", "f",
                                       ("0 <= n <= 3",), "result == n")

    def test_encoding_disagreement(self):
        source = b"# coding: unicode_escape\ndef f(x):\n    # case \\n    return x + 1\n    return x\n"
        namespace = {}
        exec(compile(source, "<fixed encoding regression>", "exec"), namespace)
        self.assertEqual(namespace["f"](0), 1)
        with tempfile.TemporaryDirectory() as temp:
            db = Project(Path(temp), adapters())
            path = db.root / "f.py"
            path.write_bytes(source)
            result = db.check("f.py")
            self.assertEqual(result["status"], "incomplete")
            self.assertIn("encoding", result["issues"][0])
            self.assertFalse(result["functions"])
            with self.assertRaisesRegex(ValueError, "encoding"):
                contracts.refresh(db, "f.py")
            with self.assertRaisesRegex(ValueError, "encoding"):
                planner.plan(db, "f.py", "f", "result == arg0")
            self.assertIsNone(examples.read_test(db, "f.py"))
            self.assertFalse(db.record("f.py").exists())

    def test_encoding_headers(self):
        code = b"def f(x): return x\n"
        for prefix in [b"", b"\xef\xbb\xbf", b"# coding: utf-8\n", b"# coding=ascii\n",
                       b"#!/usr/bin/python\n# -*- coding: UTF_8 -*-\n"]:
            checks = Python().analyze(prefix + code, {})["f"]["checks"]
            self.assertEqual(checks["identity"]["status"], "proved")
        for prefix in [b"\n# coding: unicode-escape\n", b"# coding=latin-1\n",
                       b"\xef\xbb\xbf# coding: ascii\n", b"# coding: ascii\n# \xc3\xa9\n",
                       b"#!/usr/bin/python\r# coding: utf-7\r"]:
            with self.assertRaises(ValueError):
                python_source(prefix + code)

    def test_certificate_encoding(self):
        code = b"def f(n: int): return n + 1\n"
        for prefix in (b"# coding: utf-8\n# \xc3\xa9\n", b"# coding=ascii\r\n", b"# coding: utf8\n",
                       b"\xef\xbb\xbf# coding: UTF_8\n", b"#!/usr/bin/python\r# coding: utf-8\r"):
            with self.subTest(prefix=prefix):
                raw = prefix + code
                self.assertEqual(affine_certificate.source_form(raw, "f"), (["n"], [1, 1]))
                finite_certificate.reconstruct((("f.py", raw),), "f.py", "f", ("0 <= n <= 3",), "result == n+1")
        for prefix in (b"# coding: unicode_escape\n", b"#!/usr/bin/python\r# coding: utf-7\r",
                       b"\xef\xbb\xbf# coding=ascii\n", b"# coding=ascii\n# \xc3\xa9\n", b"# coding=latin1\n"):
            with self.subTest(prefix=prefix), patch.object(affine_certificate, "compile", create=True) as compiler:
                with self.assertRaisesRegex(affine_certificate.Unsupported, "encoding"):
                    affine_certificate.checked_tree(prefix + code)
                compiler.assert_not_called()

    def test_compilation_binding(self):
        from ap import kernel
        raw = b"def f(n: int): return n + 1\n"
        def changed(source, *args, **kw):
            if isinstance(source, str):
                source = source.replace("n + 1", "n - 1")
            return compile(source, *args, **kw)
        with patch.object(affine_certificate, "compile", changed, create=True):
            with self.assertRaisesRegex(affine_certificate.Unsupported, "Decoded syntax differs"):
                affine_certificate.checked_tree(raw)
            with patch.object(kernel.subprocess, "run") as run:
                with self.assertRaisesRegex(ValueError, "Decoded syntax differs"):
                    kernel.check(raw, "f", "result == n + 1", [], {})
                run.assert_not_called()

    def test_compiled_constants(self):
        # Changing only a nested constant leaves the module and function
        # instruction bytes unchanged. A bytecode-only comparison would pass.
        raw = b"def f(n: int): return n + 1\n"
        def changed(source, *args, **kw):
            code = compile(source, *args, **kw)
            if isinstance(source, ast.Module):
                inner = next(c for c in code.co_consts if getattr(c, "co_name", None) == "f")
                altered = inner.replace(co_consts=tuple(2 if v == 1 else v for v in inner.co_consts))
                self.assertEqual(inner.co_code, altered.co_code)
                return code.replace(co_consts=tuple(altered if c is inner else c for c in code.co_consts))
            return code
        with patch.object(affine_certificate, "compile", changed, create=True):
            with self.assertRaisesRegex(affine_certificate.Unsupported, "Compiled code differs"):
                affine_certificate.checked_tree(raw)
            with self.assertRaisesRegex(finite_certificate.Unsupported, "Compiled code differs"):
                finite_certificate.reconstruct((("f.py", raw),), "f.py", "f", ("0 <= n <= 3",), "result == n+1")

    def test_fault_injection_withholds_proof(self):
        with tempfile.TemporaryDirectory() as temp:
            db = Project(Path(temp), adapters())
            (db.root / "f.py").write_text("def f(x): return x - 1\n")
            # Deliberately mistranslate subtraction as addition.
            with patch.object(Symbols, "combine", lambda self, op, a, b, path: a + b):
                report = db.check("f.py")
                self.assertEqual(report["status"], "incomplete")
                self.assertIn("Translation mismatch", report["issues"][0])
                self.assertFalse(report["functions"])
                with self.assertRaises(ValueError):
                    db.pin("f.py")
            self.assertFalse(db.record("f.py").exists())
            restored = db.check("f.py")["functions"]["f"]
            self.assertIn("equivalent", restored["translation_check"])
            self.assertEqual(restored["checks"]["increment"]["status"], "refuted")

    def test_unknown_translation_is_not_a_proof(self):
        with patch.object(z3.Solver, "check", return_value=z3.unknown):
            with self.assertRaisesRegex(TranslationError, "inconclusive"):
                Python().analyze(b"def f(x): return x", {})

    def test_python_runtime_matches_integer_models(self):
        values = [-2**65, -2**31, -2, -1, 0, 1, 2, 2**31 - 1, 2**65]
        cases = ["x", "-y", "x-y", "y-x", "x+(x-y)", "x if y else -x",
                 "x + 1 if x < 0 else y - 1 if x == 0 else -y"]
        cases += ["x-y if x " + op + " y else y-x" for op in ("<", "<=", ">", ">=", "==", "!=")]
        for text in cases + ["60*x+y", "x if (x > 0 and y <= 0) else y",
                             "x if (x < 0 if y < 0 else x >= 0) else -x"]:
            code = "def f(x: int, y: int): return " + text
            namespace = {}
            exec(compile(code, "<reviewed test corpus>", "exec"), namespace)
            models = []
            if text in cases:
                with patch.object(Symbols, "finish", lambda self, r, _: {"pair": (self.env, r)}):
                    models.append(Python().analyze(code.encode(), {})["f"]["pair"])
            if text != "x if y else -x":
                env = {k: z3.Int(k) for k in ("x", "y")}
                models.append((env, examples.expression(ast.parse(text, mode="eval").body, env)))
            for env, result in models:
                for x, y in itertools.product(values, repeat=2):
                    actual = namespace["f"](x, y)
                    modeled = z3.simplify(z3.substitute(result, (env["x"], z3.IntVal(x)),
                                                        (env["y"], z3.IntVal(y))))
                    self.assertEqual(modeled.as_long(), actual, (text, x, y))
