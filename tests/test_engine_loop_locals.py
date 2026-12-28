"""At a loop head a local is an unknown even when the loop never changes it: its value depends on the path that led there."""
import os
import shutil
import tempfile
import unittest

from ap.engine import project

HEADS = "// ensures: result == 2\n"
RUST = {
    "number": "let y = if c > 0 { 1 } else { 2 }; let mut i = 0;\n// invariant: i >= 0\nwhile i < n { i += 1; }\ny",
    "boolean": "let b = c > 0; let mut i = 0;\n// invariant: i >= 0\nwhile i < n { i += 1; }\nif b { 1 } else { 2 }",
    "range bound": "let m = if c > 0 { 1 } else { 0 }; let mut s = 2;\n// invariant: s >= 1 and s <= 2\nfor _i in 0..m { s = 1; }\ns",
    "shadowed parameter": "let c = if c > 0 { 1 } else { 2 }; let mut i = 0;\n// invariant: i >= 0\nwhile i < n { i += 1; }\nc",
    "calls itself": "if c == 1 { return (if n > 7 { 3 } else { 2 }) + 0 * f(0, n); }\nlet mut i = 0;\n// invariant: i >= 0\nwhile i < n { i += 1; }\n2",
    "half evaluated": "(if c > 0 { 1 } else { 2 }) + { let mut i = 0;\n// invariant: i >= 0\nwhile i < n { i += 1; }\n0 }",
    "argument": "i32::wrapping_add(if c > 0 { 1 } else { 2 }, { let mut i = 0;\n// invariant: i >= 0\nwhile i < n { i += 1; }\n0 })",
    "if let": "if let Some(y) = Some(if c > 0 { 1 } else { 2 }) { let mut i = 0;\n// invariant: i >= 0\nwhile i < n { i += 1; }\nreturn y; }\n2",
    "hidden outer": "let y = if c > 0 { 1 } else { 2 };\n{ let y = 5; let mut i = y - 5;\n// invariant: i >= 0\nwhile i < n { i += 1; }\n}\ny",
    "tuple": "let (y, _z) = if c > 0 { (1, 0) } else { (2, 0) }; let mut i = 0;\n// invariant: i >= 0\nwhile i < n { i += 1; }\ny",
    "nested": "let y = if c > 0 { 1 } else { 2 }; let mut i = 0;\n// invariant: i >= 0\nwhile i < n {\nlet mut j = 0;\n// invariant: j >= 0\nwhile j < 2 { j += 1; }\ni += 1; }\ny",
    "two steps": "let a = if c > 0 { 5 } else { 6 }; let y = a - 4; let mut i = 0;\n// invariant: i >= 0\nwhile i < n { i += 1; }\ny",
}
JAVA = {
    "number": "int y = c > 0 ? 1 : 2; int i = 0;\n// invariant: i >= 0\nwhile (i < n) { i++; }\nreturn y;",
    "final": "final int y = c > 0 ? 1 : 2; int i = 0;\n// invariant: i >= 0\nwhile (i < n) { i++; }\nreturn y;",
    "boolean": "boolean b = c > 0; int i = 0;\n// invariant: i >= 0\nwhile (i < n) { i++; }\nreturn b ? 1 : 2;",
    "counted": "int m = c > 0 ? 1 : 0; int s = 2;\n// invariant: s >= 1 and s <= 2\nfor (int i = 0; i < m; i++) { s = 1; }\nreturn s;",
    "calls itself": "if (c == 1) { return (n > 7 ? 3 : 2) + 0 * f(0, n); }\nint i = 0;\n// invariant: i >= 0\nwhile (i < n) { i++; }\nreturn 2;",
    "one line": "int r = 2; if (c < 0) { return 2; }\n// invariant: r <= 2\nfor (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) for (int k = 0; k < c; k++) r = 2 - i * j;\nreturn r;",
    "nested": "int y = c > 0 ? 1 : 2; int i = 0;\n// invariant: i >= 0\nwhile (i < n) {\nint j = 0;\n// invariant: j >= 0\nwhile (j < 2) { j++; }\ni++; }\nreturn y;",
}
C = {
    "calls itself": "if (c == 1) { return (n > 7 ? 3 : 2) + 0 * f(0, n); }\nint i = 0;\n// invariant: i >= 0\nwhile (i < n) { i++; }\nreturn 2;",
    "statement in an expression": "return (c > 0 ? 1 : 2) + ({ int i = 0;\n// invariant: i >= 0\nwhile (i < n) { i++; }\n0; });",
    "number": "int y = c > 0 ? 1 : 2; int i = 0;\n// invariant: i >= 0\nwhile (i < n) { i++; }\nreturn y;",
    "const": "const int y = c > 0 ? 1 : 2; int i = 0;\n// invariant: i >= 0\nwhile (i < n) { i++; }\nreturn y;",
    "switch": "int y; switch (c) { case 1: y = 1; break; default: y = 2; } int i = 0;\n// invariant: i >= 0\nwhile (i < n) { i++; }\nreturn y;",
    "boolean": "_Bool b = c > 0; int i = 0;\n// invariant: i >= 0\nwhile (i < n) { i++; }\nreturn b ? 1 : 2;",
}
PYTHON = {
    "calls itself": "    if c == 1:\n        return (3 if n > 7 else 2) + 0 * f(0, n)\n    i = 0\n    # invariant: i >= 0\n    while i < n:\n        i += 1\n    return 2\n",
    "enumerate around": "    s = 2\n    for k, x in enumerate([5] * max(0, min(c, 9))):\n        s = 2 - k // 5\n        i = 0\n        # invariant: i >= 0 and s == 2\n        while i < n:\n            i += 1\n    return s\n",
    "finally": "    try:\n        return 1 if c > 0 else 2\n    finally:\n        i = 0\n        # invariant: i >= 0\n        while i < n:\n            i += 1\n",
    "number": "    y = 1 if c > 0 else 2\n    i = 0\n    # invariant: i >= 0\n    while i < n:\n        i += 1\n    return y\n",
    "boolean": "    b = c > 0\n    i = 0\n    # invariant: i >= 0\n    while i < n:\n        i += 1\n    return 1 if b else 2\n",
    "text": "    s = 'a' if c > 0 else 'bb'\n    i = 0\n    # invariant: i >= 0\n    while i < n:\n        i += 1\n    return len(s)\n",
    "list": "    s = [1] if c > 0 else [1, 2]\n    i = 0\n    # invariant: i >= 0\n    while i < n:\n        i += 1\n    return len(s)\n",
    "tuple": "    s = (1, 0) if c > 0 else (2, 0)\n    i = 0\n    # invariant: i >= 0\n    while i < n:\n        i += 1\n    return s[0]\n",
    "none": "    s = None if c > 0 else 2\n    i = 0\n    # invariant: i >= 0\n    while i < n:\n        i += 1\n    return 1 if s is None else 2\n",
}


class LoopLocals(unittest.TestCase):
    def one(self, name, text):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, name), "w") as fh:
                fh.write(text)
            f = project.check_file(d, name, fresh=True)["functions"][0]
        # a counterexample, or an honest refusal; never a proof
        self.assertNotIn(f["status"], ("paths_proved", "partly_proved"), f)
        return f["status"]

    def every(self, bodies, name, frame):
        found = 0
        for what, body in bodies.items():
            with self.subTest(what):
                found += self.one(name, frame % body) == "counterexample_confirmed"
        self.assertGreaterEqual(found, len(bodies) // 2)

    @unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
    def test_rust(self):
        self.every(RUST, "a.rs", HEADS + "fn f(c: i32, n: i32) -> i32 {\n%s\n}\n")

    @unittest.skipUnless(shutil.which("javac"), "a JDK is not installed")
    def test_java(self):
        self.every(JAVA, "A.java", "public class A {\n" + HEADS + "static int f(int c, int n) {\n%s\n}\n}\n")

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_c(self):
        self.every(C, "a.c", HEADS + "int f(int c, int n) {\n%s\n}\n")

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_c_struct_members(self):
        loop = "int i = 0;\n// invariant: i >= 0\nwhile (i < n) { %s i++; }\n"
        for clause, before, inside, value in (
                ("result == old(p->x)", "", "p->x = 7;", "p->x"), ("result == 1", "p->y = n > 5 ? 2 : 1;", "", "p->y"),
                ("result != 7", "", "if (i == 40) p->y = 7;", "p->y == 7 && p->x == 1 ? 7 : 0")):
            with self.subTest(clause):
                self.one("a.c", "struct pt { int x, y; };\n\n// ensures: %s\nint f(struct pt *p, int n) {\n%s %sreturn %s; }\n" % (
                    clause, before, loop % inside, value))

    def test_python(self):
        self.every(PYTHON, "a.py", "# ensures: result == 2\ndef f(c: int, n: int) -> int:\n%s")

    @unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
    def test_what_an_invariant_says_about_the_local_is_kept(self):
        got = []
        for name, text in (("a.rs", "// ensures: result == 1 or result == 2\nfn f(c: i32, n: i32) -> i32 {\nlet y = if c > 0 { 1 } else { 2 }; "
                                    "let mut i = 0;\n// invariant: y == 1 or y == 2\nwhile i < n { i += 1; }\ny\n}\n"),):
            with tempfile.TemporaryDirectory() as d:
                with open(os.path.join(d, name), "w") as fh:
                    fh.write(text)
                got.append(project.check_file(d, name, fresh=True)["functions"][0]["status"])
        self.assertEqual(got, ["paths_proved"])


if __name__ == "__main__":
    unittest.main()
