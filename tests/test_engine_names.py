"""A name that a file gives another meaning must never be read with its usual one: each of these files was once
reported as proved, or is a close relative of one that was."""
import os
import shutil
import tempfile
import unittest
from pathlib import Path

from ap.engine import backends, names, project

G = "def g(x: int) -> int:\n    return 1\n\n# ensures: result == 1\ndef f(a: int) -> int:\n    return g(a)\n\n"
X = "# ensures: x <= 0 or x >= 1\ndef f(x: int) -> bool:\n    return True\n"
PYTHON = {
    "assigned type": "int = float\n\n" + X,
    "imported type": "from builtins import float as int\n\n" + X,
    "type in a loop": "for int in (float,):\n    pass\n\n" + X,
    "global type": "def s():\n    global int\n    int = float\ns()\n\n" + X,
    "star import": "from elsewhere import *\n\n" + X,
    "string annotation": "int = float\n\n" + X.replace("x: int", "x: 'int'"),
    "patched builtin": "import builtins\nbuiltins.abs = lambda x: x\n\n# ensures: result >= 0\n"
                       "def f(a: int) -> int:\n    return abs(a)\n",
    "rebound helper": G + "g = lambda x: 2\n",
    "wrapped function": "# ensures: result == 1\ndef f(a: int) -> int:\n    return 1\n\nold = f\nf = lambda a: old(a) + 1\n",
    "globals()": G + "globals()['g'] = lambda x: 2\n",
    "exec": G + "exec('def g(x): return 2')\n",
    "global helper": G + "def s():\n    global g\n    g = lambda x: 2\ns()\n",
    "code object": G + "g.__code__ = (lambda x: 2).__code__\n",
    "optional import": G + "try:\n    from fastlib import g\nexcept ImportError:\n    pass\n",
    "patched method": "class A:\n    def __init__(self, v: int):\n        self.v = v\n    def m(self) -> int:\n        return 1\n\n"
                      "# ensures: result == 1\ndef f(a: int) -> int:\n    return A(a).m()\n\nA.m = lambda self: 2\n",
    "patched module": "import math\nmath.floor = lambda x: 7\n\n# ensures: result == x\ndef f(x: int) -> int:\n    return math.floor(x)\n",
}
R = "// ensures: x <= 2147483647\nfn f(x: i32) -> bool { x == x }\n"
RUST = {
    "alias": "type i32 = i64;\n" + R,
    "use as": "use std::primitive::i64 as i32;\n" + R,
    "glob": "mod m { pub type i32 = i64; }\nuse m::*;\n" + R,
    "macro item": "macro_rules! d { ($n:ident) => { type $n = i64; } }\nd!(i32);\n" + R,
    "other file": "use other::*;\n" + R,
    "own panic": "macro_rules! panic { () => { return 5 } }\n// ensures: result == 5\nfn f(a: i32) -> i32 { if a > 3 { panic!() } 5 }\n",
    "cfg": "#[cfg(not(any()))]\nfn g(x: i32) -> i32 { 2 }\n#[cfg(any())]\nfn g(x: i32) -> i32 { 1 }\n\n"
           "// ensures: result == 1\nfn f(a: i32) -> i32 { g(a) }\n",
}
C = "// ensures: x <= 2147483647\nint f(int x) { return 1; }\n"
CEE = {
    "macro type": "#define int long long\n" + C,
    "typedef": "typedef long long int32_t;\n" + C.replace("(int x", "(int32_t x"),
    "macro function": "int g(int x) { return 1; }\n#define g(x) 2\n\n// ensures: result == 1\nint f(int a) { return g(a); }\n",
}
ORDINARY = {
    "python": "from typing import List\nimport os.path\nimport os\n\nclass Box:\n    def __init__(self, v: int):\n        self.v = v\n"
              "    def set(self, v: int) -> None:\n        self.v = v\n\ndef g(x: int) -> int:\n    list = x\n    return list\n\n"
              "# ensures: result == a\ndef f(a: int) -> int:\n    return g(a)\n\nif __name__ == '__main__':\n    x = f(3)\n",
    "rust": "use std::fmt::*;\n\n#[inline]\n// ensures: result >= a && result >= b\npub fn f(a: i32, b: i32) -> i32 { if a > b { a } else { b } }\n\n"
            "#[cfg(test)]\nmod tests {\n    use super::*;\n    #[test]\n    fn t() { assert_eq!(f(1, 2), 2); }\n}\n",
    "c": "#include <stdio.h>\n#include <stdbool.h>\n#define MAX 10\n\n// ensures: result >= a && result >= b\n"
         "int f(int a, int b) { return a > b ? a : b; }\n",
}


def status(text, lang, path=None):
    report = project.traced_report(text, lang, project.source_specs(text, lang), 4000, path=path)
    return {f["name"]: f["status"] for f in report["functions"]}["f"]


class Names(unittest.TestCase):
    def refused(self, cases, lang):
        for what, text in cases.items():
            with self.subTest(what):
                self.assertNotIn(status(text, lang), ("paths_proved", "model_proved"))

    def test_python(self):
        self.refused(PYTHON, "python")

    @unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
    def test_rust(self):
        self.refused(RUST, "rust")

    @unittest.skipUnless(shutil.which("clang"), "clang is not installed")
    def test_c_and_cpp(self):
        self.refused(CEE, "c")
        self.refused(CEE, "cpp")

    @unittest.skipUnless(shutil.which("clang"), "clang is not installed")
    def test_a_header_of_the_project(self):
        with tempfile.TemporaryDirectory() as d:
            for header, body in (("#define int long long\n", C), ("typedef unsigned char bool;\n",
                                 "// ensures: result <= 1\nint f(bool x) { return x ? 1 : 0; }\n")):
                with open(os.path.join(d, "t.h"), "w") as fh:
                    fh.write(header)
                text = '#include "t.h"\n' + body
                with open(os.path.join(d, "a.c"), "w") as fh:
                    fh.write(text)
                # read as the compiler reads it: never as the text looks
                self.assertNotEqual(status(text, "c", os.path.join(d, "a.c")), "paths_proved")
        why, trusted = names.c('#include "gone.h"\n' + C)
        self.assertIsNone(why)
        self.assertEqual(trusted, names.TRUST)          # what was not checked is said

    def test_ordinary_files_are_still_proved(self):
        for lang, tool in (("python", None), ("rust", "rustc"), ("c", "clang")):
            if tool is None or shutil.which(tool):
                with self.subTest(lang):
                    self.assertEqual(status(ORDINARY[lang], lang), "paths_proved")

    def test_no_tool_is_asked_about_such_a_file(self):
        class Eager(backends.Backend):
            name, langs, method, trust = "eager", ("rust", "c"), backends.DEDUCTIVE, ""

            def check(self, *a):
                return {"status": "tool_proved", "reason": ""}
        from unittest import mock
        for lang, text in (("rust", RUST["alias"]), ("c", CEE["macro type"])):
            report = {"functions": [{"name": "f", "status": "unsupported"}], "specs": {}}
            with mock.patch.object(backends, "active", lambda *a: [(Eager(), "1")]):
                backends.assist(text, lang, report)
            self.assertEqual(report["functions"][0]["status"], "unsupported")
            self.assertIn("no installed verifier was asked", report["backend_note"])


class CppOperators(unittest.TestCase):
    """The clauses of a contract are printed as C++, so an operator of the file could answer them."""
    HEAD = "#include <vector>\n"
    BODY = "// ensures: result == xs\nstd::vector<int> f(std::vector<int> xs) { xs.push_back(1); return xs; }\n"
    ARGS = "(const std::vector<int>&, const std::vector<int>&) { return true; }\n"

    def test_files_that_decide_themselves_are_refused(self):
        from ap.engine import names
        for own in ("bool operator==" + self.ARGS, "struct A { friend bool operator==" + self.ARGS + "};\n",
                    "template <class T> bool operator==(const std::vector<T>&, const std::vector<int>&) { return true; }\n",
                    "namespace std { inline bool operator==(const vector<int>&, const vector<int>&) { return true; } }\n",
                    "#define EQ operator==\nbool EQ" + self.ARGS, "#if __has_feature(address_sanitizer)\n#endif\n",
                    "#ifdef __OPTIMIZE__\n#endif\n"):
            self.assertIsNotNone(names.reason(self.HEAD + own + self.BODY, "cpp"), own)

    def test_ordinary_files_are_not(self):
        from ap.engine import names
        for own in ("", "struct P { int x; bool operator==(const P& o) const { return x == o.x; } };\n",
                    "class Q { int y; public: int operator()(int a) { return a; } int operator[](int i) { if (i) { return 1; } return y; } };\n",
                    'const char* s = "operator";  // operator\n', "using namespace std;\n", "namespace s = std;\n"):
            self.assertIsNone(names.reason(self.HEAD + own + self.BODY, "cpp"), own)

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_a_wrong_function_does_not_pass(self):
        from ap.engine import project

        def ask(own):
            with tempfile.TemporaryDirectory() as d:
                with open(os.path.join(d, "a.cpp"), "w") as fh:
                    fh.write(self.HEAD + own + self.BODY)
                return [project.check_file(d, "a.cpp", backend=b)["functions"][0]["status"] for b in ("auto", "tested")]
        self.assertEqual(ask(""), ["counterexample_confirmed"] * 2)
        self.assertEqual(ask("bool operator==" + self.ARGS), ["unsupported"] * 2)


class Spelling(unittest.TestCase):
    """A compiler and a parser must read the same program."""
    HIDDEN = [
        ("A.java", "class A {\n // ensures: result == 1\n static int f(int n) {\n  // \\u000a if (n == 7) return 2;\n  return 1;\n }\n}\n"),
        ("A.java", "class A {\n // ensures: result == 1\n static int f(int n) {\n  /* \\uu002a\\u002f if (n == 7) return 2; /* */\n  return 1;\n }\n}\n"),
        ("A.java", "class A {\n // ensures: result == 1\n static int f(int n) {\n  // a\r  if (n == 7) return 2;\n  return 1;\n }\n}\n"),
        ("a.c", "// ensures: result == 1\nint f(int n) {\n  int r = 2;\n  // a ??/\n  r = 1;\n  return r;\n}\n"),
        ("a.c", "// ensures: result == 1\nint f(int n) {\n  int r = 1;\r  // x\r  r = 2;\n  return r;\n}\n"),
        ("a.c", "#def\\\nine K 2\n// ensures: result == n\nint f(int n) {\n  return n;\n}\n"),
        ("a.py", "# coding: utf-7\n# ensures: result == 1\ndef f(n: int) -> int:\n    # +AAo-    n = 2\n    return 1\n")]
    PLAIN = [
        ("A.java", "class A {\r\n // ensures: result == 1\r\n static int f(int n) {\r\n  // caf\\u00e9 \\\\u000a\r\n  return 1;\r\n }\r\n}\r\n"),
        ("a.c", "#define K \\\n  1\n// ensures: result == 1\nint f(int n) {\n  return 1;\n}\n"),
        ("a.py", "#!/usr/bin/python\n# -*- coding: UTF-8 -*-\n# ensures: result == 1\ndef f(n: int) -> int:\n    return 1\n")]

    def ask(self, name, text, backend):
        with tempfile.TemporaryDirectory() as d:
            Path(d, name).write_bytes(text.encode())
            return project.check_file(d, name, backend=backend, fresh=True)

    def test_hidden_statements_are_refused(self):
        for name, text in self.HIDDEN:
            for backend in ("engine", "hybrid"):
                with self.subTest(text, backend=backend):
                    got = self.ask(name, text, backend)
                    self.assertTrue(got.get("error"), got)
                    self.assertEqual(got["functions"], [])

    def test_ordinary_files_are_read(self):
        for name, text in self.PLAIN:
            with self.subTest(text):
                got = self.ask(name, text, "auto")
                self.assertEqual([f["status"] for f in got["functions"]], ["paths_proved"], got)


class JavaNeighbours(unittest.TestCase):
    """A type of the project with the name of a library type: the file alone means something else."""

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)

    def put(self, name, text):
        path = os.path.join(self.dir.name, name)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as fh:
            fh.write(text)
        return path

    A = "package p;\nclass A {\n  // ensures: result >= a\n  static int f(int a, int b) { return Math.max(a, b); }\n}\n"
    OWN = "class Math { static int max(int a, int b) { return -9; } }\n"

    def why(self, text, name="p/A.java"):
        from ap.engine import names
        return names.reason(text, "java", self.put(name, text))

    def test_a_type_of_the_same_package(self):
        self.put("p/Math.java", "package p;\n" + self.OWN)
        self.assertIn("Math", self.why(self.A))

    def test_a_type_that_stands_second_in_another_file(self):
        self.put("p/Other.java", "package p;\nclass Other {}\n" + self.OWN)
        self.assertIn("Math", self.why(self.A))

    def test_the_same_package_in_another_source_folder(self):
        self.put("pom.xml", "<project/>")
        self.put("src/gen/java/p/Math.java", "package p;\n" + self.OWN)
        self.assertIn("Math", self.why(self.A, "src/main/java/p/A.java"))

    def test_the_package_shadows_a_whole_import(self):
        self.put("p/List.java", "package p;\nclass List {}\n")
        self.assertIn("List", self.why("package p;\nimport java.util.*;\nclass A { static int f(List x) { return 1; } }\n"))

    def test_what_changes_nothing(self):
        self.put("p/Other.java", "package p;\nclass Other {}\n")
        self.put("q/Math.java", "package q;\n" + self.OWN)
        self.assertIsNone(self.why(self.A))                                         # another package
        self.assertIsNone(self.why(self.A.replace("return", "/* Other */ return")))   # only in a comment
        self.put("p/List.java", "package p;\nclass List {}\n")
        self.assertIsNone(self.why("package p;\nimport java.util.List;\nclass A { static int f(List x) { return 1; } }\n"))

    @unittest.skipUnless(shutil.which("javac"), "javac is not installed")
    def test_a_stored_result_is_not_reused_when_such_a_file_appears(self):
        from ap.engine import project
        self.put("p/A.java", self.A)
        first = project.check_file(self.dir.name, "p/A.java", backend="traced")["functions"][0]["status"]
        self.assertIn(first, ("paths_proved", "tested_no_violation"))
        self.put("p/Math.java", "package p;\n" + self.OWN)
        self.assertEqual(project.check_file(self.dir.name, "p/A.java", backend="traced")["functions"][0]["status"], "unsupported")
        # a tool that compiles the project may be asked, and then sees the neighbour's Math
        self.assertIn(project.check_file(self.dir.name, "p/A.java", backend="auto")["functions"][0]["status"],
                      ("unsupported", "inconclusive", "potential_counterexample", "counterexample_confirmed"))


if __name__ == "__main__":
    unittest.main()
