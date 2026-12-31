"""The list of what a tool's proof may speak about (ap/engine/fence.py), and the gate in project.fenced."""
import os
import shutil
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from ap.engine import backends, fence, project  # noqa: E402


def c(body, before=""):
    return fence.reason("c", "%s\nint f(int c) { %s }\n" % (before, body), "f")


def java(body, before=""):
    return fence.reason("java", "class A {\n %s\n static int f(int c) { %s }\n}\n" % (before, body), "f")


def rust(body, before=""):
    return fence.reason("rust", "%s\npub fn f(c: i32) -> i32 { %s }\n" % (before, body), "f")


@unittest.skipUnless(shutil.which("clang"), "clang is not installed")
class C(unittest.TestCase):
    def test_plain_code_is_allowed(self):
        self.assertIsNone(c("int s = 0; for (int i = 0; i < c; i++) { if (i % 2) s += i; else s--; } return s;"))
        self.assertIsNone(c("struct p x = {1, 2}; struct p *q = &x; q->a += T[c & 3]; return g(x.a);",
                            "struct p { int a; int b; };\nstatic const int T[4] = {1, 2, 3, 4};\nstatic int g(int k) { return k ? 1 : 0; }"))

    def test_what_was_once_misread_is_refused(self):
        for body, before in (("int a[2] = {c, 1}; return _Generic(a, int *: a[0], default: 0);", ""), ("int a[5] = {[1 ... 3] = 7}; return a[c];", ""),
                             ("int *p = &(int){c}; return *p;", ""), ("return sizeof('a') + c;", ""), ("return '\\x80' + c;", ""), ("return \"abc\"[c];", ""),
                             ("return (int)(0.1 + 0.2) + c;", ""), ("struct b x = {3}; return x.k + c;", "struct b { int k : 3; };"),
                             ("struct p x = {.b = 3}; return x.a + c;", "struct p { int a; int b; };"), ("return (int)sizeof(struct p) + c;", "struct p { int a; char b; };"),
                             ("_Bool b = c; b++; return b;", ""), ("_Bool b = c; return b;", ""), ("_Bool b = c > 0; return -b;", ""), ("_Bool b = c > 0; return ~b;", ""),
                             ("_Bool b = 0; b |= c; return b;", ""), ("return g(c);", "static _Bool g(int k) { return k; }"), ("return ({ int k = c; k; });", ""), ("int a[c]; return (int)sizeof a;", ""),
                             ("union u x; x.a = c; return x.b;", "union u { int a; unsigned b; };")):
            self.assertIsNotNone(c(body, before), body)

    def test_a_plain_bool(self):
        self.assertIsNone(c("_Bool b = c > 3 && !c; b = b || c == 1; if (b) return 2; return g(c) == 1;", "static _Bool g(int k) { return k > 0; }"))

    def test_a_reached_function_and_a_macro_count(self):
        self.assertIsNotNone(c("return g(c);", "static int g(int k) { return _Generic(k, int: 1); }"))
        self.assertIsNotNone(c("return KIND(c);", "#define KIND(x) _Generic((x), int: 1)"))
        self.assertIsNone(c("return c;", "static int g(int k) { return _Generic(k, int: 1); }"))
        self.assertIsNotNone(c("return h(c);", "static int g(int k) { return k; }\nstatic int (*h)(int) = g;"))

    def test_attributes_and_types_behind_names(self):
        self.assertIsNotNone(c("w x = 0.5; return x > c;", "typedef double v;\ntypedef v w;"))
        self.assertIsNone(c("w x = 5; return x > c;", "typedef unsigned short v;\ntypedef v w;"))
        self.assertIsNotNone(c("struct p x = {1, 2}; return x.b + c;", "struct __attribute__((packed)) p { char a; int b; };"))


class Java(unittest.TestCase):
    def test_plain_code_is_allowed(self):
        self.assertIsNone(java("int[] a = {1, 2}; long s = 0; for (int x : a) s += x; if (c < 0) throw new IllegalArgumentException(\"no\"); return (int) s + Math.abs(g(c));",
                               "static int g(int k) { return k > 0 ? k : 0; }"))
        self.assertIsNone(fence.reason("java", 'class A { static int f(String s) { return s.length() + 1; } }', "A.f"))

    def test_the_rest_is_not(self):
        for body in ('return ("ab" + c).length();', "Integer a = 127; return a;", "return new StringBuilder(\"ab\").reverse().length();", "try { return 1 / c; } catch (ArithmeticException e) { return 0; }",
                     "java.util.function.IntUnaryOperator g = x -> x; return 1;", "return \"\\u00e9\".length();", "return Integer.parseInt(\"1\");", "var a = 1; return a;"):
            self.assertIsNotNone(java(body), body)
        self.assertIsNotNone(fence.reason("java", 'class A { static boolean f(String s, String t, int n) { t = s + n; return t.isEmpty(); } }', "f"))
        self.assertIsNotNone(fence.reason("java", "class A { int k; int f(int c) { return c; } }", "f"))
        self.assertIsNotNone(fence.reason("java", "class A { static class Math { static int abs(int a) { return 1; } } static int f(int c) { return Math.abs(c); } }", "f"))


class Rust(unittest.TestCase):
    def test_plain_code_is_allowed(self):
        self.assertIsNone(rust("let mut s = 0i64; for i in 0..3 { s = s.wrapping_add(K as i64 + g(c) as i64); } assert!(s != 1); s as i32", "const K: i32 = 3;\nfn g(k: i32) -> i32 { if k > 0 { k } else { 0 } }"))

    def test_the_rest_is_not(self):
        for body in ("3e10 as i32", "vec![c].len() as i32", "debug_assert!(c > 0); c", "assert!(format!(\"a\").len() > 0); c", "unsafe { c }", "let g = |x: i32| x; g(c)", "f64::from(c) as i32"):
            self.assertIsNotNone(rust(body), body)
        self.assertIsNotNone(rust("unsafe_static()", "static mut K: i32 = 0;\nfn unsafe_static() -> i32 { unsafe { K } }"))
        self.assertIsNotNone(fence.reason("rust", "struct S; impl S { fn f(&self, c: i32) -> i32 { c } }", "S::f"))


class Gate(unittest.TestCase):
    def entry(self, tool, status, within=None):
        return {"name": "f", "status": status, "reason": "x", "backend": {"tool": tool, "status": status, "within": within, "reason": "x"}}

    def test_a_proof_outside_the_list_is_none(self):
        text = "// ensures: result == 1\nint f(int c) { return _Generic(c, int: 1); }\n"
        backends._plugins()
        for tool, status, within, then in (("cbmc", "tool_proved", None, "bounded_no_violation"), ("ultimate", "tool_proved", None, "inconclusive"),
                                           ("klee", "bounded_no_violation", "loops up to 5 rounds", "bounded_no_violation")):
            e = self.entry(tool, status, within)
            project.fenced(text, "c", e, None)
            if shutil.which("clang"):
                self.assertEqual(e["status"], then, tool)
            self.assertNotEqual(e["status"], "tool_proved")
            self.assertFalse(e["backend"].get("within"))
            self.assertIn("no proof here", e["reason"])

    def test_the_next_tool_is_still_asked(self):
        asked = []

        class Tool(backends.Backend):
            langs, adapter, trust = ("rust",), True, "t"

            def __init__(self, name, method, answer, own=()):
                self.name, self.method, self.answer, self.own_list = name, method, answer, own

            def check(self, text, lang, func, spec, options):
                asked.append(self.name)
                return dict(self.answer, reason="r")
        text = "// ensures: result == 1\npub fn f(c: i32) -> i32 { vec![c].len() as i32 }\n"
        search = Tool("one", backends.BOUNDED, {"status": "bounded_no_violation", "within": "loops up to 5 rounds"})
        proof = Tool("two", backends.DEDUCTIVE, {"status": "tool_proved"})
        own = Tool("three", backends.DEDUCTIVE, {"status": "tool_proved"}, ("rust",))
        for tools, then, by in (((search, proof, own), "tool_proved", "three"), ((search, proof), "bounded_no_violation", "one"), ((proof,), "unsupported", "two")):
            del asked[:]
            e = {"name": "f", "line": 2, "status": "unsupported", "reason": ""}
            backends._in_turn(text, "rust", {"functions": [e]}, {"f": {"ensures": ["result == 1"]}}, [(t, "1") for t in tools], "x", {})
            self.assertEqual((e["status"], e["backend"]["tool"], asked), (then, by, [t.name for t in tools]))
            self.assertFalse(then != "tool_proved" and e["backend"].get("within"))

    def test_failures_and_other_languages_are_left_alone(self):
        for lang, status in (("c", "potential_counterexample"), ("python", "tool_proved")):
            e = self.entry("cbmc", status)
            project.fenced("x", lang, e, None)
            self.assertEqual(e["status"], status)

    def test_nothing_is_allowed_when_the_list_was_not_gone_through(self):
        self.assertIsNotNone(fence.reason("c", None, "f"))
        self.assertIsNotNone(fence.reason("rust", "fn f( {", "f"))


class Together(unittest.TestCase):
    """Each construct is on the list, but tools misread them together (2026-12-31): Frama-C, Ultimate, JBMC, OpenJML, KeY."""
    C = (("", "int t = 0; switch (c) { case 1: t = 1; while (t < 5) { case 2: t += 3; } } return t;", "a label of a switch inside"),
         ("", "unsigned x = 4294967295u + c; switch (x) { case 4294967295u: return 1; } return 0;", "no int"),
         ("", "switch (c) { case 4294967297L: return 1; } return 0;", "no plain int"),
         ("", "int x = c; return x + (x = 5);", "names twice"),
         ("static int s; static int g(int k) { s += k; return s; }", "return s + g(c);", "a call of g"),
         ("static int g(int *a) { a[0]++; return a[0]; }", "int a[1] = {c}; int r = 10 * g(a); return r;", "a call of g"),
         ("static int s; static int h(int k) { s = k; return k; } static int g(int k) { return h(k); }", "return s + g(c);", "a call of g"),
         ("", "int t = 0; switch (c) { case 1: case 2: t = 1; break; default: t = 2; } return t;", None),
         ("static int g(int k) { return k < 2 ? k : g(k - 1) + g(k - 2); }", "return g(c) + 1;", None),
         ("static int g(int *a) { a[0]++; return a[0]; }", "int a[1] = {c}; int r = g(a); g(a); if (g(a)) return a[0] + r; return g(a);", None),
         ("static int g(int k) { int a[2] = {k, 1}; a[0] += a[1]; k--; return a[0] + k; }", "return g(c) + g(1);", None),
         ("", "int a[3] = {1, 2, 3}, i = 0, n = 3; while (n-- > 0) a[i++] = c; return a[0];", None))
    JAVA = (("static int g(int[] a) { a[0]++; return a[0]; }", "int[] a = {c}; return a[0] + g(a);", "a call of g"),
            ("", "int x = 1; x <<= 35L + c; return x;", "<<="),
            ("", "int x = 1; x <<= 3; x = x << (35 + c); return x;", None),
            ("", "int r = 0; switch (c) { case 1 -> r = 1; default -> r = 2; } return r;", "arrows"),
            ("", "int r = 0; switch (c) { case 1, 5: r = 1; } return r;", "a case"),
            ("", "int x = c; x = x++ + x; return x;", "names twice"),
            ("", "int r = 0; switch (c) { case 1: r = 1; break; default: r = 2; } return r;", None),
            ("static int g(int k) { return k < 2 ? k : g(k - 1) + g(k - 2); }", "return g(c) + 1;", None),
            ("static int g(String c) { return c.length(); }", "return c + 1;", None),
            ("static String s;", "return (s + 1).length();", "a text"))
    RUST = (("fn g(a: &mut i32) -> i32 { *a += 1; *a }", "let mut a = c; a + g(&mut a)", "a call of g"),
            ("", "let mut x = c; x + { x = 7; x }", "a block"),
            ("fn g(a: &mut i32) -> i32 { *a += 1; *a }", "let mut a = c; let r = g(&mut a); g(&mut a); r + a", None))

    def said(self, lang, text, why):
        got = fence.reason(lang, text, "f")
        self.assertTrue(got is None if why is None else got and why in got, (text, got))

    @unittest.skipUnless(shutil.which("clang"), "clang is not installed")
    def test_c(self):
        for before, body, why in self.C:
            self.said("c", "%s\nint f(int c) { %s }\n" % (before, body), why)

    def test_java(self):
        for before, body, why in self.JAVA:
            self.said("java", "class A {\n%s\nstatic int f(int c) { %s }\n}\n" % (before, body), why)

    def test_rust(self):
        for before, body, why in self.RUST:
            self.said("rust", "%s\nfn f(c: i32) -> i32 { %s }\n" % (before, body), why)


if __name__ == "__main__":
    unittest.main()
