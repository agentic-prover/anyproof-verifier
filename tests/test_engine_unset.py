"""A C variable that may be read before it has a value: most provers pick some value and prove `x - x` to be 0."""
import os
import tempfile
import shutil
import unittest
from unittest import mock

from ap.engine import backends, project, state

MAY = ["int f(int n){ int x; return x - x; }", "int f(int n){ int x; if (n > 0) x = 0; return x & 0; }",
       "int f(int n){ int x[2]; x[0] = n; return x[1] - x[1]; }", "struct S { int a; }; int f(int n){ struct S s; return s.a * 0; }",
       "int f(int n){ int i; while (n > 0) { i = 1; n = 0; } return i * 0; }", "int f(int n){ int x; for (; n > 0; n--) x = 1; return x * 0; }",
       "int f(int n){ int x; switch (n) { case 1: x = 1; break; } return x * 0; }", "int f(int n){ int x; int *p = &x; return *p * 0; }",
       "int f(int n){ int x; n > 0 && (x = 1); return x * 0; }", "int f(int n){ int x; do { if (n) break; x = 1; } while (0); return x * 0; }",
       "#define V int x\nint f(int n){ V; return x - x; }", "int f(int n){ int x; goto l; x = 1; l: return x * 0; }",
       "int g(int n){ int x; return x - x; }\nint f(int n){ return g(n); }", "int f(int n){ int x = 1; { int x; n = x * 0; } return n; }",
       "int f(int n){ int x; x += 1; return x * 0; }", "int f(int n){ int x = x * 0; return x; }",
       "int f(int n){ goto l; int x = 1; l: return x * 0; }", "int f(int n){ int y = 1; goto l; { int x = 1; l: return x * y * 0; } }"]
NOT = ["int f(int n){ int x; x = n; return x; }", "int f(int n){ int x; if (n > 0) x = 1; else x = 2; return x; }",
       "int f(int n){ int i, s = 0; for (i = 0; i < n; i++) s++; return s; }", "int f(int n){ int x; if (n > 0) return 1; x = 2; return x; }",
       "int f(int n){ int x[2] = {0}; return x[n & 1]; }", "int f(int n){ int x; do { x = n; } while (0); return x; }",
       "int f(int n){ int x; if (n > 0) x = 1; else return 0; return x; }", "int f(int *xs, int n){ return xs[0]; }",
       "#define N 3\nint f(int n){ int x; x = N; return x; }", "int f(int n){ int x = 1; { int y; y = x; n = y; } return n; }",
       "int f(int n){ int x; switch (n) { case 1: x = 1; return x; default: return 0; } }",
       "int f(int n){ int i = 0; again: if (i < n) { i = i + 1; goto again; } return i; }", "int f(int n){ if (n) goto l; return 1; l: return 0; }"]


class Unset(unittest.TestCase):
    def test_may(self):
        for text in MAY:
            with self.subTest(text):
                self.assertIsNotNone(state.unset(text, "c", "f"))

    def test_not(self):
        for text in NOT:
            with self.subTest(text):
                self.assertIsNone(state.unset(text, "c", "f"))

    def test_a_tool_that_does_not_see_it(self):
        class Tool(backends.Backend):
            name, langs, method, adapter, trust = "blind", ("c",), backends.BOUNDED, True, ""

            def detect(self): return "1"

            def check(self, text, lang, func, spec, options): return {"status": "bounded_no_violation", "reason": "nothing"}
        for text, status in ((MAY[2], "inconclusive"), (NOT[0], "bounded_no_violation")):
            report = {"functions": [{"name": "f", "status": "inconclusive", "reason": ""}], "specs": {"f": {"ensures": ["result == 0"]}}}
            with mock.patch.object(backends, "active", lambda *a: [(Tool(), "1")]):
                f = backends.assist(text, "c", report)["functions"][0]
            self.assertEqual(f["status"], status, f)

    def test_own_method(self):
        with tempfile.TemporaryDirectory() as d:
            for k in (0, 1, 2, 4, 5):
                with open(os.path.join(d, "a.c"), "w") as fh:
                    fh.write("// ensures: result == 0\n" + MAY[k] + "\n")
                self.assertNotEqual(project.check_file(d, "a.c", backend="traced", fresh=True)["functions"][0]["status"], "paths_proved")



@unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
class OwnMethod(unittest.TestCase):
    def test_a_copy_of_a_variable_without_a_value(self):
        from ap.engine import universal
        for body in ("int x; int y = x; return n;", "int x; int y; y = x; return n;", "int x; long y = x; return n;",
                     "int x; if (n > 0) x = 1; int y = x; return n;", "int x[2]; int y = x[1]; return n;",
                     "double x; double y = x; return n;", "short x; return x - x;", "int x; x; return n;", "int x; (void)x; return n;",
                     "int x; return (x, n);", "int x; int *p; int *q = p; return n;"):
            got = universal.check("int f(int n) { %s }" % body, "c", "f")
            self.assertNotIn(got["status"], ("paths_proved", "bounded_proof", "bounded_no_violation"), (body, got))
        got = universal.check("int g(void) { int x; return x; }\nint f(int n) { g(); return n; }", "c", "f")
        self.assertNotIn(got["status"], ("paths_proved", "bounded_proof", "bounded_no_violation"), got)
        for head, body, good in (("struct S { int a; int b; };", "struct S s; s.a = n; s.b = 1; struct S t = s; return t.a;", True),
                                 ("typedef struct { int a, b[2]; } S;", "S s; s.a = n; return s.a;", True),
                                 ("struct S { int a; int b; };", "struct S s; s.a = n; int y = s.b; return n;", False),
                                 ("struct S { int a; double b; };", "struct S s; s.a = n; double y = s.b; return n;", False)):
            got = universal.check("%s\nint f(int n) { %s }" % (head, body), "c", "f")
            self.assertEqual(got["status"] == "paths_proved", good, (head, body, got))
        for body in ("int x; x = n; int y = x; return y;", "int x; if (n > 0) x = 1; else x = 2; int y = x; return y;",
                     "int x; int y = 0; return n + y;", "int x[2]; x[0] = n; x[1] = 1; int y = x[1]; return y;"):
            got = universal.check("int f(int n) { %s }" % body, "c", "f")
            self.assertEqual(got["status"], "paths_proved", (body, got))


if __name__ == "__main__":
    unittest.main()
