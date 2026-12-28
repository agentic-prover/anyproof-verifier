"""Crux as a bounded tool for C: loops and recursion followed for a fixed number of iterations."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ap.engine import backends, project  # noqa: E402
from ap.engine.toolplugins import crux  # noqa: E402

TOOL = crux.BACKEND
FOUND = TOOL.detect()
INT_MAX = 2 ** 31 - 1

BITS = """
// ensures: result >= 0 and result <= %s
int bits(int n, int k) {
    int x = 0;
    while (n > 0) { if (k %% 2 == 1) x++; k = k / 2; n--; }
    return x;
}
"""


def check(source):
    with tempfile.TemporaryDirectory() as d:
        Path(d, "unit_crux.c").write_text(source, encoding="utf-8")
        report = project.check_file(d, "unit_crux.c", fresh=True, backend="crux")
    return {f["name"]: f for f in report["functions"]}


def ask(text, func="f", **spec):
    return TOOL.check(text + "\n", "c", func, spec, {})


@unittest.skipUnless(FOUND, "crux-llvm with a clang it can read and z3 is not installed")
class CruxTool(unittest.TestCase):
    def status(self, want, text, **spec):
        r = ask(text, **spec)
        self.assertEqual(r["status"], want, r)
        return r

    def test_registered_as_a_bounded_tool(self):
        self.assertIs(next(b for b in backends.REGISTRY if b.name == "crux"), TOOL)
        self.assertEqual((TOOL.method, TOOL.executes_code), (backends.BOUNDED, False))

    def test_wrong_function_fails_on_the_real_function(self):
        f = check(BITS % "6")["bits"]
        self.assertEqual(f["status"], "counterexample_confirmed", f.get("reason"))
        i = f["backend"]["failures"][0]["inputs"]
        n, k, x = i["n"], i["k"], 0
        while n > 0:
            x, k, n = x + (k > 0 and k % 2 == 1), int(k / 2), n - 1
        self.assertGreater(x, 6)

    def test_a_loop_cut_at_the_bound_is_bounded(self):
        r = self.status("bounded_no_violation", "int f(int n) { int i = 0; while (i < n) i++; return i; }",
                        requires=["n >= 0"], ensures=["result == n"])
        self.assertEqual((r["bound"], r["complete"]), (crux.BOUNDS[0], False))
        self.assertIn("not a proof", r["reason"])
        # wrong only beyond the bound: still no more than bounded
        r = self.status("bounded_no_violation", "int f(int n) { int i = 0; while (i < n) i++; return i; }",
                        requires=["n >= 0"], ensures=["result < 1000"])
        self.assertFalse(r["complete"])

    def test_complete_exploration_is_still_bounded(self):
        r = self.status("bounded_no_violation", "int f(int x) { return x >= 0 ? x : 0; }", ensures=["result >= x"])
        self.assertTrue(r["complete"])
        self.status("bounded_no_violation", "int f(int x) { return 5; }", ensures=["result == 5"])

    def test_runtime_checks_and_clause_values(self):
        r = self.status("potential_counterexample", "int f(int x) { return x + 1; }", ensures=["True"])
        self.assertEqual((r["failures"][0]["inputs"], r["failures"][0]["line"]), ({"x": INT_MAX}, 1))
        r = self.status("potential_counterexample", "unsigned f(unsigned x, int s) { return x >> s; }", ensures=["True"])
        self.assertFalse(0 <= r["failures"][0]["inputs"]["s"] < 32)
        r = self.status("potential_counterexample", "int f(int x, int y) { return x / y; }", ensures=["True"], requires=["y != 0"])
        self.assertEqual(r["failures"][0]["inputs"], {"x": -2 ** 31, "y": -1})
        r = self.status("potential_counterexample", "unsigned long long f(unsigned long long a) { return a; }",
                        ensures=["result + 1 <= 18446744073709551615"])
        self.assertEqual(r["failures"][0]["inputs"], {"a": 2 ** 64 - 1})
        r = self.status("potential_counterexample", "int f(_Bool a, short b) { return a ? b : 0; }", ensures=["result != -32768"])
        self.assertEqual(r["failures"][0]["inputs"], {"a": True, "b": -32768})

    def test_no_input_reaches_the_end(self):
        for text, req in (("int f(int n) { return n; }", ["n > 5", "n < 3"]),
                          ("int f(int n) { while (n > 5) {} return n; }", ["n > 5"]),
                          ("int f(int n) { int i = 0; while (i < n) i++; return i; }", ["n > 100000"])):
            r = self.status("inconclusive", text, requires=req, ensures=["result == 7"])
            self.assertIn("no input", r["reason"])

    def test_not_checked(self):
        for text in ("int c = 0;\nint f(int n) { return c; }", "int f(int n) { static int c; return c++; }",
                     "int g(int);\nint f(int n) { return g(n) - g(n); }", "int f(int n) { double d = n; return d != n; }",
                     "int f(int n) { int *p; { int x = 0; p = &x; } return *p; }"):
            self.status("inconclusive", text, ensures=["result == 0"])
        self.assertIsNone(ask("int f(int *p) { return 0; }", ensures=["result == 0"]))
        self.assertIsNone(ask("int f(int n) { return n; }", ensures=["result // n == 1"]))


if __name__ == "__main__":
    unittest.main()
