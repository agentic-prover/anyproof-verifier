"""VeriFast as a deductive tool for C: annotations printed from the contract, invariants from comments."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ap.engine import backends, project  # noqa: E402
from ap.engine.toolplugins import verifast  # noqa: E402

TOOL = verifast.BACKEND
FOUND = TOOL.detect()

# a loop with written invariants that calls a function with a contract of its own
STEP = """
// ensures: result == x or result == x + 1
// requires: x < 1000000
static int step(int x, int k) { if (k > 7) return x + 1; return x; }

// requires: n >= 0 and n <= 1000
// ensures: result >= 0 and result <= n
int walk(int n, int k) {
    int x = 0;
    int i = 0;
    // invariant: 0 <= i and i <= n
    // invariant: 0 <= x and x <= i
    while (i < n) { x = step(x, k); i++; }
    return x;
}
"""
COUNT = "int f(int n) {\n    int i = 0;\n    // invariant: i <= n\n    while (i < n) i++;\n    return i;\n}"


def ask(text, func="f", **spec):
    return TOOL.check(text + "\n", "c", func, spec, {})


class Measure(unittest.TestCase):
    def test_measures(self):
        self.assertEqual(verifast.measure("i < n"), "(n) - (i)")
        self.assertEqual(verifast.measure(" n >= 0 "), "(n) - (0) + 1")
        self.assertIsNone(verifast.measure("1"))


@unittest.skipUnless(FOUND, "VeriFast is not installed")
class VeriFastTool(unittest.TestCase):
    def status(self, want, text, **spec):
        r = ask(text, **spec)
        self.assertEqual(r["status"], want, r)
        return r

    def test_registered_as_a_deductive_tool(self):
        self.assertIs(next(b for b in backends.REGISTRY if b.name == "verifast"), TOOL)
        self.assertEqual((TOOL.method, TOOL.executes_code), (backends.DEDUCTIVE, False))

    def test_through_the_project(self):
        # goto is not traced, so the function is left open for the tool
        text = ("// ensures: result >= n\nint low(int n) {\n    int r = n;\n    if (n > 7 && n < 100) goto more;\n"
                "    return r;\nmore:\n    return n + 1;\n}\n")
        for source, want in ((text, "tool_proved"), (text.replace("n + 1", "n - 1"), None)):
            with tempfile.TemporaryDirectory() as d:
                Path(d, "unit_vf.c").write_text(source, encoding="utf-8")
                f = project.check_file(d, "unit_vf.c", fresh=True, backend="verifast")["functions"][0]
            if want:
                self.assertEqual((f["status"], f["backend"]["tool"]), (want, "verifast"), f.get("reason"))
            else:
                self.assertNotEqual(f["status"], "tool_proved")
                self.assertIn("not a counterexample", f["backend"]["reason"])

    def test_loop_with_invariant_and_a_callee_with_a_contract(self):
        spec = {"requires": ["n >= 0 and n <= 1000"], "ensures": ["result >= 0 and result <= n"]}
        r = ask(STEP, "walk", **spec)
        self.assertEqual((r["status"], r.get("terminates")), ("tool_proved", True), r)
        self.assertIn("step", r["reason"])
        wrong = ask(STEP.replace("return x + 1", "return x + 2"), "walk", **spec)     # the callee breaks its contract
        self.assertEqual(wrong["status"], "inconclusive")

    def test_termination_is_claimed_only_when_proved(self):
        r = self.status("tool_proved", COUNT, requires=["n >= 0"], ensures=["result == n"])
        self.assertTrue(r["terminates"])
        r = self.status("tool_proved", "int f(int n) { while (n == 77) {} return n; }", ensures=["result == n"])
        self.assertNotIn("terminates", r)
        for text in ("int f(int n) { for (;;) {} return n; }",
                     "// ensures: result == 7\nint g(int n) { for (;;) {} }\nint f(int n) { return g(n); }"):
            r = self.status("inconclusive", text, ensures=["result == 7"])
            self.assertIn("never returns", r["reason"])

    def test_invariants_are_checked(self):
        self.status("inconclusive", COUNT.replace("i <= n", "i == n"), requires=["n >= 0"], ensures=["result == n"])
        self.status("inconclusive", COUNT.replace("i <= n", "n < 0"), requires=["n >= 0"], ensures=["result == 7"])
        self.status("tool_proved", "int f(int n) {\n int s = 0;\n // invariant: n >= 0\n // invariant: s + n == old(n)\n"
                    " while (n > 0) { s++; n--; }\n return s;\n}", requires=["n >= 0"], ensures=["result == n"])

    def test_division_rounds_as_in_c(self):
        half = "int f(int a) { return a / 2; }"
        self.status("tool_proved", half, requires=["a == -7"], ensures=["result == -3"])
        # each of these is accepted when VeriFast is run with its Z3 prover
        self.status("inconclusive", half, requires=["a == -7"], ensures=["result == -4"])
        self.status("inconclusive", half, ensures=["2 * result <= a"])
        self.status("inconclusive", "int f(int a) { return a % 2; }", ensures=["result >= 0"])
        self.status("inconclusive", "#define HALF(x) ((x) / 2)\nint f(int a) { return HALF(a); }", ensures=["2 * result <= a"])
        self.status("inconclusive", "int f(int a) { a /= 2; return a; }", ensures=["2 * result <= old(a)"])

    def test_the_files_own_annotations_are_not_read(self):
        for line in ("//@ assume(false);\n", "/*@ assume(false); @*/", "/*~ assume(false); ~*/"):
            for head in ("", "#include <limits.h>\n"):
                r = self.status("inconclusive", head + "int f(int n) { %s return n; }" % line, ensures=["result == 7"])
                self.assertIn("Cannot prove", r["reason"])
        r = self.status("inconclusive", "//@ requires true;\n//@ ensures result == 7;\nint g(int n);\nint f(int n) { return g(n); }",
                        ensures=["result == 7"])

    def test_machine_integers_and_undefined_behaviour(self):
        for text, spec in (
                ("int f(int x) { return x + 1; }", {}), ("int f(int x) { return -x; }", {}),
                ("int f(int x, int y) { return x / y; }", {"requires": ["y != 0"]}), ("int f(int x, int y) { return x % y; }", {}),
                ("unsigned f(unsigned x, int s) { return x >> s; }", {}), ("int f(int x) { return x << 3; }", {}),
                ("int f(int i) { int v[3] = {1, 2, 3}; return v[i]; }", {}), ("short f(short a) { a += 1; return a; }", {}),
                ("int f(int i) { int v; if (i > 0) v = 1; return v; }", {}), ("int f(int i) { if (i > 0) return 1; }", {}),
                ("int f(int a, unsigned b) { return a < b; }", {}), ("int c = 0;\nint f(int n) { return c; }", {}),
                ("int f(int n) { int i = 0; i = i++ + 1; return i; }", {}), ("int g(int);\nint f(int n) { return g(n); }", {})):
            self.status("inconclusive", text, ensures=["True"], **spec)
        self.status("inconclusive", "unsigned long long f(unsigned long long a) { return a; }",
                    ensures=["result + 1 <= 18446744073709551615"])
        self.status("inconclusive", "int f(int n) { n = 5; return n; }", ensures=["result == n"])

    def test_requires_without_a_solution_and_what_cannot_be_stated(self):
        r = self.status("inconclusive", "int f(int n) { return n; }", requires=["n > 5", "n < 3"], ensures=["result == 7"])
        self.assertIn("no input meets", r["reason"])
        self.status("inconclusive", "unsigned f(unsigned n) { return n; }", requires=["n < 0"], ensures=["result == 7"])
        self.assertIsNone(ask("int f(int *p) { return 0; }", ensures=["result == 0"]))
        self.assertIsNone(ask("int f(int n) { return n; }", ensures=["result // n == 1"]))
        self.assertIsNone(ask("#if 1\nint f(int n) { return n; }\n#endif", ensures=["result == n"]))


if __name__ == "__main__":
    unittest.main()
