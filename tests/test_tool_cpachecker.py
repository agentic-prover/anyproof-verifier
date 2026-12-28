"""CPAchecker as a deductive tool for C: predicate abstraction run to a fixed point with integers as
bit-vectors. A proof needs the contract run, the signed-overflow run and a non-vacuity run to agree;
a reported violation is an input that AnyProof runs on the real function."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ap.engine import backends, project  # noqa: E402
from ap.engine.toolplugins import cpachecker  # noqa: E402

TOOL = cpachecker.BACKEND
FOUND = TOOL.detect()
INT_MAX = 2 ** 31 - 1

# Traced execution runs first and decides most small loops itself. These two are left open by it
# (no automatic invariant closes the loop) and need no invariant comment for CPAchecker.
PROVED = """
static int step(int x) { return x < 10 ? x + 1 : x; }

// ensures: result <= 10
int walk(int n) {
    int x = 0;
    while (n > 0) { x = step(x); n--; }
    return x;
}

// ensures: result >= 0 and result <= 2
int phase(int n) {
    int s = 0;
    while (n > 0) {
        if (s == 0) s = 1; else if (s == 1) s = 2; else s = 0;
        n--;
    }
    return s;
}
"""

# Wrong only when seven low bits of k are set and n >= 7: more paths than traced execution explores.
WRONG = """
// ensures: result < 7
int bits(int n, int k) {
    int x = 0;
    while (n > 0) { if (k % 2 == 1) x++; k = k / 2; n--; }
    return x;
}
"""

# goto is not traced, so the input CPAchecker reports cannot be run again by AnyProof
GOTO = """
// ensures: result >= n
int low(int n) {
    int r = n;
    if (n > 7000000 && n < 2000000000) goto less;
    return r;
less:
    return n - 1;
}
"""


def check(source):
    with tempfile.TemporaryDirectory() as d:
        Path(d, "unit_cpa.c").write_text(source, encoding="utf-8")
        report = project.check_file(d, "unit_cpa.c", fresh=True, backend="cpachecker")
    return {f["name"]: f for f in report["functions"]}


def ask(text, func, **spec):
    return TOOL.check(text, "c", func, spec, {})


class Scan(unittest.TestCase):
    """What blocks a proof is decided from the text alone: no tool needed."""

    def test_plain_arithmetic_and_loops_block_nothing(self):
        self.assertEqual(cpachecker.blockers(PROVED), [])
        self.assertEqual(cpachecker.blockers(
            "#include <limits.h>\n#define LIM 10\ntypedef int num;\nstruct pair { int a; int b; };\n"
            "const int top = 3;\nint f(int a, int b) { num c = a * b; return (c / 2) % 7 + (a & b) + (a && b); }\n"), [])

    def test_each_unchecked_construct_is_named(self):
        for text, word in (
                ("int f(int a, int b) { return a / b; }", "division"),
                ("int f(int a) { return a / -1; }", "division"),
                ("int f(int a) { return a % 0; }", "division"),
                ("int f(int a) { return a >> 40; }", "shift"),
                ("int f(int a) { int v[4]; v[0] = a; return v[0]; }", "array or a pointer"),
                ("int f(int *p) { return *p; }", "array or a pointer"),
                ("int g(int a) { return a; }\nint f(int a) { int b = a; return g(*&b); }", "array or a pointer"),
                ("int g(int);\nint f(int a) { return g(a); }", "not defined in the file (g)"),
                ("int c = 0;\nint f(int a) { return c; }", "file-scope variable"),
                ("int f(int a) { static int c; return c; }", "static local"),
                ("int f(int a) { double d = a; return (int)d; }", "floating point"),
                ("#define DIV(a, b) ((a) / (b))\nint f(int a) { return a; }", "preprocessor directive"),
                ("#include <stdio.h>\nint f(int a) { return a; }", "preprocessor directive")):
            self.assertTrue(any(word in w for w in cpachecker.blockers(text)), (text, cpachecker.blockers(text)))


@unittest.skipUnless(FOUND, "CPAchecker with a bit-precise solver is not installed")
class CpaCheckerTool(unittest.TestCase):
    def test_registered_as_a_deductive_tool_that_does_not_run_code(self):
        b = next(b for b in backends.REGISTRY if b.name == "cpachecker")
        self.assertIs(b, TOOL)
        self.assertTrue(b.adapter and not b.executes_code)
        self.assertEqual(b.method, backends.DEDUCTIVE)
        self.assertIn("MathSAT5", FOUND)
        self.assertIn("cpachecker", [x.name for x, _ in backends.active("c", "cpachecker")])

    def test_loops_without_invariants_are_proved(self):
        fs = check(PROVED)
        for name in ("walk", "phase"):
            f = fs[name]
            self.assertEqual(f["status"], "tool_proved", f.get("reason"))
            b = f["backend"]
            self.assertEqual((b["tool"], b["method"], b["status"]), ("cpachecker", "deductive", "tool_proved"))
            self.assertIn("fixed point", b["reason"])
            self.assertIn("Termination is not part of the proof", b["reason"])
            self.assertIn("bit-vectors", b["trust"])

    def test_counting_loop_is_proved_with_its_result(self):
        r = ask("int count_up(int n) {\n    int i = 0;\n    while (i < n) i++;\n    return i;\n}\n", "count_up",
                requires=["n >= 0"], ensures=["result == n"])
        self.assertEqual(r["status"], "tool_proved", r)
        self.assertEqual(len(r["translated_contract"]["ensures"]), 1)

    def test_wrong_function_gives_an_input_that_fails_on_the_real_function(self):
        f = check(WRONG)["bits"]
        self.assertEqual(f["status"], "counterexample_confirmed", f.get("reason"))
        self.assertEqual(f["found_by"], "cpachecker")
        item = f["backend"]["failures"][0]
        self.assertEqual(item["what"], "ensures clause violated: result < 7")
        n, k = item["inputs"]["n"], item["inputs"]["k"]
        x = 0
        while n > 0:                      # the function itself, on the reported input
            x, k, n = x + (1 if k % 2 == 1 and k > 0 else 0), int(k / 2), n - 1
        self.assertGreaterEqual(x, 7)

    def test_input_that_cannot_be_run_again_stays_a_possible_failure(self):
        f = check(GOTO)["low"]
        self.assertEqual(f["status"], "potential_counterexample")
        n = f["backend"]["failures"][0]["inputs"]["n"]
        self.assertTrue(7000000 < n < 2000000000)      # there the function returns n - 1 < n

    def test_overflow_dependent_claim_is_not_proved(self):
        text = "int bump(int x) { return x + 1; }\n"
        r = ask(text, "bump", ensures=["result > x"])
        self.assertEqual(r["status"], "potential_counterexample")
        self.assertEqual([i["inputs"] for i in r["failures"]], [{"x": INT_MAX}, {"x": INT_MAX}])
        self.assertEqual(r["failures"][0]["what"], "ensures clause violated: result > x")
        self.assertEqual((r["failures"][1]["what"], r["failures"][1]["line"]), ("signed integer overflow", 1))
        # with the overflow excluded by a requires clause the same claim is proved
        self.assertEqual(ask(text, "bump", requires=["x < 100"], ensures=["result > x"])["status"], "tool_proved")
        # unsigned arithmetic wraps: no overflow to report, and the claim is still refuted
        r = ask("unsigned int wrap(unsigned int a) { return a + 1u; }\n", "wrap", ensures=["result > a"])
        self.assertEqual((r["status"], r["failures"][0]["inputs"]), ("potential_counterexample", {"a": 2 ** 32 - 1}))

    def test_second_clause_and_wide_and_bool_inputs(self):
        r = ask("int mx(int a, int b) { if (a > b) return a; return a; }\n", "mx",
                ensures=["result >= a", "result >= b"])
        self.assertEqual(r["failures"][0]["what"], "ensures clause violated: result >= b")
        self.assertLess(r["failures"][0]["inputs"]["a"], r["failures"][0]["inputs"]["b"])
        r = ask("long long wide(long long a, _Bool up) { if (up) return a + 1; return a; }\n", "wide",
                ensures=["result >= a"])
        self.assertEqual(r["failures"][0]["inputs"], {"a": 2 ** 63 - 1, "up": True})

    def test_unsatisfiable_requires_is_not_a_proof(self):
        r = ask("int idn(int n) { return n; }\n", "idn", requires=["n > 5", "n < 3"], ensures=["result == n"])
        self.assertEqual(r["status"], "inconclusive")
        self.assertIn("no input that meets the requires clauses", r["reason"])

    def test_an_impossible_result_is_never_proved(self):
        # backends.assist asks again with ensures ["1 == 0"] after a proof under requires clauses
        text = "int idn(int n) { return n; }\n"
        r = ask(text, "idn", requires=["n > 5"], ensures=["1 == 0"])
        self.assertEqual(r["status"], "potential_counterexample")
        self.assertGreater(r["failures"][0]["inputs"]["n"], 5)
        self.assertEqual(ask(text, "idn", requires=["n > 5", "n < 3"], ensures=["1 == 0"])["status"], "inconclusive")
        # a function that never returns under its requires clauses
        r = ask("int spin(int n) { while (n > 5) { } return n; }\n", "spin", requires=["n > 5"], ensures=["1 == 0"])
        self.assertEqual(r["status"], "inconclusive")

    def test_what_cpachecker_does_not_check_is_not_proved(self):
        # CPAchecker itself says TRUE for each of these; the first divides by zero for n == 0
        for text, func, spec, word in (
                ("int dv(int n) { return 100 / n; }\n", "dv", {"ensures": ["result <= 100"]}, "division"),
                ("int g(int);\nint ext(int n) { return g(n) - g(n); }\n", "ext", {"ensures": ["result == 0"]}, "pure"),
                ("int c = 0;\nint glob(int n) { return c; }\n", "glob", {"ensures": ["result == 0"]}, "file-scope")):
            r = ask(text, func, **spec)
            self.assertEqual(r["status"], "inconclusive", r)
            self.assertIn(word, r["reason"])
            self.assertIn("not a proof", r["reason"])

    def test_contract_that_cannot_be_stated_is_not_checked(self):
        text = "int first(int *p, int n) { return n; }\nint f(int n) { return n; }\n"
        self.assertIsNone(ask(text, "first", ensures=["result == n"]))            # a pointer parameter
        self.assertIsNone(ask(text, "f", ensures=["result == sorted(n)"]))        # a clause C cannot state
        self.assertIsNone(ask(text, "f", raises=["ValueError"], ensures=["result == n"]))
        self.assertIsNone(ask("int reach_error(int n) { return n; }\n", "reach_error", ensures=["result == n"]))

    def test_recursion_is_inconclusive(self):
        r = ask("int rec(int n) { if (n <= 0) return 0; return rec(n - 1); }\n", "rec", ensures=["result == 0"])
        self.assertEqual(r["status"], "inconclusive")


if __name__ == "__main__":
    unittest.main()
