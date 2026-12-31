"""OpenJML as a chosen method for Java: a proof only when OpenJML reports no warning for the method
with Java's wrapping arithmetic in the code and mathematical integers in the clauses; a reported
violation is a proposed input that is run on the real function where AnyProof can run it.

The functions here are ones traced execution leaves open: more than 60 paths (it stops there),
or a private method, a boolean parameter, a shift, Math.abs or an array write (it does not
analyse those), so that OpenJML is the one that is asked."""
import os
import sys
import tempfile
import unittest
from unittest import mock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ap.engine import project, testing, universal  # noqa: E402
from ap.engine.toolplugins import openjml  # noqa: E402

TOOL = openjml.BACKEND
FOUND = TOOL.detect()
POSITIVE = ("tool_proved", "bounded_proof", "bounded_no_violation", "tested_no_violation", "paths_proved", "model_proved")


def many(name, last):
    """Eight independent branches: 256 paths. `last` is what the eighth adds."""
    rows = ["    // ensures: result >= 0 && result <= 8",
            "    public static int %s(%s) {" % (name, ", ".join("int " + c for c in "abcdefgh")), "        int n = 0;"]
    for i, c in enumerate("abcdefgh"):
        rows.append("        if (%s > %d) { n = n + %d; }" % (c, 1000 * (i + 1), last if c == "h" else 1))
    return "\n".join(rows + ["        return n;", "    }"])


PATHS = "public class Paths {\n" + many("count", 1) + "\n\n" + many("countBad", 2) + "\n}\n"

PROBES = """
public class Probes {
    // ensures: result > x
    private static int inc(int x) { return x + 1; }

    // requires: x < 1000
    // ensures: result > x
    private static int incOk(int x) { return x + 1; }

    // ensures: x + 1 > x && 2147483647 + 1 > 0
    private static int ident(int x) { return x; }

    // ensures: result == x + 1 || x == 2147483647
    private static int incWrap(int x) { return x + 1; }

    // requires: n >= 0 && n < 3
    // ensures: result == n
    private static int countTo(int n) {
        int s = 0;
        for (int i = 0; i < n; i++) { s = s + 1; }
        return s;
    }

    // requires: n >= 0 && n < 1000
    // ensures: result == n
    private static int countInv(int n) {
        int s = 0;
        // invariant: 0 <= s && s <= n
        while (s < n) { s = s + 1; }
        return s;
    }

    // requires: n >= 0 && n < 1000
    // ensures: result == n
    private static int countWrongInv(int n) {
        int s = 0;
        // invariant: 0 <= s && s <= n - 1
        while (s < n) { s = s + 1; }
        return s;
    }

    // requires: a.length > 0
    // ensures: forall(k, 0, a.length, result >= a[k])
    // ensures: exists(k, 0, a.length, result == a[k])
    private static int maxOf(int[] a) {
        int m = a[0];
        // invariant: 1 <= i && i <= a.length && forall(k, 0, i, m >= a[k]) && exists(k, 0, i, m == a[k])
        for (int i = 1; i < a.length; i++) { if (a[i] > m) m = a[i]; }
        return m;
    }

    // ensures: result == 1
    private static int thrower(int x) { if (x > 5) throw new IllegalArgumentException("no"); return 1; }

    // ensures: result == 1
    private static int err(int x, boolean b) { if (x > 5) throw new Error("no"); return 1; }

    // ensures: result * b <= a || result * b >= a
    private static int div(int a, int b) { return a / b; }

    // ensures: result == result
    private static int first(int[] a) { return a[0]; }

    // ensures: result == a[0]
    private static int firstUndefined(int[] a) { return a.length > 0 ? a[0] : 0; }

    // ensures: result == x // 2
    static int half(int x) { return x >> 1; }

    // ensures: result == x // 2
    private static int halfBad(int x) { return x / 2; }

    // ensures: result >= 0
    static int absBad(int x) { return Math.abs(x); }

    // requires: x > -2147483648
    // ensures: result == abs(x) && result == max(x, 0 - x)
    static int absOk(int x) { return Math.abs(x); }

    // ensures: a[0] == old(a[0]) + 1
    static void bump(int[] a) { a[0] = a[0] + 1; }

    // requires: a.length > 0 && a[0] < 100
    // ensures: a[0] == old(a[0]) + 1
    static void bumpOk(int[] a) { a[0] = a[0] + 1; }

    // ensures: result == (a == b)
    static boolean same(boolean a, boolean b) { return !(a ^ b); }

    // ensures: result == 2
    private static int calls(int x) { return two(x); }
    private static int two(int x) { return 2; }

    // ensures: result == (x ^ 1)
    private static int unstated(int x) { return x ^ 1; }

    // ensures: result == 0
    private static int text(int x) { String s = "a"; return s.length() - 1; }
}
"""

ASSUME = """
public class Assume {
    // ensures: result == 5
    private static int five(int x) {
        //@ assume false;
        return 0;
    }
}
"""


def run(text, name):
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
            fh.write(text)
        with mock.patch.dict(testing.RUNNERS), mock.patch.object(testing, "confirm", lambda *a: None):
            testing.RUNNERS.pop("java", None)       # what OpenJML answers, without the Java test runner
            return {f["name"]: f for f in project.check_file(d, name, fresh=True, backend="openjml")["functions"]}


def direct(text, func):
    """The adapter alone, with the contract as AnyProof hands it over."""
    spec = project.source_specs(text, "java")[func]
    spec = dict(spec, requires=[universal.c_ops(c) for c in spec.get("requires", [])],
                ensures=[universal.c_ops(c) for c in spec.get("ensures", [])])
    return TOOL.check(text, "java", func, spec, {})


class Translation(unittest.TestCase):
    """No tool needed: what is printed for OpenJML, and what is refused."""

    def setUp(self):
        self.p = openjml.Jml({"x": "int", "b": "bool", "a": ("arr", "int")}, "int")

    def test_clauses(self):
        self.assertEqual(self.p.clause("result > x"), r"((((\bigint)\result) > ((\bigint)x)))")
        self.assertEqual(self.p.clause("forall(k, 0, len(a), a[k] <= result)"),
                         r"(\forall \bigint k; ((\bigint)0L) <= k && k < ((\bigint)a.length); ((((\bigint)a[k]) <= ((\bigint)\result))))")
        self.assertIn(r"((\bigint)\old(a[((\bigint)0L)]))", self.p.clause("a[0] == old(a[0]) + 1"))
        self.assertIn("3000000000L", self.p.clause("x < 3000000000"))
        self.assertIn(r"\exists \bigint ap_i0", self.p.clause("any(v == x for v in a)"))
        self.assertEqual(self.p.clause("b ==> x > 0"), r"(b ==> ((((\bigint)x) > ((\bigint)0L))))")

    @unittest.skipUnless(FOUND, "OpenJML is not installed")
    def test_an_int_that_wraps_before_it_becomes_a_long(self):
        """Until 0.9.15 these were proofs: with a long result OpenJML computed the clause in int as well."""
        for head, body, clause in (("int v", "return -v;", "result == -v"), ("int a, int b", "return a + b;", "result == a + b"),
                                   ("int a, int b", "long r = a * b; return r;", "result == a * b"), ("int v", "long r = v; return -r;", None)):
            text = "class T {\n    // ensures: %s\n    static long f(%s) { %s }\n}\n" % (clause or "result == -v", head, body)
            r = direct(text, "f")
            (self.assertEqual if clause is None else self.assertNotEqual)((r or {}).get("status"), "tool_proved", (text, r))

    def test_refused(self):
        for clause in ("result == x / 2", "result == x // y", "result == x // 0", "x ^ 1 == result", "b < b",
                       "x == b", "a == a", "result == 1.5", "old(result) == 1", "x", "sorted(a) == a",
                       "result == 99999999999999999999", "forall(x, 0, 3, x > 0)", "len(x) == 0"):
            with self.assertRaises(openjml.Refuse, msg=clause):
                self.p.clause(clause)

    def test_counterexample_values(self):
        out = ("x.java:3: verify: ...\n\nCOUNTEREXAMPLE\na_432_432___12 = (- 3)\nb_439_439___13 = 2\n"
               "f_450_450___14 = false\na_0_0___6 = 0\nb_0_0___7 = 0\nf_0_0___8 = true\n")
        self.assertEqual(TOOL.inputs(out, {"a": "int", "b": "int", "f": "bool"}), {"a": -3, "b": 2, "f": False})
        self.assertIsNone(TOOL.inputs(out, {"a": "int", "z": "int"}))
        self.assertIsNone(TOOL.inputs(out, {"a": ("arr", "int")}))

    def test_source_refused(self):
        spec = {"ensures": ["result == 1"]}
        for body in ("return other(x);", "throw new Error();", "throw new MyError();", "Integer i = x; return i;",
                     "return (int) Math.signum(x);", "return x.foo();", "return java.util.List.of(x).size();",
                     "double d = x; return (int) d;", "Runnable r = () -> {}; return 1;", "//@ assume false;\nreturn 1;"):
            text = "class T {\n    static int f(int x) { %s }\n    static int other(int x) { return 1; }\n}\n" % body
            with self.assertRaises(openjml.Refuse, msg=body):
                TOOL.program(text, "f", spec)
        for text in ("class T { int f(int x) { return 1; } }",                       # not static
                     "class T { static int f(String x) { return 1; } }",
                     "class T { static int f(char x) { return 1; } }",
                     "class T { static int f(int x) { return 1; } static int f(long x) { return 1; } }",
                     "class T { /*@ pure */ static int f(int x) { return 1; } }"):
            with self.assertRaises(openjml.Refuse, msg=text):
                TOOL.program(text, "f", spec)
        with self.assertRaises(openjml.Refuse):
            TOOL.program("class T { static int f(int x) { return 1; } }", "f", {"ensures": ["result == 1"], "raises": {}})


@unittest.skipUnless(FOUND, "openjml is not installed")
class ManyPaths(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.f = run(PATHS, "Paths.java")

    def test_proved(self):
        f = self.f["count"]
        self.assertEqual(f["status"], "tool_proved")
        self.assertEqual(f["backend"]["tool"], "openjml")
        self.assertEqual(f["backend"]["method"], "deductive")
        self.assertIn("--code-math=java", TOOL.OPTIONS)
        self.assertIn("--spec-math=bigint", TOOL.OPTIONS)

    def test_failure_is_run_on_the_real_function(self):
        f = self.f["countBad"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        self.assertEqual(f.get("found_by"), "openjml")
        given = f["backend"]["failures"][0]["inputs"]
        total = sum((2 if c == "h" else 1) for i, c in enumerate("abcdefgh") if given[c] > 1000 * (i + 1))
        self.assertGreater(total, 8)                 # the reported input does break `result <= 8`
        self.assertIn("result <= 8", f["backend"]["failures"][0]["what"].replace("  ", " "))


@unittest.skipUnless(FOUND, "openjml is not installed")
class Probes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.f = run(PROBES, "Probes.java")

    def proved(self, name):
        f = self.f[name]
        self.assertEqual(f["status"], "tool_proved", (name, f.get("reason"), f.get("backend")))
        self.assertEqual(f["backend"]["tool"], "openjml")
        return f["backend"]

    def proposed(self, name):
        f = self.f[name]
        self.assertEqual(f["status"], "potential_counterexample", (name, f.get("reason"), f.get("backend")))
        self.assertEqual(f["backend"]["tool"], "openjml")
        return f["backend"]["failures"][0]

    def open(self, name):
        f = self.f[name]
        self.assertNotIn(f["status"], POSITIVE, (name, f.get("backend")))
        self.assertNotIn((f.get("backend") or {}).get("status"), POSITIVE + ("potential_counterexample",))
        return f.get("backend") or {}

    def test_overflow_is_not_proved_away(self):
        self.assertEqual(self.proposed("inc")["inputs"], {"x": 2147483647})
        self.proved("incOk")
        self.proved("incWrap")           # the code wraps as Java does
        self.proved("ident")             # the clauses do not: x + 1 > x holds for every int

    def test_loop_without_invariant_is_neither_proved_nor_bounded(self):
        b = self.open("countTo")         # three iterations at most: unrolling would have "verified" it
        self.assertEqual(b.get("status"), "inconclusive")
        self.assertIn("loop", b["reason"])

    def test_loop_invariants_are_checked_hints(self):
        self.assertEqual(self.proved("countInv")["loop_invariants"], ["0 <= s && s <= n"])
        self.assertEqual(self.open("countWrongInv").get("status"), "inconclusive")
        b = self.proved("maxOf")
        self.assertTrue(any("not null" in n for n in b["notes"]))
        self.assertIn(r"\forall \bigint k", b["translated_contract"]["ensures"][0])

    def test_exceptions_are_failures(self):
        f = self.proposed("thrower")
        self.assertEqual(f["what"], "an exception is thrown")
        self.assertGreater(f["inputs"]["x"], 5)
        f = self.proposed("div")
        self.assertEqual((f["what"], f["inputs"]["b"]), ("division by zero", 0))
        self.assertEqual(self.proposed("first")["what"], "array index beyond the end")
        self.assertIsNone(self.proposed("first")["inputs"])          # array values are not read back
        self.assertNotIn("backend", self.f["err"])                   # OpenJML lets `throw new Error` pass: not asked

    def test_undefined_clause(self):
        self.assertIn("defined", self.open("firstUndefined")["reason"])

    def test_floor_division(self):
        self.proved("half")
        x = self.proposed("halfBad")["inputs"]["x"]
        self.assertNotEqual(int(x / 2), x // 2)      # Java's x / 2 and the clause's x // 2 differ on it

    def test_library_and_arrays(self):
        self.assertEqual(self.proposed("absBad")["inputs"], {"x": -2147483648})
        self.assertTrue(any("Math.abs" in n for n in self.proved("absOk")["notes"]))
        self.assertRegex(self.proposed("bump")["what"], r"old\(a\[0\]\)|array index beyond the end")      # both happen: 2147483647 and an empty array
        self.proved("bumpOk")
        self.proved("same")

    def test_not_applicable(self):
        for name in ("calls", "unstated", "text"):
            self.assertNotIn(self.f[name]["status"], POSITIVE + ("potential_counterexample",), name)
            self.assertNotIn("backend", self.f[name], name)

    def test_time_is_recorded(self):
        self.assertLess(self.f["incOk"]["backend"]["seconds"], 60)


@unittest.skipUnless(FOUND, "openjml is not installed")
class Direct(unittest.TestCase):
    def test_assume_in_the_source_is_refused(self):
        self.assertIsNone(direct(ASSUME, "five"))
        f = run(ASSUME, "Assume.java")["five"]
        self.assertNotIn(f["status"], POSITIVE)
        self.assertNotIn("backend", f)

    def test_contract_nobody_meets(self):
        text = "class V {\n    // requires: x > 5 && x < 3\n    // ensures: result == 7\n    static int v(int x) { return 1; }\n}\n"
        got = direct(text, "v")
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("no input", got["reason"])

    def test_recursion_and_never_returning(self):
        text = ("class R {\n    // requires: n >= 0\n    // ensures: result == n\n"
                "    static int up(int n) { return n == 0 ? 0 : 1 + up(n - 1); }\n\n"
                "    // requires: n >= 0\n    // ensures: result == n + 1\n"
                "    static int upBad(int n) { return n == 0 ? 0 : 1 + upBad(n - 1); }\n\n"
                "    // ensures: result == 1\n    static int spin(int n) { while (true) { } }\n}\n")
        got = direct(text, "up")
        self.assertEqual(got["status"], "tool_proved")
        self.assertTrue(any("calls itself" in n for n in got["notes"]))
        self.assertEqual(direct(text, "upBad")["status"], "inconclusive")
        got = direct(text, "spin")                   # never returns: nothing was proved about a result
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("returns", got["reason"])

    def test_package_and_file_that_does_not_compile(self):
        text = "package a.b;\n\npublic class K {\n    // ensures: result == x\n    private static int k(int x) { return x; }\n}\n"
        self.assertEqual(direct(text, "k")["status"], "tool_proved")
        text = "public class K {\n    // ensures: result == x\n    private static int k(int x) { return x + Missing.Y; }\n}\n"
        got = direct(text, "k")
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("could not analyse", got["reason"])


if __name__ == "__main__":
    unittest.main()
