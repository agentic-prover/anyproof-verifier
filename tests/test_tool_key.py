"""KeY as a proof tool for Java methods that traced execution leaves open.

KeY is deductive and, in batch mode, gives no counterexample: a wrong method is seen here as a
proof that does not close, which is reported as not decided, never as a failure and never as a
pass. The cases that matter most are the ones where KeY's defaults would prove something false
of real Java: unbounded `int`, and references assumed not null."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ap.engine import project  # noqa: E402
from ap.engine.toolplugins import key  # noqa: E402

TOOL = key.BACKEND
FOUND = TOOL.detect()
POSITIVE = {"tool_proved", "paths_proved", "model_proved", "bounded_proof", "bounded_no_violation", "tested_no_violation"}

# Each method is one traced execution does not analyse (a library call, a changed array, a field).
JAVA = """public final class Unit {
    static int[] table;

    // requires: a < 2147483647 && b < 2147483647
    // ensures: result == max(a, b) + 1
    public static int next(int a, int b) { return Math.max(a, b) + 1; }

    // ensures: result == max(a, b) + 1
    public static int nextWraps(int a, int b) { return Math.max(a, b) + 1; }

    // requires: a.length >= 2
    // ensures: a[0] == old(a[1]) && a[1] == old(a[0])
    public static void swap(int[] a) { int t = a[0]; a[0] = a[1]; a[1] = t; }

    // requires: a.length >= 2
    // ensures: a[0] == old(a[1]) && a[1] == old(a[0])
    public static void swapLost(int[] a) { a[0] = a[1]; a[1] = a[0]; }

    // ensures: result >= 0
    public static int tableSize(int x) { return table.length; }

    // ensures: result == max(a, b) % 7
    public static int unstated(int a, int b) { return Math.max(a, b) % 7; }
}
"""


@unittest.skipUnless(FOUND, "KeY (key-*-exe.jar under ~/.anyproof/tools/key) and java are needed")
class KeyOnJava(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "Unit.java").write_text(JAVA)
            cls.fs = {f["name"]: f for f in project.check_file(d, "Unit.java", fresh=True, backend="key")["functions"]}

    def test_a_closed_proof_is_a_proof_by_the_tool(self):
        for name in ("next", "swap"):
            f = self.fs[name]
            self.assertEqual(f["status"], "tool_proved", f)
            self.assertEqual((f["backend"]["tool"], f["backend"]["method"]), ("key", "deductive"))
            self.assertIn("intRules:javaSemantics", f["reason"])
            self.assertIn("\\bigint", f["backend"]["translated_contract"])
        # the assumption that is not in the written contract is said, and only where it is made
        self.assertIn("no array argument is null", self.fs["swap"]["reason"])
        self.assertNotIn("null", self.fs["next"]["reason"])
        self.assertIn("requires a != null;", self.fs["swap"]["backend"]["translated_contract"])

    def test_int_wraps_as_in_java(self):
        # max(a, b) + 1 overflows for a == 2147483647: with KeY's default integers this is "proved"
        f = self.fs["nextWraps"]
        self.assertNotIn(f["status"], POSITIVE, f)
        self.assertEqual(f["backend"]["status"], "inconclusive")
        self.assertIn("goals open", f["backend"]["reason"])

    def test_a_wrong_method_is_not_proved(self):
        f = self.fs["swapLost"]
        self.assertNotIn(f["status"], POSITIVE, f)
        self.assertEqual((f["backend"]["tool"], f["backend"]["status"]), ("key", "inconclusive"))

    def test_a_field_is_not_assumed_to_be_non_null(self):
        # `table` is null until something assigns it: table.length may throw
        self.assertNotIn(self.fs["tableSize"]["status"], POSITIVE, self.fs["tableSize"])
        got = TOOL.check(JAVA, "java", "tableSize",
                         {"requires": [], "ensures": ["result >= 0"]}, {})
        self.assertEqual(got["status"], "inconclusive", got)

    def test_a_contract_that_cannot_be_stated_is_not_sent(self):
        f = self.fs["unstated"]
        self.assertNotIn(f["status"], POSITIVE, f)
        self.assertNotIn("backend", f)


@unittest.skipUnless(FOUND, "KeY and java are needed")
class Vacuous(unittest.TestCase):
    def test_requires_that_no_input_meets_give_no_proof(self):
        text = ("public class V {\n    // requires: n > 5 and n < 3\n    // ensures: result == 99\n"
                "    public static int f(int n) { return Math.max(n, 0); }\n}\n")
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "V.java").write_text(text)
            f = project.check_file(d, "V.java", fresh=True, backend="key")["functions"][0]
        self.assertNotEqual(f["status"], "tool_proved")
        self.assertIn("no input meets them", f["backend"]["reason"])


class Statement(unittest.TestCase):
    """What is sent and what is refused; KeY is not run."""

    def stated(self, source, name, spec):
        try:
            return TOOL.prepare(source, name, spec)
        except key.Unstated:
            return None

    def test_refusals(self):
        ok = "class A { static int f(int x) { return x; } }"
        spec = {"requires": [], "ensures": ["result == x"]}
        self.assertIsNotNone(self.stated(ok, "f", spec))
        self.assertIsNone(self.stated(ok, "f", dict(spec, raises=["ValueError when x < 0"])))
        self.assertIsNone(self.stated(ok, "f", {"ensures": ["result == x // 2"]}))
        self.assertIsNone(self.stated(ok, "f", {"ensures": ["result == y"]}))
        self.assertIsNone(self.stated(ok, "f", {"requires": ["result == x"]}))
        for source in (
                "class A { //@ invariant true;\n static int f(int x) { return x; } }",      # JML would be assumed
                "class A { /*@ pure @*/ static int g() { return 1; } static int f(int x) { return x; } }",
                "class A { int f(int x) { return x; } }",                                   # an instance method
                "class A { static int f(int x) { return x; } static int f(long x) { return 1; } }",
                "class A { static int k; static { k = 1 / 0; } static int f(int x) { return x; } }",
                "class A { static int k = g(); static int g() { return 1; } static int f(int x) { return x; } }",
                "class A { static int f(String x) { return 1; } }",
                "class A { static int f(int[][] x) { return 1; } }",
                "class A { static char f(int x) { return 'a'; } }",
                "class A { static int f(int x) { char h = (char) x; h--; return h; } }",      # KeY 3.0 does not cut h to 16 bits
                "interface A { static int f(int x) { return x; } }"):
            self.assertIsNone(self.stated(source, "f", {"ensures": ["result == 1"]}), source)
        self.assertIsNotNone(self.stated("class A { static int f(int x) { x--; return x; } }", "f", {"ensures": ["result == 1"]}))
        self.assertIsNone(TOOL.check(ok, "java", "f", {"requires": [], "ensures": []}, {}))

    def test_what_is_written_for_key(self):
        source = "package p.q;\npublic class A {\n  static class B { }\n  public static int f(int[] a, long n) { return 0; }\n}\n"
        raw, package, file, name, arrays, jml = TOOL.prepare(
            source, "f", {"requires": ["n >= 1"], "ensures": ["n < a.length ==> result == a[n] + 1"]})
        text = raw.decode()
        self.assertEqual((package, file, arrays), ("p.q", "A.java", ["a"]))
        self.assertEqual(name, "p.q.A[p.q.A::f([I,long)].JML normal_behavior operation contract.0")
        # the marker stands directly before `class`, on every class; before `public` KeY ignores it
        self.assertIn("public /*@ nullable_by_default @*/ class A", text)
        self.assertIn("static /*@ nullable_by_default @*/ class B", text)
        self.assertLess(text.index("normal_behavior"), text.index("public static int f"))
        rows = [r.strip() for r in jml.split("\n")]
        self.assertIn("@ requires a != null;", rows)
        # integer terms are mathematical; the element is read only where the index is in range
        self.assertIn("@ requires ((((\\bigint)n) >= ((\\bigint)1L)));", rows)
        guard = [r for r in rows if r.startswith("@ ensures") and "\\result" not in r]
        self.assertEqual(len(guard), 1)
        self.assertRegex(guard[0], r"==> \(\(\(\\bigint\)0L\) <= \(\(\\bigint\)n\) && \(\(\\bigint\)n\) < "
                                   r"\(\(\\bigint\)a\.length\)\)\);$")
        self.assertIn('"intRules" : "intRules:javaSemantics"', key.SETTINGS)
        self.assertIn('"METHOD_OPTIONS_KEY" : "METHOD_EXPAND"', key.SETTINGS)


if __name__ == "__main__":
    unittest.main()
