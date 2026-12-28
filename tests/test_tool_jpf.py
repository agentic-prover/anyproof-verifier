"""Java PathFinder as a chosen method for Java: a bounded result about the inputs it was given, and never more."""
import os
import tempfile
import unittest

from ap.engine import project
from ap.engine.langplugins import java as plug
from ap.engine.toolplugins import jpf

FILE = r'''package demo.words;

import java.util.Arrays;
import java.util.List;

public class Unit {
    // ensures: len(result) == len(s) + len(t)
    // ensures: forall(k, 0, len(s), result[k] == s[k])
    public static String join(String s, String t) { return new StringBuilder(s).append(t).toString(); }

    // requires: len(xs) > 0
    // ensures: exists(k, 0, len(xs), xs[k] == result)
    public static int maxWrong(List<Integer> xs) {
        int m = 0;
        for (int x : xs) if (x > m) m = x;
        return m;
    }

    static boolean differ(boolean a, boolean b) { return a ? !b : b; }
    static int absolute(int x) { return x < 0 ? -x : x; }
    static long middle(long a, long b) { return (a + b) / 2; }
    static void sortIt(int[] xs) { Arrays.sort(xs); }
    static int root(int n) { if (n < 0) throw new IllegalArgumentException("negative"); return (int) Math.sqrt(n); }
    static int parse(String s) { return Integer.parseInt(s); }
    static int never(String s) { throw new IllegalStateException("always"); }
    static int first(int[] xs) { return xs.length; }
    static int sum(int n) { int s = 0; for (int i = 1; i <= n; i++) s += i; return s; }
    static int endless(int n) { while (n > 5) { if (n < 0) n--; } return n; }
    static int hidden(int n) { return n == 1234567 * 3 ? 1 : 0; }
    static int constant(int n) { return n == 987654 ? 1 : 0; }
    static int asserted(int n) { assert n != 7; return n; }
    static boolean same(Integer a, Integer b) { return a == b; }
    static boolean sameText(String a, String b) { return a == b; }
    static int most(List<Integer> xs) { return xs.stream().map(x -> x + 1).reduce(0, (x, y) -> Math.max(x, y)); }
    int member(int n) { return 1; }
}
'''


def report(source):
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "Unit.java"), "w", encoding="utf-8") as fh:
            fh.write(source)
        r = project.check_file(d, "Unit.java", fresh=True, backend="jpf")
    assert not r.get("error"), r.get("error")
    return {f["name"]: f for f in r["functions"]}


def ask(name, requires=(), ensures=(), source=FILE, **options):
    return jpf.BACKEND.check(source, "java", name, {"requires": list(requires), "ensures": list(ensures)}, options)


@unittest.skipUnless(jpf.BACKEND.detect(), "Java PathFinder is not installed")
class JpfTool(unittest.TestCase):
    def test_through_the_project(self):
        source = FILE[:FILE.index("    static boolean differ")] + "}\n"
        got = report(source)
        f = got["join"]
        self.assertEqual((f["status"], f["backend"]["tool"]), ("bounded_no_violation", "jpf"), f.get("reason"))
        self.assertIn("not a proof", f["reason"])
        self.assertIn("Nothing is said about any other input", f["reason"])
        f = got["maxWrong"]
        self.assertEqual(f["status"], "counterexample_confirmed", f.get("reason"))
        xs = f["universal"]["failures"][0]["inputs"]["xs"]
        self.assertTrue(xs and max(xs) < 0)

    def failure(self, *args, **more):
        got = ask(*args, **more)
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertIn("alone in a new process", got["failures"][0]["reason"])
        return got["failures"][0]

    def test_every_input_is_said_only_when_every_input_was_run(self):
        got = ask("differ", [], ["result == (a != b)"])
        self.assertEqual((got["status"], got["generated"], got["every_input"]), ("bounded_no_violation", 4, True), got["reason"])
        got = ask("hidden", [], ["result == 0"])            # wrong on an input that JPF is not given
        self.assertEqual((got["status"], got["every_input"]), ("bounded_no_violation", False), got["reason"])
        self.assertNotIn(1234567 * 3, got["values"]["n"])
        self.assertIn("Nothing is said about any other input", got["reason"])

    def test_limits_of_the_integer_types(self):
        self.assertEqual(self.failure("absolute", [], ["result >= 0"])["inputs"], {"x": -2 ** 31})
        f = self.failure("middle", ["0 <= a && a <= b"], ["a <= result && result <= b"])
        self.assertGreater(f["inputs"]["a"] + f["inputs"]["b"], 2 ** 63 - 1)
        for tree, size in (("int", 31), ("long", 63), ("Integer", 31), ("Long", 63)):
            for level in range(5):
                self.assertTrue({-2 ** size, 2 ** size - 1} <= set(jpf.column(tree, level, FILE, None)))
        self.assertEqual(self.failure("constant", [], ["result == 0"])["inputs"], {"n": 987654})

    def test_what_is_counted(self):
        got = ask("sortIt", ["len(xs) > 0"], ["len(xs) == len(old(xs))", "forall(k, 0, len(xs) - 1, xs[k] <= xs[k + 1])"])
        self.assertEqual((got["status"], got["unmet"]), ("bounded_no_violation", 1), got["reason"])
        self.assertEqual(got["examples"] + got["unmet"], got["generated"])
        got = ask("root", [], ["result >= 0"])
        self.assertEqual(got["status"], "bounded_no_violation", got["reason"])
        self.assertGreater(got["declined"], 0)
        got = ask("first", [], ["result == len(xs)", "xs[0] == xs[0]"])
        self.assertEqual((got["status"], got["not_evaluated"]), ("bounded_no_violation", 1), got["reason"])
        for args, words in ((("first", [], ["result == len(xs)", "xs[len(xs)] == 0"]), "had no value"),
                            (("first", ["len(xs) < 0"], ["1 == 2"]), "none was both accepted"),
                            (("never", [], ["result >= 0"]), "declined")):
            got = ask(*args)
            self.assertEqual(got["status"], "inconclusive", args)
            self.assertIn(words, got["reason"])

    def test_exceptions_assertions_and_new_objects(self):
        self.assertIn("NumberFormatException", self.failure("parse", [], ["result >= 0 || result < 0"])["outcome"])
        self.assertEqual(self.failure("asserted", [], ["result == n"])["inputs"], {"n": 7})
        f = self.failure("same", ["a == b"], ["result == true"])
        self.assertFalse(-129 < f["inputs"]["a"] < 128)
        for tree in ("String", ("arr", "String")):
            self.assertIn("new String(", jpf.fresh("a" if tree == "String" else ["a"], tree))

    def test_where_jpf_is_not_java_nothing_is_concluded(self):
        got = ask("most", [], ["result >= 0"])
        self.assertEqual(got["status"], "inconclusive", got["reason"])
        self.assertIn("do not agree", got["reason"])
        newer = "public class Unit {\n    static int f(int n) { var x = n; return x; }\n}\n"
        got = ask("f", [], ["result == n"], source=newer)
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("Java 8", got["reason"])

    def test_a_call_that_does_not_return(self):
        got = ask("endless", [], ["result == n"], real_seconds=3)
        self.assertEqual(got["status"], "inconclusive", got["reason"])
        self.assertIn("did not return", got["reason"])
        # an int counter never passes the largest int: smaller integers are run, and the answer says so
        got = ask("sum", ["n >= 0 && n < 100 || n == 2147483647"], ["2 * result == n * (n + 1)"], real_seconds=3)
        self.assertEqual(got["status"], "bounded_no_violation", got["reason"])
        self.assertIn("did not end in time", got["reason"])
        self.assertNotIn(2 ** 31 - 1, got["values"]["n"])

    def test_a_tool_that_breaks_is_not_a_pass(self):
        old = jpf.JPF_MAIN
        line = "        System.out.println(ApPick.row());\n"
        try:
            for change in ("        throw new RuntimeException();\n", "        if (now[0] == 0) return;\n" + line, line + line):
                self.assertEqual(old.count(line), 1)
                jpf.JPF_MAIN = old.replace(line, change)
                got = ask("differ", [], ["result == (a != b)"])
                self.assertEqual(got["status"], "inconclusive", (change, got["reason"]))
        finally:
            jpf.JPF_MAIN = old
        got = ask("join", [], ["len(result) == len(s) + len(t)"], seconds=0)
        self.assertEqual(got["status"], "inconclusive", got["reason"])

    def test_what_is_not_stated_or_could_tell_is_not_run(self):
        self.assertIsNone(ask("join", [], ["len(result) >= 0", "result == approximately(s)"]))
        self.assertIsNone(ask("join"))
        self.assertIsNone(ask("member", [], ["result == 1"]))
        self.assertIsNone(jpf.BACKEND.check(FILE, "java", "join", {"ensures": ["len(result) >= 0"], "raises": {"E": "len(s) > 3"}}, {}))
        for body in ("return new Throwable().getStackTrace().length;", "return Integer.getInteger(\"java.vm.name\", 0);",
                     "return gov.nasa.jpf.vm.Verify.getInt(0, 1);", "try { n++; } catch (Throwable t) { n = 0; } return n;",
                     "return (int) \\u0053ystem.nanoTime();", "return System.getenv().size();"):
            source = "public class Unit {\n    static int f(int n) { %s }\n}\n" % body
            self.assertIsNone(ask("f", [], ["result == result"], source=source), body)
        for name in ("ApPick", "ApMain", "ApH", "String", "Object"):       # the harness's own names, and those it relies on
            source = "public class Unit {\n    static int f(int n) { return n; }\n}\nclass %s { }\n" % name
            self.assertIsNone(ask("f", [], ["result == n"], source=source), name)
        self.assertNotEqual(ask("f", [], ["result == n + 1"], source="public class Unit { static int f(int n) { return n; } }\n"
                                "class java { static class math { } }\n")["status"], "bounded_no_violation")

    def test_every_printed_value_has_its_type(self):
        for tree in ("int", "long", "Integer", "Long", "boolean", "Boolean", "double", "Double", "String", ("arr", "int"),
                     ("arr", ("arr", "long")), ("list", "List", "String")):
            for level in range(5):
                for v in jpf.column(tree, level, FILE, None):
                    jpf.fresh(v, tree)
        self.assertEqual(plug.parse_type("List<String>"), ("list", "List", "String"))


if __name__ == "__main__":
    unittest.main()
