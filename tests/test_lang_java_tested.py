"""Java where traced execution has no answer (strings, collections): tested, never called proved.
Each tested method is one javac run and one JVM, so the main file is checked once and shared."""
import unittest

from ap.engine import api, langtest, project, testing
from ap.engine.backends import find_tool

FILE = r'''package demo;

import java.util.ArrayList;
import java.util.List;

public class Words {
    // ensures: len(result) == len(s)
    // ensures: forall(k, 0, len(s), result[k] == s[len(s) - 1 - k])
    public static String reverse(String s) {
        return new StringBuilder(s).reverse().toString();
    }

    // requires: len(xs) > 0
    // ensures: forall(k, 0, len(xs), xs[k] <= result)
    // ensures: exists(k, 0, len(xs), xs[k] == result)
    public static int maxOf(List<Integer> xs) {
        int m = xs.get(0);
        for (int x : xs) if (x > m) m = x;
        return m;
    }

    // requires: len(xs) > 0
    // ensures: exists(k, 0, len(xs), xs[k] == result)
    public static int maxWrong(List<Integer> xs) {
        int m = 0;
        for (int x : xs) if (x > m) m = x;
        return m;
    }

    // requires: len(xs) > 0
    // ensures: len(xs) == len(old(xs))
    // ensures: forall(k, 0, len(xs) - 1, xs[k] <= xs[k + 1])
    static void sortIt(String[] xs) { java.util.Arrays.sort(xs); }

    // ensures: len(result) == len(rows)
    // ensures: forall(k, 0, len(rows), result[k] == len(rows[k]))
    static List<Integer> sizes(long[][] rows) {
        List<Integer> out = new ArrayList<>();
        for (long[] r : rows) out.add(r.length);
        return out;
    }

    // ensures: result == len(s)
    static int firstWord(String s) {
        return s.substring(0, s.indexOf(' ')).length();
    }

    // `int` wraps silently; the clause is about integers
    // requires: n >= 0
    // ensures: result == len(s) + n
    static int padded(String s, int n) { return s.length() + n; }

    // the method's own IllegalArgumentException: it declines the input
    // ensures: result >= 0
    static int root(String label, int n) {
        if (n < 0) throw new IllegalArgumentException("negative");
        return (int) Math.sqrt(n);
    }

    // NumberFormatException is an IllegalArgumentException too, but the library raised it
    // ensures: result >= 0
    static int parse(String s) {
        if (s.isEmpty()) throw new IllegalArgumentException("empty");
        return Integer.parseInt(s);
    }

    // requires: n >= 0
    // ensures: result >= 0
    static int depth(String s, int n) { return n == 0 ? s.length() : 1 + depth(s, n - 1); }

    // ensures: len(result) >= 0
    static String nothing(String s) { return null; }

    // ensures: result >= 0
    int instance(String s) { return s.length(); }

    // ensures: result >= 0
    static <T> int generic(List<T> xs) { return xs.size(); }

    // ensures: result >= 0
    static int many(String... xs) { return xs.length; }

    // ensures: result == a + b
    static int add(int a, int b) { return a + b; }
}
'''

OUTSIDE = r'''
import java.nio.file.*;
class Io {
    // ensures: result >= 0
    static int size(String p) throws Exception { return Files.readAllBytes(Paths.get(p)).length; }
}
'''

STATE = r'''
class Counter {
    static int count = 0;
    // ensures: result > 0
    static int next(String s) { count += s.length() + 1; return count; }
}
'''


def found():
    return bool(find_tool("javac") and find_tool("java"))


def functions(text):
    report = project.traced_report(text, "java", project.source_specs(text, "java"), 4000)
    return {f["name"]: f for f in report["functions"]}


class JavaReading(unittest.TestCase):
    """No compiler is needed to read signatures and print clauses."""

    def test_registered_beside_the_proof_method(self):
        self.assertIn("java", langtest.EXTRA)
        self.assertNotIn("java", langtest.LANGUAGES)
        self.assertIn("java", testing.RUNNERS)

    def test_same_functions_and_lines_as_the_tracing_reader(self):
        mine = [(f["name"], f["line"]) for f in langtest.EXTRA["java"].functions(FILE)]
        self.assertEqual(mine, [(f["name"], f["line"]) for f in api.parse_source(FILE, "java")])
        self.assertEqual(project.source_specs(FILE, "java")["maxOf"]["requires"], ["len(xs) > 0"])

    def test_kinds(self):
        kind = langtest.EXTRA["java"].kind
        self.assertEqual([kind(t) for t in ("int", "long", "boolean", "String", "double", "int[]", "List<List<String>>",
                                            "long[][]", "java.util.ArrayList<Integer>")],
                         ["int", "int", "bool", "str", "float", "list:int", "list:list:str", "list:list:int", "list:int"])
        self.assertEqual([kind(t) for t in ("char", "Map<String, Integer>", "List<int>", "List<Integer>[]", "Object")], [None] * 5)

    def test_uncallable_methods_say_why(self):
        nested = "class A {\n  static class B { static int f(String s) { return 1; } }\n  private static int g(String s) { return 1; }\n" \
                 "  static int h(int x) { return 1; }\n  static int h(long x) { return 1; }\n}\n"
        read = {f["name"]: f["params"][0][0] for f in langtest.EXTRA["java"].functions(nested)}
        self.assertIn("nested class", read["f"])
        self.assertIn("private", read["g"])
        self.assertIn("more than once", read["h"])


@unittest.skipUnless(found(), "a JDK is not installed")
class JavaTested(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = functions(FILE)

    def fail_of(self, name):
        return self.got[name]["universal"]["failures"][0]

    def test_statuses(self):
        self.assertEqual({n: f["status"] for n, f in self.got.items()}, {
            "reverse": "tested_no_violation", "maxOf": "tested_no_violation", "sortIt": "tested_no_violation",
            "sizes": "tested_no_violation", "root": "tested_no_violation",
            "maxWrong": "counterexample_confirmed", "firstWord": "counterexample_confirmed",
            "padded": "counterexample_confirmed", "parse": "counterexample_confirmed", "depth": "counterexample_confirmed",
            "add": "counterexample_confirmed",              # decided by traced execution itself
            "nothing": "unsupported", "instance": "unsupported", "generic": "unsupported", "many": "unsupported"})

    def test_what_tracing_does_not_analyse_is_tested_and_says_so(self):
        for name in ("reverse", "maxOf", "sortIt", "sizes", "root"):
            f = self.got[name]
            self.assertIn("not a proof", f["reason"])
            self.assertIn("Not proved because", f["reason"])
            self.assertEqual(f["universal"]["tested"]["unread"], [])         # every clause was evaluated
            self.assertGreater(f["universal"]["tested"]["ran"], 0)

    def test_wrong_method_fails_on_a_real_input(self):
        fail = self.fail_of("maxWrong")
        xs = fail["inputs"]["xs"]
        self.assertTrue(xs and all(x < 0 for x in xs))          # only an all-negative list breaks it: 0 is not in it
        self.assertEqual(fail["clause"], "exists(k, 0, len(xs), xs[k] == result)")
        self.assertEqual(fail["outcome"], "returns 0")
        self.assertIn("found by testing", fail["evidence"])

    def test_runtime_exception_is_a_failure(self):
        fail = self.fail_of("firstWord")
        self.assertNotIn(" ", fail["inputs"]["s"])              # no space: indexOf answers -1
        self.assertIsNone(fail["clause"])
        self.assertIn("StringIndexOutOfBoundsException", fail["outcome"])

    def test_wraparound_breaks_a_clause_about_integers(self):
        fail = self.fail_of("padded")
        s, n = fail["inputs"]["s"], fail["inputs"]["n"]
        self.assertGreater(len(s) + n, 2 ** 31 - 1)             # the sum is not an `int`
        self.assertEqual(fail["clause"], "result == len(s) + n")
        self.assertEqual(fail["outcome"], "returns %d" % (len(s) + n - 2 ** 32))

    def test_own_argument_exception_declines_and_the_library_one_fails(self):
        self.assertGreater(self.got["root"]["universal"]["tested"]["ran"], 0)      # negative n was declined, not failed
        fail = self.fail_of("parse")
        self.assertNotEqual(fail["inputs"]["s"], "")            # the empty string was declined by the method itself
        self.assertIn("NumberFormatException", fail["outcome"])
        self.assertIn("not by the code of the file", fail["outcome"])

    def test_stack_overflow_is_attributed_to_its_input(self):
        fail = self.fail_of("depth")
        self.assertGreater(fail["inputs"]["n"], 10000)
        self.assertIn("StackOverflowError", fail["outcome"])

    def test_clause_that_cannot_be_evaluated_is_not_false_and_not_held(self):
        f = self.got["nothing"]
        self.assertNotIn("failures", f["universal"])
        self.assertIn("could not be evaluated", f["reason"])
        self.assertIn("the contract was not tested", f["reason"])

    def test_uncallable_methods_are_not_run(self):
        self.assertIn("instance method", self.got["instance"]["reason"])
        self.assertIn("type parameter", self.got["generic"]["reason"])
        self.assertIn("no values can be made for the type of xs", self.got["many"]["reason"])

    def test_nothing_that_reaches_outside_is_run(self):
        got = functions(OUTSIDE)
        self.assertEqual(got["size"]["status"], "unsupported")
        self.assertIn("not run on generated inputs", got["size"]["reason"])
        self.assertIn("java.nio", got["size"]["reason"])

    def test_static_state_is_not_run(self):
        got = functions(STATE)
        self.assertEqual(got["next"]["status"], "unsupported")
        self.assertIn("state kept between calls", got["next"]["reason"])

    def test_given_input_is_run_as_it_is(self):
        spec = project.source_specs(FILE, "java")["add"]
        lang = langtest.EXTRA["java"]
        got = langtest.test(lang, FILE, "add", spec, given=[[2147483647, 1]])
        self.assertEqual(got["failure"], {"inputs": {"a": 2147483647, "b": 1}, "outcome": "returns -2147483648",
                                          "clause": "result == a + b"})
        got = langtest.test(lang, FILE, "add", spec, given=[[2147483646, 1]])
        self.assertEqual((got["ran"], got["failure"]), (1, None))
        self.assertIn("skipped", langtest.test(lang, FILE, "add", spec, given=[[2 ** 31, 1]]))      # not an int: not run

    def test_a_tools_counterexample_is_confirmed_only_by_a_failing_run(self):
        spec = project.source_specs(FILE, "java")["maxWrong"]
        got = testing.confirm(FILE, "java", "maxWrong", spec, {"xs": [-3, -9]})
        self.assertEqual((got["inputs"], got["outcome"]), ({"xs": [-3, -9]}, "returns 0"))
        self.assertIsNone(testing.confirm(FILE, "java", "maxWrong", spec, {"xs": [-3, 9]}))


if __name__ == "__main__":
    unittest.main()
