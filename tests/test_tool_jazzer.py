"""Jazzer as a chosen method for Java: a test, never a proof, and never a pass for something not evaluated."""
import os
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor

from ap.engine import langtest, project
from ap.engine.langplugins import java as plug
from ap.engine.toolplugins import jazzer

FILE = r'''package demo.words;

import java.util.ArrayList;
import java.util.List;

public class Unit {
    // ensures: len(result) == len(s) + len(t)
    // ensures: forall(k, 0, len(s), result[k] == s[k])
    public static String join(String s, String t) { return new StringBuilder(s).append(t).toString(); }

    // requires: len(xs) > 0
    // ensures: len(xs) == len(old(xs))
    // ensures: forall(k, 0, len(xs) - 1, xs[k] <= xs[k + 1])
    static void sortIt(String[] xs) { java.util.Arrays.sort(xs); }

    // ensures: len(result) == len(rows)
    // ensures: forall(k, 0, len(rows), result[k] == len(rows[k]))
    static List<Integer> sizes(long[][] rows, boolean b, double d) {
        List<Integer> out = new ArrayList<>();
        for (long[] r : rows) out.add(r.length);
        return out;
    }

    // requires: len(xs) > 0
    // ensures: exists(k, 0, len(xs), xs[k] == result)
    public static int maxWrong(List<Integer> xs) {
        int m = 0;
        for (int x : xs) if (x > m) m = x;
        return m;
    }

    // `int` wraps silently; the clause is about integers
    // ensures: result == len(s) + n
    static int padded(String s, int n) { return s.length() + n; }

    // requires: a > 0 && b > 0
    // ensures: result > 0
    static long total(String s, long a, long b) { return a + b; }

    // NumberFormatException comes from the library: not the method's own decision
    // ensures: result >= 0 || result < 0
    static int parse(String s) {
        if (s.isEmpty()) throw new IllegalArgumentException("empty");
        return Integer.parseInt(s);
    }

    // requires: n >= 0
    // ensures: result >= 0
    static int depth(String s, int n) { return n == 0 ? s.length() : 1 + depth(s, n - 1); }

    // the method declines what it does not take: these inputs are not counted
    // ensures: result >= 0
    static int root(String s, int n) {
        if (n < 0) throw new IllegalArgumentException("negative");
        return (int) Math.sqrt(n);
    }

    // ensures: result >= 0
    static int never(String s) { throw new IllegalStateException("always"); }

    // requires: len(s) < 0
    // ensures: result == 12345
    static int nobody(String s) { return s.length(); }

    // the second clause has no value on any input
    // ensures: result == len(s)
    // ensures: s[len(s)] == s[0]
    static int beyond(String s) { return s.length(); }

    // the clause has no value on the empty string only
    // ensures: s[0] == result
    static String first(String s) { return s.isEmpty() ? "" : s.substring(0, 1); }

    // requires: s[len(s)] == s[0]
    // ensures: 1 == 2
    static int novalue(String s) { return s.length(); }

    // ensures: result == n
    static int endless(String s, int n) { while (n > 5) { if (s.length() > 1000) n--; } return n; }

    // compares objects, not numbers: right for the small ones the machine shares
    // requires: len(s) >= 0 && a == b
    // ensures: result == true
    static boolean same(String s, Integer a, Integer b) { return a == b; }

    // spoils its argument before it breaks the contract: the input reported is the one passed in
    // requires: len(xs) > 0
    // ensures: xs[0] == old(xs)[0]
    static void spoil(String[] xs) { if (xs[0].length() > 1) xs[0] = "gone"; }

    // ensures: result == approximately(s)
    static int unknown(String s) { return s.length(); }

    // wrong on strings that start with one word, compared one character at a time
    // ensures: result >= 0
    static int magic(String s) {
        if (s.length() >= 4 && s.charAt(0) == 'F' && s.charAt(1) == 'U' && s.charAt(2) == 'Z' && s.charAt(3) == 'Z') return -1;
        return s.length();
    }

    // ensures: result == 1
    static int quoted(String s) {
        return java.util.regex.Pattern.compile("[" + s.replaceAll("[^a-z]", "") + "z]").matcher("z").matches() ? 1 : 0;
    }

    // ensures: result == 1
    int member(String s) { return 1; }
}
'''

OUTSIDE = r'''public class Unit {
    // ensures: result >= 0
    static long size(String name) { return new java.io.File(name).length(); }
}
'''
STATE = r'''public class Unit {
    static int calls = 0;
    // ensures: result >= 0
    static int next(String s) { return ++calls; }
}
'''
BROKEN = "public class Unit {\n    // ensures: result == len(s)\n    static int f(String s) { return s.size(); }\n}\n"


def report(source, method="jazzer"):
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "Unit.java"), "w", encoding="utf-8") as fh:
            fh.write(source)
        r = project.check_file(d, "Unit.java", fresh=True, backend=method)
    assert not r.get("error"), r.get("error")
    return {f["name"]: f for f in r["functions"]}


def ask(name, requires=(), ensures=(), source=FILE, **options):
    """The adapter alone, without the steps AnyProof runs before and after it."""
    return jazzer.BACKEND.check(source, "java", name, {"requires": list(requires), "ensures": list(ensures)},
                                dict({"seconds": 5, "runs": 60000, "shrink_seconds": 5}, **options))


@unittest.skipUnless(jazzer.BACKEND.detect(), "Jazzer is not installed")
class JazzerTool(unittest.TestCase):
    def test_through_the_project(self):
        source = "\n".join(["package demo.words;", "import java.util.*;", "public class Unit {"] + [
            FILE[FILE.index(a):FILE.index(b)] for a, b in (
                ("    // ensures: len(result) == len(s) + len(t)", "    // requires: len(xs) > 0\n    // ensures: len(xs) == len(old"),
                ("    // requires: len(xs) > 0\n    // ensures: exists", "    // `int` wraps"),
                ("    // requires: len(s) < 0", "    // the second clause"))] + ["}"])
        got = report(source)
        f = got["join"]
        self.assertEqual((f["status"], f["backend"]["tool"]), ("tested_no_violation", "jazzer"), f.get("reason"))
        self.assertIn("not a proof", f["reason"].lower())
        self.assertGreater(f["backend"]["examples"], 500)
        f = got["maxWrong"]
        self.assertEqual(f["status"], "counterexample_confirmed", f.get("reason"))
        xs = f["universal"]["failures"][0]["inputs"]["xs"]
        self.assertTrue(xs and max(xs) < 0)
        self.assertNotEqual(got["nobody"]["status"], "tested_no_violation")

    def test_passes_count_only_evaluated_inputs(self):
        got = ask("sortIt", ["len(xs) > 0"], ["len(xs) == len(old(xs))", "forall(k, 0, len(xs) - 1, xs[k] <= xs[k + 1])"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertGreater(got["unmet"], 0)
        self.assertLessEqual(got["examples"] + got["unmet"], got["generated"])
        got = ask("sizes", [], ["len(result) == len(rows)", "forall(k, 0, len(rows), result[k] == len(rows[k]))"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        got = ask("root", [], ["result >= 0"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertGreater(got["declined"], 0)
        got = ask("first", [], ["s[0] == result"])
        self.assertEqual((got["status"], got["not_evaluated"]), ("tested_no_violation", 1), got["reason"])

    def failure(self, *args, **more):
        got = ask(*args, **more)
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertIn("alone in a new process", got["failures"][0]["reason"])
        return got["failures"][0]

    def test_wraparound_is_a_failure(self):
        f = self.failure("padded", [], ["result == len(s) + n"])
        self.assertGreater(len(f["inputs"]["s"].encode("utf-16-le", "surrogatepass")) // 2 + f["inputs"]["n"], 2 ** 31 - 1)
        f = self.failure("total", ["a > 0 && b > 0"], ["result > 0"])
        self.assertGreater(f["inputs"]["a"] + f["inputs"]["b"], 2 ** 63 - 1)

    def test_inputs_are_new_objects_and_reported_as_passed(self):
        f = self.failure("same", ["len(s) >= 0 && a == b"], ["result == true"])
        self.assertEqual(f["inputs"]["a"], f["inputs"]["b"])
        self.assertFalse(-129 < f["inputs"]["a"] < 128)
        f = self.failure("spoil", ["len(xs) > 0"], ["xs[0] == old(xs)[0]"])
        self.assertGreater(len(f["inputs"]["xs"][0]), 1)
        self.assertNotEqual(f["inputs"]["xs"][0], "gone")

    def test_exceptions_of_the_library_and_the_machine(self):
        f = self.failure("parse", [], ["result >= 0 || result < 0"])
        self.assertIn("NumberFormatException", f["outcome"])
        with self.assertRaises(ValueError):
            int(f["inputs"]["s"] if f["inputs"]["s"].isascii() else "x")
        f = self.failure("depth", ["n >= 0"], ["result >= 0"])
        self.assertIn("StackOverflowError", f["outcome"])

    def test_nothing_evaluated_is_never_a_pass(self):
        probes = ((("nobody", ["len(s) < 0"], ["result == 12345"]), "none was both accepted"),
                  (("novalue", ["s[len(s)] == s[0]"], ["1 == 2"]), "none was both accepted"),
                  (("never", [], ["result >= 0"]), "declined"),
                  (("beyond", [], ["result == len(s)", "s[len(s)] == s[0]"]), "had no value"))
        with ThreadPoolExecutor(3) as pool:
            answers = list(pool.map(lambda probe: ask(*probe[0], runs=20000), probes))
        for (args, words), got in zip(probes, answers):
            self.assertEqual(got["status"], "inconclusive", args)
            self.assertIn(words, got["reason"])

    def test_a_call_that_does_not_return(self):
        got = ask("endless", [], ["result == n"])
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("did not return", got["reason"])

    def test_a_file_that_does_not_compile(self):
        got = ask("f", [], ["result == len(s)"], source=BROKEN)
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("compiled", got["reason"])

    def test_a_tool_that_breaks_is_not_a_pass(self):
        old = jazzer.TARGET
        try:
            for change in (("public static void fuzzerTestOneInput(", "public static void fuzzerTestNoInput("),
                           ("if (ApRun.step(", "if (true) System.exit(0); if (ApRun.step("),
                           ("if (ApRun.step(", "if (true) throw new Error(\"broken\"); if (ApRun.step(")):
                jazzer.TARGET = old.replace(*change)
                self.assertNotEqual(old, jazzer.TARGET)
                self.assertEqual(ask("join", [], ["len(result) == len(s) + len(t)"])["status"], "inconclusive", change)
        finally:
            jazzer.TARGET = old

    def test_coverage_finds_a_constant_compared_character_by_character(self):
        f = self.failure("magic", [], ["result >= 0"], seconds=30, runs=2000000, shrink_seconds=10)
        self.assertTrue(f["inputs"]["s"].startswith("FUZZ"), f["inputs"])
        # how far it is minimised depends on how fast the machine is, so its length is not checked

    def test_detectors_of_the_tool_do_not_decide(self):
        # a regular expression made from the input: a "finding" for Jazzer, nothing the contract speaks of
        got = ask("quoted", [], ["result == 1"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertEqual(got["declined"], 0)

    def test_what_is_not_stated_is_not_run(self):
        self.assertIsNone(ask("unknown", [], ["result == approximately(s)"]))
        self.assertIsNone(ask("join", [], ["len(result) >= 0", "result == approximately(s)"]))
        self.assertIsNone(ask("join"))
        self.assertIsNone(ask("member", [], ["result == 1"]))
        self.assertIsNone(ask("size", [], ["result >= 0"], source=OUTSIDE))
        self.assertIsNone(ask("next", [], ["result >= 0"], source=STATE))
        self.assertIsNone(jazzer.BACKEND.check(FILE, "java", "join", {"ensures": ["len(result) >= 0"], "raises": {"E": "len(s) > 3"}}, {}))

    def test_same_verdict_as_the_language_plug_in(self):
        for name, requires, ensures in (("root", [], ["result >= 0"]), ("never", [], ["result >= 0"])):
            mine = ask(name, requires, ensures)["status"]
            spec = {"requires": requires, "ensures": ensures}
            theirs = langtest.test(plug.LANGUAGE, FILE, name, spec)
            self.assertEqual({"potential_counterexample": "failure", "tested_no_violation": "pass"}.get(mine, "open"),
                             "failure" if theirs.get("failure") else "pass" if theirs.get("ran") else "open", name)


if __name__ == "__main__":
    unittest.main()
