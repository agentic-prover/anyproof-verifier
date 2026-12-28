"""JQF with Zest as a chosen method for Java: a test, never a proof, and never a pass for something not evaluated."""
import unittest

from ap.engine.toolplugins import jqf
from test_tool_jazzer import BROKEN, FILE, OUTSIDE, STATE, report

MAGIC = r"""public class Unit {
    static int f(String s) {
        if (s.length() < 5) return 0;
        if (s.charAt(0) != 'a') return 0;
        if (s.charAt(1) != 'b') return 0;
        if (s.charAt(2) != '0') return 0;
        if (s.charAt(3) != 'A') return 0;
        if (s.charAt(4) != '9') return 0;
        return -1;
    }
}
"""


def ask(name, requires=(), ensures=(), source=FILE, **options):
    """The adapter alone, without the steps AnyProof runs before and after it. The number of inputs ends a run, not
    the time, so that the result does not depend on the speed of the machine."""
    return jqf.BACKEND.check(source, "java", name, {"requires": list(requires), "ensures": list(ensures)},
                             dict({"seconds": 60, "runs": 2500}, **options))


@unittest.skipUnless(jqf.BACKEND.detect(), "JQF is not installed")
class JqfTool(unittest.TestCase):
    def test_through_the_project(self):
        source = "\n".join(["package demo.words;", "import java.util.*;", "public class Unit {"] + [
            FILE[FILE.index(a):FILE.index(b)] for a, b in (
                ("    // ensures: len(result) == len(s) + len(t)", "    // requires: len(xs) > 0\n    // ensures: len(xs) == len(old"),
                ("    // requires: len(xs) > 0\n    // ensures: exists", "    // `int` wraps"))] + ["}"])
        got = report(source, "jqf")
        f = got["join"]
        self.assertEqual((f["status"], f["backend"]["tool"]), ("tested_no_violation", "jqf"), f.get("reason"))
        self.assertIn("not a proof", f["reason"].lower())
        self.assertGreater(f["backend"]["examples"], 100)
        self.assertGreater(f["backend"]["extremes"], 0)
        f = got["maxWrong"]
        self.assertEqual(f["status"], "counterexample_confirmed", f.get("reason"))
        xs = f["universal"]["failures"][0]["inputs"]["xs"]
        self.assertTrue(xs and max(xs) < 0)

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

    def failure(self, *args, **more):
        got = ask(*args, **dict({"runs": 60000}, **more))
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertIn("alone in a new process", got["failures"][0]["reason"])
        return got["failures"][0]

    def test_wraparound_and_new_objects(self):
        f = self.failure("total", ["a > 0 && b > 0"], ["result > 0"])
        self.assertGreater(f["inputs"]["a"] + f["inputs"]["b"], 2 ** 63 - 1)
        f = self.failure("same", ["len(s) >= 0 && a == b"], ["result == true"])
        self.assertFalse(-129 < f["inputs"]["a"] < 128)
        f = self.failure("spoil", ["len(xs) > 0"], ["xs[0] == old(xs)[0]"])
        self.assertNotEqual(f["inputs"]["xs"][0], "gone")

    def test_exceptions(self):
        self.assertIn("NumberFormatException", self.failure("parse", [], ["result >= 0 || result < 0"])["outcome"])
        self.assertIn("StackOverflowError", self.failure("depth", ["n >= 0"], ["result >= 0"])["outcome"])

    def test_the_fixed_list_holds_the_limits(self):
        for types, limits in ((["int"], 31), (["long"], 63), (["int"] * 6, 31), (["Long", "String", "boolean"] * 2, 63)):
            rows = jqf.fixed(types, "", None)
            self.assertLessEqual(len(rows), jqf.EDGES)
            for i, t in enumerate(types):
                if t in ("int", "long", "Long"):
                    self.assertTrue({-2 ** limits, 2 ** limits - 1} <= {r[i] for r in rows}, types)

    def test_nothing_evaluated_is_never_a_pass(self):
        for args, words in ((("nobody", ["len(s) < 0"], ["result == 12345"]), "none was both accepted"),
                            (("never", [], ["result >= 0"]), "declined"),
                            (("beyond", [], ["result == len(s)", "s[len(s)] == s[0]"]), "had no value")):
            got = ask(*args, runs=1000)
            self.assertEqual(got["status"], "inconclusive", args)
            self.assertIn(words, got["reason"])

    def test_a_call_that_does_not_return(self):
        each, jqf.Jqf.EACH = jqf.Jqf.EACH, 2
        try:
            got = ask("endless", [], ["result == n"])
        finally:
            jqf.Jqf.EACH = each
        self.assertEqual(got["status"], "inconclusive", got["reason"])
        self.assertIn("did not return", got["reason"])

    def test_a_tool_that_breaks_is_not_a_pass(self):
        got = ask("f", [], ["result == len(s)"], source=BROKEN)
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("compiled", got["reason"])
        old = jqf.TARGET
        try:
            for change in (("@Fuzz public void contract(", "public void contract("),
                           ("int r = ApRun.step(in.values);", "if (true) System.exit(0); int r = 1;"),
                           ("int r = ApRun.step(in.values);", "if (true) throw new Error(\"broken\"); int r = 1;")):
                jqf.TARGET = old.replace(*change)
                self.assertNotEqual(old, jqf.TARGET)
                self.assertEqual(ask("join", [], ["len(result) == len(s) + len(t)"])["status"], "inconclusive", change)
        finally:
            jqf.TARGET = old

    def test_coverage_leads_to_a_string_compared_character_by_character(self):
        f = self.failure("f", [], ["result >= 0"], source=MAGIC, seconds=60, runs=2000000)
        self.assertTrue(f["inputs"]["s"].startswith("ab0A9"), f["inputs"])

    def test_what_is_not_stated_or_could_tell_is_not_run(self):
        self.assertIsNone(ask("join", [], ["len(result) >= 0", "result == approximately(s)"]))
        self.assertIsNone(ask("join"))
        self.assertIsNone(ask("member", [], ["result == 1"]))
        self.assertIsNone(ask("size", [], ["result >= 0"], source=OUTSIDE))
        self.assertIsNone(ask("next", [], ["result >= 0"], source=STATE))
        self.assertIsNone(jqf.BACKEND.check(FILE, "java", "join", {"ensures": ["len(result) >= 0"], "raises": {"E": "len(s) > 3"}}, {}))
        for body in ("return new Throwable().getStackTrace().length;", "return Boolean.getBoolean(\"jqf.ei.QUIET_MODE\") ? 1 : 0;",
                     "return (int) \\u0053ystem.nanoTime();"):
            source = "public class Unit {\n    static int f(int n) { %s }\n}\n" % body
            self.assertIsNone(ask("f", [], ["result == result"], source=source), body)
        for name in ("ApRun", "ApFuzz", "ApStart", "String"):
            source = "public class Unit {\n    static int f(int n) { return n; }\n}\nclass %s { }\n" % name
            self.assertIsNone(ask("f", [], ["result == n"], source=source), name)


if __name__ == "__main__":
    unittest.main()
