"""Symbolic PathFinder: a finder. It may show a failure of the real method, and never says that a method is right."""
import os
import tempfile
import unittest
from unittest import mock

from ap.engine import backends, methods, project
from ap.engine.toolplugins import spf

FILE = r'''package demo.sums;

public class Unit {
    // ensures: result >= 0
    static int absolute(int x) { return x < 0 ? -x : x; }

    // requires: lo <= hi
    // ensures: lo <= result && result <= hi
    static int clamp(int x, int lo, int hi) { return x < lo ? lo : x > hi ? hi : x; }

    static int magic(int n) { return n == 1234567 * 3 ? 1 : 0; }
    static int masked(int a) { return a ^ 0x55; }
    static int product(int a, int b) { return a * b; }
    static int quotient(int a, int b) { return a / b; }
    static long wide(long n) { return n == 9000000000000L ? -1 : n; }
    static boolean differ(boolean a, boolean b) { return a ? !b : b; }
    static boolean both(boolean a, boolean b) { return a || b; }
    static int triangle(int n) { int s = 0; for (int i = 1; i <= n; i++) s += i; return s; }
    static int next(int a) { return a + 1; }
    static int narrow(int a) { return (short) a; }
    static int picky(int n) { if (n < 0) throw new IllegalArgumentException("negative"); return n; }
    static int size(String s) { return s.length(); }
    static int endless(int n) { while (n > 5) { if (n < 0) n--; } return n; }
    static double half(double x) { return x / 2; }
    int member(int n) { return 1; }
    private static int hidden(int n) { return n; }
    static class Inner { static int twice(int n) { return n > 1000 ? 0 : 2 * n; } }
}
'''


def ask(name, requires=(), ensures=(), source=FILE, **options):
    return spf.BACKEND.check(source, "java", name, {"requires": list(requires), "ensures": list(ensures)}, options)


class WithoutTheTool(unittest.TestCase):
    def test_it_is_a_finder_everywhere(self):
        self.assertEqual((spf.BACKEND.method, spf.BACKEND.adapter), (backends.FINDER, True))
        row = next(m for m in methods.catalogue("java")[0]["methods"] if m["method"] == "spf")
        self.assertEqual(row["level"], "finds")

    def test_missing_or_broken_installation(self):
        with tempfile.TemporaryDirectory() as d, mock.patch.dict(os.environ, {"ANYPROOF_SPF": d, "ANYPROOF_TOOLS": d, "HOME": d}):
            self.assertIsNone(spf.BACKEND.detect())
            self.assertIsNone(ask("magic", [], ["result == 0"]))
            # every file is there and none is a program
            for p in ("core/build/RunJPF.jar", "src/build/jpf-symbc.jar", "src/build/jpf-symbc-classes.jar",
                      "src/lib/libz3java.so", "jdk8/bin/java", "jdk8/bin/javac"):
                os.makedirs(os.path.dirname(os.path.join(d, p)), exist_ok=True)
                open(os.path.join(d, p), "w").close()
            self.assertIsNone(spf.BACKEND.detect())

    def test_reading_the_output(self):
        types = spf.BACKEND.driver(FILE, "clamp", {"ensures": ["result == x"]})["types"]
        said = ("Property Violated: PC is constraint # = 1\nx_1_SYMINT[7] < hi_3_SYMINT[-2]\nProperty Violated: result is  \"x\"\n"
                "demo.sums.ApSpf.drive(1,2,3)  --> Return Value: --\ndemo.sums.ApSpf.drive(1,99999999999,3)  --> Return Value: --\n")
        self.assertEqual(spf.BACKEND.proposed(said, types), [[7, 0, -2], [1, 2, 3]])      # a value outside int is no input
        self.assertEqual(spf.BACKEND.proposed("no errors detected", types), [])


@unittest.skipUnless(spf.BACKEND.detect(), "Symbolic PathFinder is not installed")
class SpfTool(unittest.TestCase):
    def failure(self, *args, **more):
        got = ask(*args, **more)
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertIn("alone in a new process", got["failures"][0]["reason"])
        return got["failures"][0]

    def nothing(self, *args, **more):
        got = ask(*args, **more)
        self.assertEqual(got["status"], "inconclusive", got)
        self.assertIn("this tool misses some failures, so that is no evidence", got["reason"])
        return got["reason"]

    def test_through_the_project_also_when_named(self):
        source = FILE[:FILE.index("    static int magic")] + "}\n"
        for by_file in (False, True):
            with tempfile.TemporaryDirectory() as d:
                with open(os.path.join(d, "Unit.java"), "w", encoding="utf-8") as fh:
                    fh.write(source)
                if by_file:
                    with open(os.path.join(d, ".anyproof.json"), "w", encoding="utf-8") as fh:
                        fh.write('{"method": {"java": "spf"}, "enough": "tested"}')
                r = project.check_file(d, "Unit.java", fresh=True, backend="auto" if by_file else "spf")
            self.assertFalse(r.get("error"))
            got = {f["name"]: f for f in r["functions"]}
            self.assertEqual(got["absolute"]["status"], "counterexample_confirmed", got["absolute"].get("reason"))
            self.assertNotEqual((got["clamp"].get("backend") or {}).get("status"), "bounded_no_violation")

    def test_planted_failures_it_finds(self):
        self.assertEqual(self.failure("magic", [], ["result == 0"])["inputs"], {"n": 3703701})
        self.assertEqual(self.failure("absolute", [], ["result >= 0"])["inputs"], {"x": -2 ** 31})
        self.assertEqual(self.failure("masked", [], ["result != 77"])["inputs"], {"a": 77 ^ 0x55})
        self.assertEqual(self.failure("wide", [], ["result == n"])["inputs"], {"n": 9000000000000})
        self.assertEqual(self.failure("both", [], ["result == (a != b)"])["inputs"], {"a": True, "b": True})
        self.assertEqual(self.failure("quotient", [], ["result == result"])["inputs"]["b"], 0)
        self.assertEqual(self.failure("triangle", ["n <= 12"], ["result != 45"])["inputs"], {"n": 9})
        f = self.failure("product", [], ["result != 1073676289"])["inputs"]
        self.assertEqual((f["a"] * f["b"] - 1073676289) % 2 ** 32, 0)
        self.assertIsNone(ask("twice", ["n >= 0 && n < 5000"], ["result == 2 * n"]))     # a nested class is not sent

    def test_a_right_method_gets_no_positive_result(self):
        self.nothing("clamp", ["lo <= hi"], ["lo <= result && result <= hi"])
        self.nothing("differ", [], ["result == (a != b)"])
        self.nothing("picky", [], ["result == n"])              # it declines negative numbers itself

    def test_planted_failures_it_misses_are_not_a_pass(self):
        for args in (("next", [], ["result == a + 1"]), ("narrow", [], ["result == a"])):
            got = ask(*args)
            if got["status"] != "potential_counterexample":
                self.assertEqual(got["status"], "inconclusive", got)
                self.assertIn("no evidence", got["reason"])

    def test_a_loop_without_end(self):
        got = ask("endless", ["n <= 5"], ["result == n"], seconds=5)
        self.assertEqual(got["status"], "inconclusive")

    def test_what_is_not_stated_is_not_run(self):
        self.assertIsNone(ask("size", [], ["result == len(s)"]))
        self.assertIsNone(ask("half", [], ["result <= x || result > x"]))
        self.assertIsNone(ask("member", [], ["result == 1"]))
        self.assertIsNone(ask("hidden", [], ["result == n"]))
        self.assertIsNone(ask("product", [], ["result == a * b"]))      # the product needs more than 63 bits
        self.assertIsNone(ask("wide", [], ["result + 1 == n + 1"]))     # so does a sum of longs
        self.assertIsNone(ask("magic"))
        self.assertIsNone(spf.BACKEND.check(FILE, "java", "magic", {"ensures": ["result == 0"], "raises": {"E": "n > 3"}}, {}))
        for body in ("return new Throwable().getStackTrace().length;", "try { n++; } catch (Throwable t) { n = 0; } return n;",
                     "return gov.nasa.jpf.vm.Verify.getInt(0, 1);"):
            self.assertIsNone(ask("f", [], ["result == n"], source="public class Unit {\n    static int f(int n) { %s }\n}\n" % body))

    def test_newer_java_is_said(self):
        got = ask("f", [], ["result == n"], source="public class Unit {\n    static int f(int n) { var x = n; return x; }\n}\n")
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("Java 8", got["reason"])

    def test_success_words_without_work_and_time_limits(self):
        real = spf.Spf.explore
        try:
            for said in ("no errors detected\n", "", None):
                spf.Spf.explore = staticmethod(lambda *a: (said, None if said is not None else "did not finish"))
                got = ask("magic", [], ["result == 0"])
                self.assertEqual(got["status"], "inconclusive")
                self.assertIn("did not explore", got["reason"])
            # a proposed input on which the real method does not fail is no failure
            spf.Spf.explore = staticmethod(lambda *a: (
                "search started\nProperty Violated: PC is c\nn_1_SYMINT[5] == CONST_5\nProperty Violated: result is \"x\"\n", None))
            self.nothing("magic", [], ["result == 0"])
        finally:
            spf.Spf.explore = staticmethod(real)


if __name__ == "__main__":
    unittest.main()
