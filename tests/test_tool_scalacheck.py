"""ScalaCheck as a chosen method for Scala: a test, never a proof, and never a pass for something not evaluated."""
import os
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor

from ap.engine import langtest, project
from ap.engine.langplugins import scala as plug
from ap.engine.toolplugins import scalacheck

FILE = r'''package demo

object Words {
  // requires: len(xs) > 0
  // ensures: len(xs) == len(old(xs))
  // ensures: forall(k, 0, len(xs) - 1, xs[k] <= xs[k + 1])
  def sortIt(xs: Array[Int]): Unit = scala.util.Sorting.quickSort(xs)

  // ensures: len(result) == len(rows)
  // ensures: forall(k, 0, len(rows), result[k] == len(rows[k]))
  def sizes(rows: List[Vector[Long]], b: Boolean, d: Double, s: Seq[String]): List[Int] = rows.map(_.length)
}

// requires: len(xs) > 0
// ensures: exists(k, 0, len(xs), xs[k] == result)
def maxWrong(xs: List[Int]): Int = xs.foldLeft(0)((a, b) => if (a > b) a else b)

// `Int` wraps silently; the clause is about integers
// ensures: result == len(s) + n
def padded(s: String, n: Int): Int = s.length + n

// requires: a > 0 && b > 0
// ensures: result > 0
def total(a: Long, b: Long): Long = a + b

// ensures: result == xs[0]
def headOf(xs: List[Int]): Int = xs.head

// the function declines what it does not take: these inputs are not counted
// ensures: result >= 0
def root(n: Int): Int = { require(n >= 0); scala.math.sqrt(n.toDouble).toInt }

// ensures: result >= 0
def never(s: String): Int = throw new IllegalStateException("always")

// requires: len(s) < 0
// ensures: result == 12345
def nobody(s: String): Int = s.length

// ensures: result == len(s)
// ensures: s[len(s)] == s[0]
def beyond(s: String): Int = s.length

// ensures: s[0] == result
def first(s: String): String = s.take(1)

// requires: s[len(s)] == s[0]
// ensures: 1 == 2
def novalue(s: String): Int = s.length

// ensures: result == n
def endless(n: Int): Int = { var k = 0; while (n > 5 && k >= 0) { k = (k + 1) % 7 }; n }

// ensures: result == 1
def generic[T](s: String): Int = 1
'''
OUTSIDE = "// ensures: result >= 0\ndef size(name: String): Int = scala.io.Source.fromFile(name).size\n"


def ask(name, requires=(), ensures=(), source=FILE, **options):
    return scalacheck.BACKEND.check(source, "scala", name, {"requires": list(requires), "ensures": list(ensures)}, options)


@unittest.skipUnless(scalacheck.BACKEND.detect(), "ScalaCheck is not installed")
class ScalaCheckTool(unittest.TestCase):
    def test_through_the_project(self):
        parts = [FILE[FILE.index(a):FILE.index(b)] for a, b in (
            ("// requires: len(xs) > 0\n// ensures: exists", "// `Int` wraps"), ("// ensures: s[0] == result", "// requires: s[len(s)]"))]
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "unit.scala"), "w", encoding="utf-8") as fh:
                fh.write("\n".join(parts))
            r = project.check_file(d, "unit.scala", fresh=True, backend="scalacheck")
        self.assertFalse(r.get("error"))
        got = {f["name"]: f for f in r["functions"]}
        f = got["first"]
        self.assertEqual((f["status"], f["backend"]["tool"]), ("tested_no_violation", "scalacheck"), f.get("reason"))
        self.assertIn("not a proof", f["reason"].lower())
        f = got["maxWrong"]
        self.assertEqual(f["status"], "counterexample_confirmed", f.get("reason"))
        xs = f["universal"]["failures"][0]["inputs"]["xs"]
        self.assertTrue(xs and max(xs) < 0)

    def test_passes_count_only_evaluated_inputs(self):
        got = ask("sortIt", ["len(xs) > 0"], ["len(xs) == len(old(xs))", "forall(k, 0, len(xs) - 1, xs[k] <= xs[k + 1])"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertGreater(got["unmet"], 0)
        self.assertGreater(got["examples"], 300)
        self.assertLessEqual(got["examples"] + got["unmet"], got["generated"])
        got = ask("sizes", [], ["len(result) == len(rows)", "forall(k, 0, len(rows), result[k] == len(rows[k]))"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        got = ask("root", [], ["result >= 0"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertGreater(got["declined"], 0)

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

    def test_nothing_evaluated_is_never_a_pass(self):
        probes = ((("nobody", ["len(s) < 0"], ["result == 12345"]), "none was both accepted"),
                  (("novalue", ["s[len(s)] == s[0]"], ["1 == 2"]), "none was both accepted"),
                  (("never", [], ["result >= 0"]), "declined"),
                  (("beyond", [], ["result == len(s)", "s[len(s)] == s[0]"]), "had no value"),
                  (("endless", [], ["result == n"]), "did not return"))
        with ThreadPoolExecutor(3) as pool:
            answers = list(pool.map(lambda probe: ask(*probe[0]), probes))
        for (args, words), got in zip(probes, answers):
            self.assertEqual(got["status"], "inconclusive", args)
            self.assertIn(words, got["reason"])

    def test_a_tool_that_breaks_is_not_a_pass(self):
        old = scalacheck.CHECK
        try:
            for change in (("val got = Test.check(", "if (true) System.exit(0); val got = Test.check("),
                           ("val got = Test.check(", "if (true) throw new Error(\"broken\"); val got = Test.check("),
                           ("object ApCheck {", "object ApCheck { this does not compile")):
                scalacheck.CHECK = old.replace(*change)
                self.assertNotEqual(old, scalacheck.CHECK)
                self.assertEqual(ask("first", [], ["s[0] == result"])["status"], "inconclusive", change)
        finally:
            scalacheck.CHECK = old

    def test_what_is_not_stated_is_not_run(self):
        self.assertIsNone(ask("first", [], ["s[0] == result", "result == approximately(s)"]))
        self.assertIsNone(ask("first"))
        self.assertIsNone(ask("generic", [], ["result == 1"]))
        self.assertIsNone(ask("size", [], ["result >= 0"], source=OUTSIDE))
        self.assertIsNone(scalacheck.BACKEND.check(FILE, "scala", "first", {"ensures": ["s[0] == result"], "raises": {"E": "len(s) > 3"}}, {}))

    def test_an_exception_of_the_library_and_the_same_verdict_as_the_plug_in(self):
        f = self.failure("headOf", [], ["result == xs[0]"])
        self.assertEqual(f["inputs"], {"xs": []})
        self.assertIn("NoSuchElementException", f["outcome"])
        theirs = langtest.test(plug.LANGUAGE, FILE, "headOf", {"requires": [], "ensures": ["result == xs[0]"]})
        self.assertEqual(theirs["failure"]["outcome"].split(":")[0], f["outcome"].split(":")[0])


if __name__ == "__main__":
    unittest.main()
