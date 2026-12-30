"""Scala 3 is tested against its contracts, not proved. Each tested function is one scalac run,
so the main file below is checked once and its results are shared by the tests."""
import unittest

from ap.engine import langtest
from ap.engine.backends import find_tool

SC_FILE = r'''package demo

import scala.annotation.tailrec
import scala.math.max

// requires: lo <= hi
// ensures: result >= lo && result <= hi
// ensures: (x >= lo && x <= hi) ==> result == x
def clamp(x: Int, lo: Int, hi: Int): Int =
  if x < lo then lo else if x > hi then hi else x

// requires: len(xs) > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
def maxOf(xs: List[Int]): Int = {
  @tailrec
  def loop(rest: List[Int], best: Int): Int = rest match {
    case Nil => best
    case h :: t => loop(t, max(h, best))
  }
  loop(xs, xs.head)
}

// requires: len(xs) > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
def maxWrong(xs: List[Int]): Int =
  var m = 0
  for v <- xs do if v > m then m = v
  m

// requires: len(xs) >= 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
def biggest(xs: List[Int]): Int = xs.max

// ensures: result == a + b
def add(a: Int, b: Int): Int = a + b

object Arrays {
  // requires: len(xs) > 0 && xs[0] < 1000
  // ensures: len(xs) == len(old(xs))
  // ensures: xs[0] == old(xs[0]) + 1
  // ensures: result == old(xs[0])
  def bump(xs: Array[Int]): Int = {
    val was = xs(0)
    xs(0) = was + 1
    was
  }
}

// ensures: result > 0
def generic[T](x: T): Int = 1

class Box(val n: Int) {
  // ensures: result > 0
  def member(k: Int): Int = 1
}
'''

SC_OUTSIDE = '''import scala.io.Source

// ensures: result >= 0
def reads(path: String): Int = Source.fromFile(path).mkString.length
'''

SC_SIGNATURES = '''
object M:
  // ensures: result >= 0
  def inObject(xs: Vector[Long], s: String): Int =
    def helper(k: Int): Int = k
    helper(xs.length)

  private def hidden(x: Int): Int = x
end M

trait T:
  def abstractOne(x: Int): Int
  def inTrait(x: Int): Int = x

def defaulted(x: Int, y: Int = 3): Int = x + y
def byName(x: => Int): Int = x
def curried(x: Int)(y: Int): Int = x + y
def withUsing(x: Int)(using o: Ordering[Int]): Int = x
def nested(xs: Seq[Array[Double]], b: Boolean): Boolean = b
'''


def functions(text):
    from ap.engine import project
    report = project.traced_report(text, "scala", project.source_specs(text, "scala"), 4000)
    return {f["name"]: f for f in report["functions"]}


class ScalaReader(unittest.TestCase):
    """The signature reader needs no compiler."""

    def test_contract_comments_are_found_at_the_reported_lines(self):
        from ap.engine import project
        specs = project.source_specs(SC_FILE, "scala")
        self.assertEqual(specs["clamp"]["requires"], ["lo <= hi"])
        self.assertEqual(len(specs["clamp"]["ensures"]), 2)
        self.assertEqual(specs["maxOf"]["requires"], ["len(xs) > 0"])
        self.assertEqual(len(specs["bump"]["ensures"]), 3)             # a function of a top-level object
        self.assertEqual(specs["add"], {"ensures": ["result == a + b"]})
        self.assertNotIn("loop", specs)

    def test_signatures(self):
        lang = langtest.LANGUAGES["scala"]
        got = {f["name"]: f for f in lang.functions(SC_SIGNATURES)}
        kinds = lambda n: [lang.kind(t) if t else None for _, t in got[n]["params"]]
        self.assertEqual(got["inObject"]["call"], "M.inObject")
        self.assertEqual(kinds("inObject"), ["list:int", "str"])
        self.assertEqual(kinds("nested"), ["list:list:float", "bool"])
        self.assertNotIn("helper", got)             # a local function is not a function of the file
        self.assertNotIn("abstractOne", got)
        for name in ("hidden", "inTrait", "defaulted", "byName", "curried", "withUsing"):
            self.assertIn(None, kinds(name), name)
        top = {f["name"]: f for f in lang.functions(SC_FILE)}
        self.assertEqual(top["bump"]["call"], "Arrays.bump")
        self.assertEqual(top["clamp"]["line"], SC_FILE.split("\n").index(
            "def clamp(x: Int, lo: Int, hi: Int): Int =") + 1)
        self.assertNotIn("loop", top)

    @unittest.skipUnless(find_tool("scalac"), "scalac is not installed")
    def test_shared_state_is_not_run(self):
        lang = langtest.LANGUAGES["scala"]
        text = "object Counter {\n  var n = 0\n  def next(k: Int): Int = { n += k; n }\n}\n"
        self.assertIsNone(lang.functions(text)[0]["params"][0][1])
        self.assertIn("state kept between calls", lang.functions(text)[0]["params"][0][0])
        top = "var n = 0\n// ensures: result >= 0\ndef next(k: Int): Int = k\n"
        self.assertIn("not run on generated inputs", langtest.test(lang, top, "next", {})["skipped"])


@unittest.skipUnless(find_tool("scalac") and find_tool("java"), "scalac is not installed")
class Scala(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = functions(SC_FILE)

    def test_statuses(self):
        self.assertEqual({n: f["status"] for n, f in self.got.items()}, {
            "clamp": "tested_no_violation", "maxOf": "tested_no_violation",
            "maxWrong": "counterexample_confirmed", "biggest": "counterexample_confirmed",
            "add": "counterexample_confirmed", "bump": "tested_no_violation",
            "generic": "unsupported", "member": "unsupported"})

    def test_passing_is_a_test_and_says_so(self):
        for name in ("clamp", "maxOf"):
            f = self.got[name]
            self.assertIn("not a proof", f["reason"])
            self.assertIn("no proof method", f["reason"])
            self.assertEqual(f["universal"]["tested"]["unread"], [])        # every clause was evaluated
            self.assertGreater(f["universal"]["tested"]["ran"], 0)

    def test_wrong_function_fails_on_a_real_input(self):
        fail = self.got["maxWrong"]["universal"]["failures"][0]
        xs = fail["inputs"]["xs"]
        self.assertTrue(xs and all(x < 0 for x in xs))      # only an all-negative list breaks it: 0 is not in it
        self.assertEqual(fail["clause"], "exists(k, 0, len(xs), xs[k] == result)")
        self.assertEqual(fail["outcome"], "returns 0")

    def test_runtime_exception_is_a_failure(self):
        fail = self.got["biggest"]["universal"]["failures"][0]
        self.assertEqual(fail["inputs"]["xs"], [])          # allowed by requires; `.max` of nothing throws
        self.assertIsNone(fail["clause"])
        self.assertIn("UnsupportedOperationException", fail["outcome"])

    def test_wraparound_is_a_violation(self):
        fail = self.got["add"]["universal"]["failures"][0]
        a, b = fail["inputs"]["a"], fail["inputs"]["b"]
        self.assertFalse(-2 ** 31 <= a + b < 2 ** 31)       # the sum does not fit 32 bits
        self.assertEqual(fail["clause"], "result == a + b")
        wrapped = (a + b + 2 ** 31) % 2 ** 32 - 2 ** 31
        self.assertEqual(fail["outcome"], "returns %d" % wrapped)

    def test_old_holds_the_entry_values_of_an_array(self):
        # the function changes xs[0] in place: `xs[0] == old(xs[0]) + 1` holds only if old() is the entry value
        f = self.got["bump"]
        self.assertEqual(f["universal"]["tested"]["unread"], [])
        self.assertGreater(f["universal"]["tested"]["ran"], 0)

    def test_generic_functions_and_members_are_not_run(self):
        self.assertIn("Not tested either", self.got["generic"]["reason"])
        self.assertIn("type parameter", self.got["generic"]["reason"])
        self.assertIn("member of a class", self.got["member"]["reason"])

    def test_nothing_that_reaches_outside_is_run(self):
        got = functions(SC_OUTSIDE)
        self.assertEqual(got["reads"]["status"], "unsupported")
        self.assertIn("not run on generated inputs", got["reads"]["reason"])


if __name__ == "__main__":
    unittest.main()
