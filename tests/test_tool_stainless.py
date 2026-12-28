"""Stainless as a plug-in: a proof only when every verification condition of the function, copied
unchanged, is valid, and only of the contract as written. Scala has no proof method of its own
here: its tester runs first and a tested result is reopened for the tool that was named."""
import sys
import tempfile
import time
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import project
from ap.engine.toolplugins import stainless

SOURCE = """
// requires: lo <= hi
// ensures: result >= lo && result <= hi
// ensures: (x >= lo && x <= hi) ==> result == x
def clamp(x: Int, lo: Int, hi: Int): Int =
  if x < lo then lo else if x > hi then hi else x

// the clause is over the integers: x + 1 there is not an Int sum
// requires: x < 2147483647
// ensures: result == x + 1
def inc(x: Int): Int = x + 1

// wrong on one input in a hundred thousand, which generated tests do not find
// requires: 0 <= x && x <= 100000
// ensures: result > x
def rare(x: Int): Int = {
  if (x + x + x == 37035) x - 1 else x + 1
}

// requires: x > 5 && x < 3
// ensures: result == 77
def never(x: Int): Int = x

// ensures: result >= 0
def text(s: String): Int = s.length

// requires: x > 0
// ensures: result > 0
def guarded(x: Int): Int = {
  require(x < 10)
  x
}

object M {
  // requires: -1000 <= x && x <= 1000
  // ensures: result == x * x && result >= 0
  def sq(x: Int): Int = {
    x * x
  }

  // requires: -100 <= x && x <= 100
  // ensures: result >= 1
  def useSq(x: Int): Int = {
    val y = sq(x)
    y + 1
  }

  def twice(x: Int): Int = x + x

  // twice has no contract, so it must be safe for every input, and it is not
  // requires: 0 <= x && x <= 10
  // ensures: result >= 0
  def useTwice(x: Int): Int = {
    twice(x)
  }

  // requires: n >= 0
  // ensures: result >= 1
  def fact(n: BigInt): BigInt = {
    if (n == 0) BigInt(1) else n * fact(n - 1)
  }

  // never returns for n > 0
  // ensures: result == 0
  def spin(n: BigInt): BigInt = {
    if (n == 0) BigInt(0) else spin(n + 1)
  }

  // wrong at n == 4; a BigInt input cannot be run by the tester
  // requires: n >= 0
  // ensures: 2 * result != 14
  def seven(n: BigInt): BigInt = n + 3

  // ensures: result * b <= a || b <= 0 || a < 0
  def quot(a: BigInt, b: BigInt): BigInt = a / b

  // requires: 0 <= n && n <= 10
  // ensures: result >= 0
  def loop(n: BigInt): BigInt = {
    var i = BigInt(0)
    var s = BigInt(0)
    while (i < n) {
      s = s + 2
      i = i + 1
    }
    s
  }
}
"""

POSITIVE = ("tool_proved", "paths_proved", "bounded_proof", "bounded_no_violation", "tested_no_violation")


@unittest.skipUnless(stainless.BACKEND.detect(), "Stainless is not installed")
class StainlessTool(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dir = tempfile.TemporaryDirectory()
        Path(cls.dir.name, "u.scala").write_text(SOURCE)
        start = time.time()
        cls.report = project.check_file(cls.dir.name, "u.scala", fresh=True, backend="stainless")
        cls.seconds = time.time() - start
        cls.f = {x["name"]: x for x in cls.report["functions"]}

    @classmethod
    def tearDownClass(cls):
        cls.dir.cleanup()

    def proved(self, name):
        f = self.f[name]
        self.assertEqual(f["status"], "tool_proved", (name, f.get("reason"), f.get("backend")))
        self.assertEqual(f["backend"]["tool"], "stainless")
        self.assertEqual(f["backend"]["method"], "deductive")
        return f

    def open(self, name, *words):
        f = self.f[name]
        self.assertNotEqual(f["status"], "tool_proved", (name, f.get("reason")))
        self.assertEqual(f["backend"]["tool"], "stainless", name)
        self.assertEqual(f["backend"]["status"], "inconclusive", name)
        for w in words:
            self.assertIn(w, f["backend"]["reason"], name)
        return f

    def test_no_engine_fault_and_time(self):
        self.assertIsNone(self.report.get("backend_error"))
        self.assertLess(self.seconds, 600)     # a hang, not the load of the machine

    def test_correct_functions_are_proved(self):
        f = self.proved("clamp")
        self.assertIn("termination included", f["reason"])
        self.proved("fact")                     # recursion: the measure is inferred and checked

    def test_clause_arithmetic_is_mathematical(self):
        f = self.proved("inc")
        t = f["backend"]["translated_contract"]
        self.assertEqual(t["requires"], ["((x.toLong < (2147483647L)))"])
        self.assertEqual(t["ensures"], ["((apRes.toLong == (x.toLong + (1L))))"])

    def test_counterexample_is_run_on_the_real_function(self):
        f = self.f["rare"]
        self.assertEqual(f["status"], "counterexample_confirmed", (f.get("reason"), f.get("backend")))
        self.assertEqual(f["found_by"], "stainless")
        x = f["universal"]["failures"][0]["inputs"]["x"]
        self.assertEqual(x, 12345)
        self.assertTrue(0 <= x <= 100000 and x + x + x == 37035 and not x - 1 > x)

    def test_counterexample_that_cannot_be_run_stays_potential(self):
        f = self.f["seven"]
        self.assertEqual(f["status"], "potential_counterexample", (f.get("reason"), f.get("backend")))
        n = f["backend"]["failures"][0]["inputs"]["n"]
        self.assertTrue(n >= 0 and 2 * (n + 3) == 14)
        f = self.f["quot"]
        self.assertEqual(f["status"], "potential_counterexample")
        self.assertIn("division by zero", f["backend"]["failures"][0]["what"])
        self.assertEqual(f["backend"]["failures"][0]["inputs"]["b"], 0)

    def test_contradictory_requires_is_not_a_proof(self):
        f = self.open("never", "no input meets them")
        self.assertNotIn(f["status"], POSITIVE)

    def test_function_that_never_returns_is_not_proved(self):
        self.open("spin", "termination")

    def test_called_functions(self):
        f = self.proved("useSq")
        self.assertIn("sq with the contract written above it", f["reason"])
        self.proved("sq")
        self.open("useTwice", "Addition overflow of twice", "checked on its own")

    def test_loop_without_invariant_is_open(self):
        self.open("loop")

    def test_what_cannot_be_stated_is_not_asked(self):
        for name in ("text", "guarded"):        # a String parameter; a require the tool would assume
            f = self.f[name]
            self.assertNotEqual((f.get("backend") or {}).get("tool"), "stainless", name)
            self.assertNotEqual(f["status"], "tool_proved", name)
        self.assertIsNone(stainless.BACKEND.check(SOURCE, "scala", "guarded", {"requires": ["x > 0"]}, {}))
        self.assertIsNone(stainless.BACKEND.check(SOURCE, "scala", "inc", {"ensures": ["len(x) == 0"]}, {}))


class Translation(unittest.TestCase):
    """What is written for Stainless, without running it."""

    def clause(self, text, env, ret=None):
        return stainless.Clause(env, ret).clause(text)

    def test_long_where_exact_and_bigint_otherwise(self):
        i, l = stainless.TYPES["Int"], stainless.TYPES["Long"]
        self.assertEqual(self.clause("x + y > 0", {"x": i, "y": i}), "(((x.toLong + y.toLong) > (0L)))")
        # a sum of two Longs may leave 64 bits: it is written over BigInt
        self.assertEqual(self.clause("x + y > 0", {"x": l, "y": l}), '(((BigInt(x) + BigInt(y)) > BigInt("0")))')
        # 2^31 * 2^31 * 2^31 leaves 64 bits
        self.assertIn("BigInt(x) * BigInt(x)", self.clause("x * x * x > 0", {"x": i}))
        self.assertIn("x.toLong * x.toLong", self.clause("x * x >= 0", {"x": i}))
        with self.assertRaises(stainless.No):
            self.clause("x // y == 0", {"x": i, "y": i})
        with self.assertRaises(stainless.No):
            self.clause("len(x) == 0", {"x": i})

    def test_body_is_copied_byte_for_byte(self):
        made = stainless.generate(SOURCE, "useSq", {"requires": ["-100 <= x && x <= 100"], "ensures": ["result >= 1"]})
        self.assertEqual(made["functions"], ["sq", "useSq"])
        for body in ("{\n    x * x\n  }", "{\n    val y = sq(x)\n    y + 1\n  }"):
            self.assertIn(body, made["program"])
        self.assertNotIn("import", made["program"])
        self.assertNotIn("twice", made["program"])

    def test_uncertain_body_end_is_refused(self):
        for src in ("def f(x: Int): Int = x\n  + 1\n", "def f(x: Int): Int = if (x > 0) x\nelse 0\n",
                    "@inline def f(x: Int): Int = x\n", "def f(x: Int): Int = { assume(x > 0); x }\n",
                    "def f[T](x: Int): Int = x\n", "def f(x: Int): Int = x; def g(x: Int): Int = x\n"):
            with self.assertRaises(stainless.No, msg=src):
                stainless.generate(src, "f", {"ensures": ["result == x"]})


if __name__ == "__main__":
    unittest.main()
