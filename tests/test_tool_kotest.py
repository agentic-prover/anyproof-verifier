"""Kotest as a chosen method for Kotlin: a test, never a proof, and never a pass for something not evaluated."""
import unittest
from concurrent.futures import ThreadPoolExecutor

from ap.engine.langplugins import kotlin as plug
from ap.engine.toolplugins import kotest

ONE = "fun f(n: Int): Int { return if (%s) 7 else 0 }\n"
LIST = "fun f(xs: List<Int>): Int { return if (%s) 7 else 0 }\n"
HALF = "fun f(n: Int): Int { return n / 2 }\n"
# name: (source, requires, ensures, status)
CASES = {
    "right": (HALF, ["n >= 0"], ["result == n // 2"], "tested_no_violation"),
    "floor": (HALF, [], ["result == n // 2"], "potential_counterexample"),
    "remainder": ("fun f(n: Long, m: Long): Long { return n % m }\n", ["m > 0"], ["result == n % m"], "potential_counterexample"),
    "wrap": ("fun f(n: Int): Int { return n + 1 }\n", [], ["result > n"], "potential_counterexample"),
    "narrow": ("fun f(n: Long): Int { return n.toInt() }\n", [], ["result == n"], "potential_counterexample"),
    "zero": (ONE % "n == 0", [], ["result == 0"], "potential_counterexample"),
    "one": (ONE % "n == 1", [], ["result == 0"], "potential_counterexample"),
    "odd": (ONE % "n == -3", [], ["result == 0"], "potential_counterexample"),
    "even": (ONE % "n == -2", [], ["result == 0"], "potential_counterexample"),
    "large": (ONE % "n > 2000000000", [], ["result == 0"], "potential_counterexample"),
    "negative": (ONE % "n < -2000000000", [], ["result == 0"], "potential_counterexample"),
    "empty": (LIST % "xs.isEmpty()", [], ["result == 0"], "potential_counterexample"),
    "single": (LIST % "xs.size == 1", [], ["result == 0"], "potential_counterexample"),
    "ten": (LIST % "xs.size >= 10", [], ["result == 0"], "potential_counterexample"),
    "vacuous": (HALF, ["n > 3 && n < 2"], ["result == 99"], "inconclusive"),
    "partial": ("fun f(xs: List<Int>): Int { return 1 }\n", [], ["xs[0] == xs[0]"], "inconclusive"),
    "names": ("fun <T> Sequence<T>.all(p: (T) -> Boolean): Boolean { return true }\n" + LIST % "false", [],
              ["forall(k, 0, len(xs), xs[k] == 7)"], "inconclusive"),
    "harness": ("private fun reset() { apFail = null }\n" + HALF, [], ["result == 3"], "inconclusive"),
    "unsigned": ("fun f(n: Int): UInt { return 1u }\n", [], ["result == 1"], "inconclusive"),
}


@unittest.skipUnless(kotest.BACKEND.detect(), "Kotest, java or kotlinc is not installed")
class TestKotest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        def one(case):
            text, requires, ensures, _ = case
            return kotest.BACKEND.check(text, "kotlin", "f", {"requires": requires, "ensures": ensures}, {"examples": 300, "seconds": 8})
        cls.names = PICKED
        with ThreadPoolExecutor(2) as pool:
            cls.got = dict(zip(cls.names, pool.map(one, [CASES[n] for n in cls.names])))

    def test_every_case_has_its_status(self):
        for name in self.names:
            with self.subTest(name):
                self.assertEqual(self.got[name]["status"], CASES[name][3], self.got[name])

    def test_a_pass_says_what_was_generated(self):
        got = self.got["right"]
        self.assertGreaterEqual(got["examples"], 300)
        self.assertIn("tested only", got["reason"])
        self.assertIn("at most 12", got["reason"])
        self.assertIn("Not a proof", got["reason"])

    def test_a_failure_has_an_input(self):
        n = self.got["floor"]["failures"][0]["inputs"]["n"]
        self.assertTrue(n < 0 and n % 2 == 1, n)

    def test_a_clause_that_is_not_understood_is_refused(self):
        self.assertIsNone(kotest.BACKEND.check(HALF, "kotlin", "f", {"requires": [], "ensures": ["foo(result)"]}, {}))
        self.assertIsNone(kotest.BACKEND.check(HALF, "kotlin", "f", {"requires": [], "ensures": ["result == 1"], "raises": ["n < 0"]}, {}))


class TestNames(unittest.TestCase):
    """What needs no Kotlin compiler."""

    def test_names_the_harness_uses(self):
        used = "xs.asSequence().all { it > 0 } ; maxOf(1, 2)"
        for text in ("fun <T> Sequence<T>.all(p: (T) -> Boolean) = true", "fun maxOf(a: Int, b: Int) = 0", "val it = 3",
                     "fun <T> maxOf(a: T, b: T): T = a", "fun f(n: Int) = n\nfun (List<Int>).all(p: (Int) -> Boolean) = true",
                     "fun Sequence<Int>.\n  all(p: (Int) -> Boolean) = true"):
            self.assertTrue(plug.taken(text, used), text)
        for text in ("fun f(n: Int): Int { val all = 3; return all }", "// fun all()\nfun g(a: Int) = a",
                     "fun all(a: Int) = a", "fun asSequence(xs: List<Int>): Int = xs.size"):
            self.assertIsNone(plug.taken(text, used), text)


# every compiler run takes several seconds: the cases of one kind that differ only in the number are run by hand
PICKED = ["right", "floor", "ten", "vacuous", "partial", "names", "harness", "unsigned"]

if __name__ == "__main__":
    PICKED = list(CASES)
    unittest.main()
