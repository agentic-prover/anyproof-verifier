"""Kotlin is tested against its contracts, not proved. Each tested function is one kotlinc run
(about 10 to 15 seconds), so the file below holds four runnable functions and is checked once."""
import shutil
import unittest

KT_FILE = r'''package demo

import kotlin.math.max

// requires: lo <= hi
// ensures: result >= lo && result <= hi
// ensures: (x >= lo && x <= hi) ==> result == x
fun clamp(x: Int, lo: Int, hi: Int): Int {
    return if (x < lo) lo else if (x > hi) hi else x
}

// requires: len(xs) > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
fun maxOf(xs: List<Int>): Int = xs.fold(xs[0]) { a, b -> max(a, b) }

// requires: len(xs) > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
fun maxWrong(xs: List<Int>): Int {
    var m = 0
    for (v in xs) if (v > m) m = v
    return m
}

// requires: i >= 0 && i <= len(xs)
// ensures: result == xs[i]
fun pick(xs: IntArray, i: Int): Int {
    return xs[i]
}

// ensures: result > 0
fun <T> generic(x: T): Int = 1

// ensures: result > 0
fun Int.extension(): Int = 1
'''

KT_OUTSIDE = '''import java.io.File

// ensures: result >= 0
fun reads(path: String): Int = File(path).readText().length
'''


def functions(text):
    from ap.engine import project
    report = project.traced_report(text, "kotlin", project.source_specs(text, "kotlin"), 4000)
    return {f["name"]: f for f in report["functions"]}


@unittest.skipUnless(shutil.which("kotlinc") and shutil.which("java"), "kotlinc is not installed")
class Kotlin(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = functions(KT_FILE)

    def test_statuses(self):
        self.assertEqual({n: f["status"] for n, f in self.got.items()}, {
            "clamp": "tested_no_violation", "maxOf": "tested_no_violation",
            "maxWrong": "counterexample_confirmed", "pick": "counterexample_confirmed",
            "generic": "unsupported", "extension": "unsupported"})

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
        fail = self.got["pick"]["universal"]["failures"][0]
        self.assertEqual(fail["inputs"]["i"], len(fail["inputs"]["xs"]))    # allowed by requires, outside the array
        self.assertIsNone(fail["clause"])
        self.assertIn("IndexOutOfBoundsException", fail["outcome"])

    def test_generic_and_extension_functions_are_not_run(self):
        self.assertIn("Not tested either", self.got["generic"]["reason"])
        self.assertIn("type parameter", self.got["generic"]["reason"])
        self.assertIn("extension function", self.got["extension"]["reason"])

    def test_nothing_that_reaches_outside_is_run(self):
        got = functions(KT_OUTSIDE)
        self.assertEqual(got["reads"]["status"], "unsupported")
        self.assertIn("not run on generated inputs", got["reads"]["reason"])


if __name__ == "__main__":
    unittest.main()
