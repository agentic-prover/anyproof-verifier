"""Swift is tested against its contracts, not proved: the plug-in ap/engine/langplugins/swift.py."""
import shutil
import unittest

from ap.engine import project

SWIFT_FILE = r"""// requires: lo <= hi
// ensures: result >= lo && result <= hi
// ensures: (x >= lo && x <= hi) ==> result == x
func clamp(_ x: Int, _ lo: Int, _ hi: Int) -> Int {
    return x < lo ? lo : (x > hi ? hi : x)
}

// requires: len(xs) > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
func maxOf(_ xs: [Int]) -> Int {
    var m = xs[0]
    for x in xs { if x > m { m = x } }
    return m
}

// requires: len(xs) > 0
// ensures: exists(k, 0, len(xs), xs[k] == result)
func maxWrong(_ xs: [Int]) -> Int {
    var m = 0
    for x in xs { if x > m { m = x } }
    return m
}

// requires: i >= 0
// ensures: result == xs[i]
func pick(_ xs: [Int], at i: Int) -> Int {
    return xs[i]
}

// requires: abs(a) < 1000000 && abs(b) < 1000000
// ensures: result == b - a
func take(_ a: Int, from b: Int) -> Int {
    return b - a
}

// ensures: result == x
func same<T>(_ x: T) -> T {
    return x
}
"""

SWIFT_OUTSIDE = r"""import Foundation

// ensures: result >= 0
func entries(_ path: String) -> Int {
    return (try? FileManager.default.contentsOfDirectory(atPath: path).count) ?? 0
}
"""


@unittest.skipUnless(shutil.which("swiftc"), "swiftc is not installed")
class SwiftIsTested(unittest.TestCase):
    got = None

    @classmethod
    def setUpClass(cls):
        # one report for the whole class: every tested function is a separate compile
        cls.got = cls.functions(SWIFT_FILE)

    @staticmethod
    def functions(text):
        report = project.traced_report(text, "swift", project.source_specs(text, "swift"), 4000)
        return {f["name"]: f for f in report["functions"]}

    def test_statuses(self):
        self.assertEqual({n: f["status"] for n, f in self.got.items()}, {
            "clamp": "tested_no_violation", "maxOf": "tested_no_violation", "maxWrong": "counterexample_confirmed",
            "pick": "counterexample_confirmed", "take": "tested_no_violation", "same": "unsupported"})

    def test_a_pass_says_it_is_a_test(self):
        f = self.got["clamp"]
        self.assertIn("not a proof", f["reason"])
        self.assertGreater(f["universal"]["tested"]["ran"], 0)
        self.assertEqual(f["universal"]["tested"]["unread"], [])

    def test_quantified_clauses_are_evaluated(self):
        f = self.got["maxOf"]
        self.assertEqual(f["status"], "tested_no_violation")
        self.assertEqual(f["universal"]["tested"]["unread"], [])         # both clauses were printed and held

    def test_a_wrong_function_gives_an_input_that_breaks_the_clause(self):
        fail = self.got["maxWrong"]["universal"]["failures"][0]
        xs = fail["inputs"]["xs"]
        self.assertTrue(xs)                                  # the requires clause holds
        self.assertTrue(all(x < 0 for x in xs))              # only an all-negative list breaks it
        self.assertNotIn(max(max(xs), 0), xs)                # what the function returns is not an element
        self.assertIn("exists", fail["clause"])
        self.assertEqual(fail["outcome"], "returns 0")

    def test_a_trap_is_a_failure_on_the_input_that_caused_it(self):
        fail = self.got["pick"]["universal"]["failures"][0]
        xs, i = fail["inputs"]["xs"], fail["inputs"]["i"]
        self.assertGreaterEqual(i, 0)                        # the requires clause holds
        self.assertGreaterEqual(i, len(xs))                  # and the index is past the end
        self.assertIn("index out of range", fail["outcome"])
        self.assertIsNone(fail["clause"])                    # the function itself failed, not a clause

    def test_argument_labels(self):
        self.assertEqual(self.got["take"]["status"], "tested_no_violation")
        self.assertEqual(self.got["take"]["universal"]["tested"]["unread"], [])

    def test_a_generic_function_is_not_tested(self):
        f = self.got["same"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("Not tested either", f["reason"])

    def test_nothing_that_reaches_outside_is_run(self):
        f = self.functions(SWIFT_OUTSIDE)["entries"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("not run on generated inputs", f["reason"])


if __name__ == "__main__":
    unittest.main()
