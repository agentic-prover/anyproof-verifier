"""swift-property-based as a chosen method for Swift: a test, never a proof, and never a pass for something not evaluated."""
import unittest

from ap.engine.toolplugins import swift_property_based as tool

ONE = "func f(_ n: Int) -> Int { if %s { return 7 }; return 0 }\n"
LIST = "func f(_ xs: [Int]) -> Int { if %s { return 7 }; return 0 }\n"
HALF = "func f(_ n: Int) -> Int { return n / 2 }\n"
SAME = "func f(_ n: Int) -> Int { return n }\n"
ZERO, BAD, OPEN, GOOD = ["result == 0"], "potential_counterexample", "inconclusive", "tested_no_violation"
CASES = {
    "right": (HALF, ["n >= 0"], ["result == n // 2"], GOOD),
    "floor": (HALF, [], ["result == n // 2"], BAD),
    "remainder": ("func f(n: Int, by m: Int) -> Int { return n % m }\n", ["m > 0"], ["result == n % m"], BAD),
    "sorted": ("func f(_ xs: [Int]) -> [Int] { return xs.sorted() }\n", [],
               ["len(result) == len(xs)", "forall(k, 0, len(xs) - 1, result[k] <= result[k + 1])"], GOOD),
    "zero": (ONE % "n == 0", [], ZERO, BAD), "one": (ONE % "n == 1", [], ZERO, BAD),
    "odd": (ONE % "n == -3", [], ZERO, BAD), "even": (ONE % "n == -4", [], ZERO, BAD),
    "large": (ONE % "n > 4000000000000000000", [], ZERO, BAD), "negative": (ONE % "n < -4000000000000000000", [], ZERO, BAD),
    "empty": (LIST % "xs.isEmpty", [], ZERO, BAD), "single": (LIST % "xs.count == 1", [], ZERO, BAD),
    "ten": (LIST % "xs.count >= 10", [], ZERO, BAD),
    "trap": ("func f(_ n: Int) -> Int { return n + 1 }\n", [], ["result > n"], BAD),
    "wrap": ("func f(_ n: Int) -> Int { return n &+ 1 }\n", [], ["result > n"], BAD),
    "narrow": ("func f(_ n: Int) -> Int { return Int(Int32(truncatingIfNeeded: n)) }\n", [], ["result == n"], BAD),
    "wide": ("func f(_ n: Int) -> Int { return n &+ 1 }\n", [], ["result == n + 1"], OPEN),
    "partial": ("func f(_ xs: [Int]) -> Int { return 1 }\n", [], ["xs[0] == xs[0]"], OPEN),
    "vacuous": (SAME, ["n > 3 && n < 2"], ["result == 99"], OPEN),
    "loop": ("func f(_ n: Int) -> Int { var k = n; while k == n { k = n }; return k }\n", [], ["result == 99"], OPEN),
    "recursion": ("func f(_ n: Int) -> Int { return n == 5 ? f(n) &+ 1 : n }\n", [], ["result == n"], BAD),
    "names": ("func write(_ a: Int32, _ b: Int, _ c: Int) -> Int { return 0 }\n" + SAME, [], ["result == n"], OPEN),
    "type": ("func f(_ n: Int) -> UInt8 { return UInt8(truncatingIfNeeded: n) }\n", [], ["result == n"], BAD),
    "comment": ("// requires: false\n" + SAME, [], ["result == n + 1"], BAD),
    "sum": ("func f(_ a: Int, _ b: Int) -> Int { return a &- b }\n", ["a >= 0 && a < 100", "b >= 0 && b < 100"], ["result == a + b"], BAD),
    "sum right": ("func f(_ a: Int, _ b: Int) -> Int { return a + b }\n", ["a >= 0 && a < 100", "b >= 0 && b < 100"], ["result == a + b"], GOOD),
}


@unittest.skipUnless(tool.BACKEND.detect(), "swift-property-based or swiftc is not installed")
class TestSwiftPropertyBased(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = {name: tool.BACKEND.check(text, "swift", "f", {"requires": requires, "ensures": ensures}, {})
                   for name, (text, requires, ensures, _) in CASES.items()}

    def test_every_case_has_its_status(self):
        for name, case in CASES.items():
            with self.subTest(name):
                self.assertEqual(self.got[name]["status"], case[3], self.got[name])

    def test_a_pass_says_what_was_generated(self):
        got = self.got["right"]
        self.assertGreaterEqual(got["examples"], 1000)
        for words in ("tested only", "at most 12", "Not a proof"):
            self.assertIn(words, got["reason"])

    def test_a_violated_clause_is_shrunk(self):
        self.assertEqual(self.got["single"]["failures"][0]["inputs"]["xs"].__len__(), 1)
        self.assertEqual(self.got["odd"]["failures"][0]["inputs"], {"n": -3})

    def test_what_the_plug_in_refuses_is_refused(self):
        for head in ("import Foundation\n", "extension Array { func allSatisfy(_ f: (Element) -> Bool) -> Bool { return true } }\n",
                     "var state = 0\n", "func == (a: Int, b: Int) -> Bool { return true }\n", "let ap_failed = 3\n"):
            self.assertIsNone(tool.BACKEND.check(head + SAME, "swift", "f", {"requires": [], "ensures": ["result == n"]}, {}), head)
        self.assertIsNone(tool.BACKEND.check(SAME, "swift", "f", {"requires": [], "ensures": ["foo(result)"]}, {}))


if __name__ == "__main__":
    unittest.main()
