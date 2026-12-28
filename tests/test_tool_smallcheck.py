"""SmallCheck as a chosen method for Haskell: what was enumerated is said exactly, and it is a test."""
import sys
import unittest
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[1]), str(Path(__file__).resolve().parent)]
import test_tool_hedgehog_hs as base
from ap.engine.toolplugins import smallcheck

BOOLS = '''-- ensures: result == (a != b)
xor :: Bool -> Bool -> Bool
xor a b = a /= b

-- requires: a
-- ensures: result == b
imp :: Bool -> Bool -> Bool
imp a b = not a || b
'''
LISTS = '''-- ensures: result == len(xs)
f :: [Int] -> Int
f xs = length xs

-- ensures: result == len(s)
g :: String -> Int
g s = length s

-- ensures: result != %s
h :: [Int] -> [Int]
h xs = xs
'''


def lists(d):
    """How many lists of integers depth d has, by the definition in smallcheck.py's text."""
    return 0 if d < 1 else 1 + (2 * (d - 1) + 1) * lists(d - 1)


def strings(d):
    return 0 if d < 1 else 1 + d * strings(d - 1)


@unittest.skipUnless(smallcheck.BACKEND.detect(), "SmallCheck is not installed")
class TestSmallCheck(base.Shared, unittest.TestCase):
    tool = smallcheck.BACKEND
    BREAK = (("  st <- ApD.new nEns\n", "  st <- ApD.new nEns\n  _ <- ioError (userError \"broken\")\n"),
             ("throwIO (Failing row)", "return True"), ("run _ most", "run does not compile"))

    def test_what_was_enumerated(self):
        got = self.ask("f", LISTS % "[]", cases=3000)
        self.assertEqual((got["depth"], got["enumerated"]), (5, lists(5)))          # depth 6 has more than 3000
        self.assertGreater(lists(6), 3000)
        self.assertIn("at most 4 elements", got["reason"])
        self.assertIn("nothing about any other input", got["reason"])
        got = self.ask("g", LISTS % "[]", cases=3000)
        self.assertEqual((got["depth"], got["enumerated"]), (6, strings(6)))
        got = self.ask("decl", cases=50)
        d = got["depth"]
        self.assertEqual(got["enumerated"], 2 * d + 1)
        self.assertIn("every integer from -%d to %d" % (d, d), got["reason"])

    def test_the_corners_of_the_enumeration(self):
        # depth 5 is complete with 3000 cases: a failure on any one of its members must be found
        for values in ([-4], [4, 3, 2, 1], [-4, 3, -2, -1], [0, 0, 0, 0]):
            source = (LISTS % "x").replace("result != x", "len(result) != %d || %s" % (
                len(values), " || ".join("result[%d] != %s" % x for x in enumerate(values))))
            got = self.ask("h", source, cases=3000)
            self.assertEqual(got["status"], "potential_counterexample", (values, got))
            self.assertEqual(got["failures"][0]["inputs"], {"xs": values})

    def test_the_whole_input_space(self):
        got = self.ask("xor", BOOLS)
        self.assertEqual((got["status"], got["executions"], got["whole_input_space"]), ("tested_no_violation", 4, True))
        self.assertIn("every possible input", got["reason"])
        got = self.ask("imp", BOOLS)
        self.assertEqual((got["executions"], got["enumerated"]), (2, 4))
        self.assertFalse(self.ask("biggest")["whole_input_space"])


if __name__ == "__main__":
    unittest.main()
