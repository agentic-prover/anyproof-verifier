"""LeanCheck as a chosen method for Haskell: what was enumerated is said exactly, and it is a test."""
import sys
import unittest
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[1]), str(Path(__file__).resolve().parent)]
import test_tool_hedgehog_hs as base
from ap.engine.toolplugins import leancheck
from test_tool_smallcheck import BOOLS, LISTS


def lists(size):
    """How many lists of integers have exactly this size: an element of size k adds k + 1."""
    count = [1]
    for n in range(1, size + 1):
        count.append(sum(count[n - k] for k in range(1, n + 1)))
    return count[size]


@unittest.skipUnless(leancheck.BACKEND.detect(), "LeanCheck is not installed")
class TestLeanCheck(base.Shared, unittest.TestCase):
    tool = leancheck.BACKEND
    BREAK = (("  st <- ApD.new nEns\n", "  st <- ApD.new nEns\n  _ <- ioError (userError \"broken\")\n"),
             ("return (Bad row); _", "each seconds xs; _"), ("run _ most", "run does not compile"))

    def test_what_was_enumerated(self):
        got = self.ask("f", LISTS % "[]", cases=3000)
        size = got["size"]
        self.assertEqual(got["enumerated"], sum(lists(n) for n in range(size + 1)))
        self.assertGreater(got["enumerated"] + lists(size + 1), 3000)
        self.assertIn("nothing about any other input", got["reason"])
        got = self.ask("decl", cases=50)
        self.assertEqual((got["size"], got["enumerated"]), (49, 50))
        self.assertIn("every integer from -24 to 25", got["reason"])

    def test_the_corners_of_the_enumeration(self):
        # sizes up to 11 are complete with 3000 cases: a failure on any one member must be found
        for values in ([5], [-5], [1, 1, -1, 1], [0] * 11):
            source = (LISTS % "x").replace("result != x", "len(result) != %d || %s" % (
                len(values), " || ".join("result[%d] != %s" % x for x in enumerate(values))))
            got = self.ask("h", source, cases=3000)
            self.assertEqual(got["status"], "potential_counterexample", (values, got))
            self.assertEqual(got["failures"][0]["inputs"], {"xs": values})

    def test_a_call_too_large_to_run_is_named_and_not_counted(self):
        source = "-- requires: n >= 0\n-- ensures: 2 * result == n * (n + 1)\nf :: Int -> Integer\nf n = go 0 0 where\n  go i s = if i >= n then s else let j = i + 1; t = s + toInteger j in t `seq` go j t\n"
        got = self.ask("f", source)
        self.assertEqual(got["status"], "tested_no_violation", got)
        self.assertIn("larger values are not part of this result: the call did not finish in 5 seconds", got["reason"])
        self.assertEqual(got["enumerated"], got["generated"])
        # a failure in the enumeration is still one
        self.assertEqual(self.ask("f", source.replace("2 * result ==", "3 * result ==")) ["failures"][0]["inputs"], {"n": 1})

    def test_the_whole_input_space(self):
        got = self.ask("xor", BOOLS)
        self.assertEqual((got["status"], got["executions"], got["whole_input_space"]), ("tested_no_violation", 4, True))
        self.assertIn("every possible input", got["reason"])
        got = self.ask("imp", BOOLS)
        self.assertEqual((got["executions"], got["enumerated"]), (2, 4))
        self.assertFalse(self.ask("biggest")["whole_input_space"])


if __name__ == "__main__":
    unittest.main()
