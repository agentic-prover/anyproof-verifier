"""falsify as a chosen method for Haskell: a test, never a proof; a failure is confirmed by running the real function."""
import sys
import unittest
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[1]), str(Path(__file__).resolve().parent)]
import test_tool_hedgehog_hs as base
from ap.engine.toolplugins import falsify


@unittest.skipUnless(falsify.BACKEND.detect(), "falsify is not installed")
class TestFalsify(base.Shared, unittest.TestCase):
    tool = falsify.BACKEND
    BREAK = (("  st <- ApD.new nEns\n", "  st <- ApD.new nEns\n  _ <- ioError (userError \"broken\")\n"),
             ("P.testFailed row", "(row `seq` return ())"), ("run seed wanted", "run does not compile"))

    def test_the_number_of_inputs(self):
        got = self.ask("biggest")
        self.assertEqual(got["executions"], 1000)
        self.assertIn("1000 generated inputs", got["reason"])
        self.assertEqual(got, self.ask("biggest"))          # the seed is fixed


if __name__ == "__main__":
    unittest.main()
