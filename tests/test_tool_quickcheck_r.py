"""quickcheck for R as a chosen method: a test, never a proof; a failure is confirmed by running the real function."""
import sys
import unittest
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[1]), str(Path(__file__).resolve().parent)]
import test_tool_hedgehog_r as base
from ap.engine.toolplugins import quickcheck_r


@unittest.skipUnless(quickcheck_r.BACKEND.detect(), "quickcheck for R is not installed")
class TestQuickCheckR(base.Shared, unittest.TestCase):
    tool = quickcheck_r.BACKEND

    def test_the_version_is_the_package_s(self):
        self.assertRegex(self.tool.detect(), r"^quickcheck \d+\.\d+\.\d+ with R \d+\.\d+\.\d+$")


if __name__ == "__main__":
    unittest.main()
