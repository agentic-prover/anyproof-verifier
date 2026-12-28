"""FuzzTest as a chosen method: a test of the real function, never called a proof."""
import unittest

from ap.engine.toolplugins import fuzztest
from tests.test_tool_aflpp import TRICKS, Cases


@unittest.skipUnless(fuzztest.BACKEND.detect(), "FuzzTest was not found")
class FuzzTestChosen(Cases, unittest.TestCase):
    TOOL, SEARCH, FAST = fuzztest.BACKEND, 3, {"seconds": 1}
    ENDS = Cases.ENDS[:1]
    TRICKS = [t for t in TRICKS if t not in ("#define abort() (void)0", "#define main other")]     # each costs a build


if __name__ == "__main__":
    unittest.main()
