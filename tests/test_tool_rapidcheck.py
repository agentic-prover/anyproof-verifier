"""RapidCheck as a chosen method: a test of the real function, never called a proof."""
import unittest

from ap.engine.toolplugins import rapidcheck
from tests.test_tool_aflpp import Cases


@unittest.skipUnless(rapidcheck.BACKEND.detect(), "RapidCheck was not found")
class RapidCheckChosen(Cases, unittest.TestCase):
    TOOL = rapidcheck.BACKEND


if __name__ == "__main__":
    unittest.main()
