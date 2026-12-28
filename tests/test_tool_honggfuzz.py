"""honggfuzz as a chosen method: a test of the real function, never called a proof."""
import unittest

from ap.engine.toolplugins import honggfuzz
from tests.test_tool_aflpp import Cases


@unittest.skipUnless(honggfuzz.BACKEND.detect(), "honggfuzz was not found")
class HonggfuzzChosen(Cases, unittest.TestCase):
    TOOL = honggfuzz.BACKEND


if __name__ == "__main__":
    unittest.main()
