"""quickcheck-rs as a chosen method for Rust: a test, never a proof, and never a pass for something not evaluated."""
import unittest

from ap.engine.toolplugins import quickcheck_rs
from test_tool_proptest import RustTestTool


@unittest.skipUnless(quickcheck_rs.BACKEND.detect(), "quickcheck-rs is not installed")
class QuickcheckRsTool(RustTestTool, unittest.TestCase):
    BACKEND = quickcheck_rs.BACKEND


if __name__ == "__main__":
    unittest.main()
