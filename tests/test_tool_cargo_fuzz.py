"""cargo-fuzz as a chosen method for Rust: a test, never a proof, and never a pass for something not evaluated."""
import unittest

from ap.engine.toolplugins import cargo_fuzz
from test_tool_proptest import RustTestTool


@unittest.skipUnless(cargo_fuzz.BACKEND.detect(), "cargo-fuzz is not installed")
class CargoFuzzTool(RustTestTool, unittest.TestCase):
    LONG = {"examples": 100000, "seconds": 8}
    BACKEND = cargo_fuzz.BACKEND
    SECONDS = {"examples": 5000, "seconds": 4}

    def test_coverage_leads_to_a_constant_that_is_not_in_the_file(self):
        source = "// ensures: result == 1\nfn f(s: &str, a: i32) -> i32 { if a == 123 * 457 { 2 } else { 1 } }\n"
        # libFuzzer does not repeat itself exactly, even with a fixed seed: 18 of 20 runs found such a constant
        for _ in range(3):
            got = self.ask("f", [], ["result == 1"], source=source, examples=100000, seconds=8)
            if got["status"] != "tested_no_violation":
                break
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertEqual(got["failures"][0]["inputs"]["a"], 123 * 457)


if __name__ == "__main__":
    unittest.main()
