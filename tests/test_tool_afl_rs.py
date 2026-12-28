"""afl.rs as a chosen method for Rust: a test, never a proof, and never a pass for something not evaluated."""
import unittest

from ap.engine.toolplugins import afl_rs, proptest
from test_tool_proptest import ONE, RustTestTool


@unittest.skipUnless(afl_rs.BACKEND.detect(), "afl.rs is not installed")
class AflRsTool(RustTestTool, unittest.TestCase):
    LONG = {"examples": 100000, "seconds": 8}
    BACKEND = afl_rs.BACKEND
    SECONDS = {"examples": 5000, "seconds": 2}

    def test_coverage_leads_to_a_string_compared_byte_by_byte(self):
        source = ("// ensures: result == 1\nfn f(s: &str) -> i32 { let b = s.as_bytes(); if b.len() >= 4 && b[0] == b'F' && b[1] == b'U' "
                  "&& b[2] == b'Z' && b[3] == b'Y' { 2 } else { 1 } }\n")
        for _ in range(3):              # afl-fuzz does not repeat itself exactly, even with a fixed seed
            got = self.ask("f", [], ["result == 1"], source=source, **self.LONG)
            if got["status"] != "tested_no_violation":
                break
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertTrue(got["failures"][0]["inputs"]["s"].startswith("FUZY"))

    def test_a_call_that_does_not_return(self):
        each, proptest.EACH = proptest.EACH, 4
        try:
            super().test_a_call_that_does_not_return()
        finally:
            proptest.EACH = each

    def test_a_tool_that_breaks_is_not_a_pass(self):
        tool, script = afl_rs.TOOL, afl_rs.SCRIPT
        claim = ("max_wrong", ["len(xs) > 0"], ["exists(k, 0, len(xs), xs[k] == result)"])
        good = ("join", [], ["len(result) == len(s) + len(t)"])
        try:
            for change, args in ((("::afl::fuzz_nohook!(|v: ApGen| {", "std::process::exit(0); #[allow(unreachable_code)] ::afl::fuzz_nohook!(|v: ApGen| {"), good),
                                 (("== 3 { std::process::abort(); }", "== 3 { }"), claim)):
                afl_rs.TOOL = tool.replace(*change)
                self.assertNotEqual(tool, afl_rs.TOOL)
                self.assertNotEqual(self.ask(*args)["status"], "tested_no_violation", change)
            afl_rs.TOOL = tool
            for change in (("-i seeds -o out", "-i nothing -o out"), ("-- ./unit > fuzz.log", "-- /bin/true > fuzz.log")):
                afl_rs.SCRIPT = script.replace(*change)
                self.assertNotEqual(script, afl_rs.SCRIPT)
                got = self.ask(*good)
                self.assertEqual(got["status"], "inconclusive", (change, got["reason"]))
        finally:
            afl_rs.TOOL, afl_rs.SCRIPT = tool, script

    def test_the_crates_of_the_tool_are_not_reached(self):
        for body in ("unsafe { afl::ijon_max(1, 2) }; 1", "let g = arbitrary::Unstructured::new(&[]); 1"):
            self.assertIsNone(self.ask("f", [], ["result == 1"], source=ONE % body), body)
        self.assertIsNone(self.ask("f", [], ["result == 1"], source="use afl;\n" + ONE % "1"))


if __name__ == "__main__":
    unittest.main()
