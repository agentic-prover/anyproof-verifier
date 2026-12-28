"""Zig's built-in fuzzing as an AnyProof method: Zig functions tested against their written contract."""
import os
import tempfile
import unittest

from ap.engine import project
from ap.engine.toolplugins import zig_fuzz

SOURCE = r'''const std = @import("std");

/// requires: lo <= hi
/// ensures: result >= lo and result <= hi
pub fn clamp(x: i32, lo: i32, hi: i32) i32 {
    std.debug.assert(lo <= hi);
    return if (x < lo) lo else if (x > hi) hi else x;
}

/// ensures: len(result) == len(xs)
pub fn rev(xs: []i16, f: f64, b: bool, t: [3]u8) []i16 {
    if (b and f > 1 and t[0] == 77) return xs[0..0];
    std.mem.reverse(i16, xs);
    return xs;
}

/// ensures: result == len(s)
pub fn deep(s: []const u8) usize {
    if (s.len > 3) { if (s[0] == 'q') { if (s[1] == 'Z') { if (s[2] == '7') { return 99; } } } }
    return s.len;
}

/// ensures: result == n
pub fn magic(n: u64) u64 {
    return if (n == 1234567890123) 0 else n;
}

/// ensures: result == a + b
pub fn add(a: i32, b: i32) i32 {
    return a + b;
}

/// ensures: result == n
pub fn deeper(n: i32) i32 {
    return if (n > 100) 1 + deeper(n +% 1) else n;
}

/// ensures: result == 1
pub fn declined(x: i32) !i32 {
    if (x < 2000000000 or x > 0) return error.No;
    return 1;
}

/// requires: n > 5 and n < 5
/// ensures: result == n
pub fn nobody(n: i32) i32 {
    return n;
}

/// ensures: result == cube(n)
pub fn unknown(n: i32) i32 {
    return n;
}
'''
SPECS = project.source_specs(SOURCE, "zig")
CUT = SOURCE[:SOURCE.index("/// ensures: len(result)")]


def ask(name, **options):
    return zig_fuzz.BACKEND.check(SOURCE, "zig", name, SPECS[name], options)


@unittest.skipUnless(zig_fuzz.BACKEND.detect(), "zig 0.17 is not installed")
class ZigFuzzTest(unittest.TestCase):
    def failing(self, name):
        """The adapter reports a failure only after the plug-in's own harness showed it on that input alone."""
        got = ask(name)
        self.assertEqual(got["status"], "potential_counterexample", got)
        return got["failures"][0]["inputs"]

    def test_through_the_project(self):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "unit.zig"), "w", encoding="utf-8") as fh:
                fh.write(CUT + SOURCE[SOURCE.index("/// ensures: result == n\npub fn magic"):SOURCE.index("/// ensures: result == a + b")])
            got = {f["name"]: f for f in project.check_file(d, "unit.zig", fresh=True, backend="zig-fuzz")["functions"]}
        self.assertEqual(got["clamp"]["status"], "tested_no_violation", got["clamp"])
        self.assertEqual(got["clamp"]["backend"]["tool"], "zig-fuzz")
        self.assertIn("not a proof", got["clamp"]["reason"])
        self.assertEqual(got["magic"]["status"], "counterexample_confirmed", got["magic"])
        self.assertEqual(got["magic"]["backend"]["failures"][0]["inputs"], {"n": 1234567890123})

    def test_wrong_functions_are_found(self):
        self.assertEqual(self.failing("deep")["s"][:3], "qZ7")
        x = self.failing("add")
        self.assertFalse(-2 ** 31 <= x["a"] + x["b"] < 2 ** 31)
        x = self.failing("rev")
        self.assertTrue(x["xs"] and x["b"] and x["f"] > 1 and x["t"][0] == 77)

    def test_the_input_that_ends_the_process_is_found(self):
        self.assertGreater(self.failing("deeper")["n"], 100)

    def test_what_says_nothing_is_not_a_pass(self):
        self.assertEqual(ask("declined", runs=2000)["status"], "inconclusive")
        self.assertEqual(ask("nobody", runs=2000)["status"], "inconclusive")
        self.assertIsNone(ask("unknown"))

    def test_a_file_that_reaches_outside_or_answers_for_the_tool_is_refused(self):
        spec = {"requires": [], "ensures": ["result == n"]}
        body = "/// ensures: result == n\npub fn f(n: i32) i32 { %s return n; }\n"
        for text in ('const b = @import("builtin");\n' + body % "if (b.fuzz) return 1;", 'const r = @import("root");\n' + body % "_ = r;",
                     'const std = @import("std");\n' + body % "std.process.exit(0);", "var calls: u32 = 0;\n" + body % "calls += 1;",
                     body % "@setRuntimeSafety(false);", body % "" + "pub const ap_target = f;\n"):
            self.assertIsNone(zig_fuzz.BACKEND.check(text, "zig", "f", spec, {}), text)

    def test_a_tool_that_breaks_is_not_a_pass(self):
        unit, build = zig_fuzz.UNIT, zig_fuzz.BUILD
        try:
            for name, old, new in (("UNIT", "    try std.testing.fuzz({}, one, .{});", "    _ = &one;"), ("UNIT", "    rows += 1;", "    std.process.abort();"),
                                   # without LLVM no coverage counter is written, and the fuzzer is blind
                                   ("BUILD", ".use_llvm = true, ", ""), ("BUILD", "const t = ", "does not compile ")):
                source = {"UNIT": unit, "BUILD": build}[name]
                self.assertIn(old, source)
                setattr(zig_fuzz, name, source.replace(old, new))
                self.assertEqual(ask("clamp", runs=2000)["status"], "inconclusive", new)
                zig_fuzz.UNIT, zig_fuzz.BUILD = unit, build
        finally:
            zig_fuzz.UNIT, zig_fuzz.BUILD = unit, build


if __name__ == "__main__":
    unittest.main()
