"""Zig is tested against its contracts (there is no proof method for it), and says so."""
import unittest

ZIG = r"""const std = @import("std");
const assert = std.debug.assert;

/// requires: lo <= hi
/// ensures: result >= lo and result <= hi
/// ensures: (x >= lo && x <= hi) ==> result == x
pub fn clamp(x: i32, lo: i32, hi: i32) i32 {
    assert(lo <= hi);
    return @max(lo, @min(hi, x));
}

// requires: xs.len > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
fn maxOf(xs: []const i64) i64 {
    var m = xs[0];
    for (xs[1..]) |x| m = @max(m, x);
    return m;
}

// requires: len(xs) > 0
// ensures: exists(k, 0, len(xs), xs[k] == result)
fn maxWrong(xs: []const i32) i32 {
    var m: i32 = 0;
    for (xs) |x| m = @max(m, x);
    return m;
}

// ensures: result == xs[i]
fn at(xs: []const i32, i: usize) i32 {
    return xs[i];
}

// ensures: result == a + b
fn addWraps(a: i32, b: i32) i32 {
    return a +% b;
}

// ensures: result == a + b
fn addPanics(a: u8, b: u8) u8 {
    return a + b;
}

// ensures: result == a + b
fn addWide(a: i128, b: i128) i128 {
    return a +% b;
}

// ensures: forall(k, 0, len(xs), xs[k] == old(xs)[k] + 1)
// ensures: result == len(xs)
fn bumpAll(xs: []i64) usize {
    for (xs) |*x| x.* += 1;
    return xs.len;
}

// ensures: result != null ==> s[result] == c and result < s.len
// ensures: result == null ==> forall(k, 0, len(s), s[k] != c)
fn find(s: []const u8, c: u8) ?usize {
    for (s, 0..) |x, i| if (x == c) return i;
    return null;
}

// ensures: result == exists(k, 0, len(s), s[k] >= '0' && s[k] <= '9')
fn hasDigit(s: []const u8) bool {
    for (s) |c| if (std.ascii.isDigit(c)) return true;
    return false;
}

// ensures: result * b <= a
fn divide(a: i32, b: i32) error{DivisionByZero}!i32 {
    if (b == 0) return error.DivisionByZero;
    return @divFloor(a, b);
}

// ensures: result >= 1
fn declines(n: i32) i32 {
    if (n < 1) @panic("invalid argument: n must be positive");
    return n;
}

// ensures: result >= 1
fn stops(n: i32) i32 {
    if (n < 1) @panic("n is too small");
    return n;
}

// ensures: result >= 0
fn deep(n: u32) u64 {
    return 1 + deep(n / 2);
}

// ensures: result == xs[0] + xs[1] + xs[2]
fn sum3(xs: [3]i16) i32 {
    var s: i32 = 0;
    for (xs) |x| s += x;
    return s;
}

// ensures: result == 2 * f
fn twice(f: f64) f64 {
    return f + f;
}

// ensures: xs[len(xs)] == 0
fn pastEnd(xs: []const i32) i32 {
    return @intCast(xs.len);
}

// ensures: result == n
fn forever(n: i32) i32 {
    var i: i32 = 0;
    while (true) i = if (i > 5) 0 else i + 1;
    return n;
}

// ensures: result == x
fn generic(comptime T: type, x: T) T {
    return x;
}

// ensures: result == 0
fn pointer(p: *i32, q: ?i32, r: anytype) i32 {
    _ = .{ p, q, r };
    return 0;
}

// ensures: result == 0
fn allocates(gpa: std.mem.Allocator, n: usize) usize {
    _ = .{ gpa, n };
    return 0;
}

const Point = struct {
    x: i32,

    // ensures: result == 1
    fn one() i32 {
        return 1;
    }
};

test "not compiled { into the program" {
    try std.testing.expect(clamp(1, 0, 2) == 1);
}
"""

OUTSIDE = {
    "std.fs": 'const std = @import("std");\n// ensures: result == n\nfn f(n: i32) i32 {\n    _ = std.fs.cwd();\n    return n;\n}\n',
    "@import": 'const other = @import("other.zig");\n// ensures: result == n\nfn f(n: i32) i32 {\n    return other.g(n);\n}\n',
    "container-level var": "var calls: i32 = 0;\n// ensures: result == n\nfn f(n: i32) i32 {\n    calls += 1;\n    return n;\n}\n",
    "container-level var,": "// ensures: result == n\nfn f(n: i32) i32 {\n    const S = struct {\n        var c: i32 = 0;\n    };\n"
                            "    S.c += 1;\n    return n;\n}\n",
    "std,": 'const std = @import("std");\nconst s = std;\n// ensures: result == n\nfn f(n: i32) i32 {\n    return n;\n}\n',
    "extern": "extern fn getpid() i32;\n// ensures: result == n\nfn f(n: i32) i32 {\n    return n + getpid();\n}\n",
    "asm": '// ensures: result == n\nfn f(n: i32) i32 {\n    asm volatile ("nop");\n    return n;\n}\n',
    "@setRuntimeSafety": "// ensures: result == n\nfn f(n: i32) i32 {\n    @setRuntimeSafety(false);\n    return n;\n}\n",
    "its own main": "// ensures: result == n\nfn f(n: i32) i32 {\n    return n;\n}\npub fn main() void {}\n",
    'written as @"': 'const std = @import("std");\n// ensures: result == n\nfn f(n: i32) i32 {\n    _ = std.@"fs";\n    return n;\n}\n',
}


def installed():
    from ap.engine.backends import find_tool
    return bool(find_tool("zig"))


def report(text):
    from ap.engine import project
    got = project.traced_report(text, "zig", project.source_specs(text, "zig"), 4000)
    return {f["name"]: f for f in got["functions"]}


class ZigReader(unittest.TestCase):

    def test_contracts_and_signatures(self):
        from ap.engine import project
        from ap.engine.langplugins.zig import LANGUAGE
        specs = project.source_specs(ZIG, "zig")
        self.assertEqual(specs["clamp"], {"requires": ["lo <= hi"], "ensures": [
            "result >= lo and result <= hi", "(x >= lo && x <= hi) ==> result == x"]})
        found = {f["name"]: f for f in LANGUAGE.functions(ZIG)}
        self.assertEqual(found["clamp"]["line"], 7)
        self.assertEqual(found["divide"]["ret"], "error{DivisionByZero}!i32")
        self.assertEqual([LANGUAGE.kind(t) for t in ("u7", "usize", "[]const u8", "[]u8", "[4]f64", "[]const []const u8")],
                         ["int", "int", "str", "list:int", "list:float", "list:str"])
        for t in ("i129", "u0", "?i32", "*i32", "[*]u8", "[:0]const u8", "[N]i32", "[][]i32", "Point", "f32"):
            self.assertIsNone(LANGUAGE.kind(t), t)

    def test_files_that_reach_outside_are_not_run(self):
        for what, text in OUTSIDE.items():
            f = report(text)["f"]
            self.assertEqual(f["status"], "unsupported", what)
            if installed():
                self.assertIn("not run on generated inputs", f["reason"], what)
                self.assertIn(what.strip(","), f["reason"])

    def test_words_in_comments_strings_and_tests_do_not_refuse(self):
        from ap.engine.langplugins.zig import gate
        self.assertIsNone(gate(ZIG))
        self.assertIsNone(gate('// var std.fs extern\nfn f() []const u8 {\n    var x: u8 = \'"\';\n    x += 1;\n    return "asm {";\n}\n'))


@unittest.skipUnless(installed(), "zig is not installed")
class ZigTested(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        import concurrent.futures
        from ap.engine import langtest, project
        # each function is compiled and run by its own processes: four at a time
        specs = project.source_specs(ZIG, "zig")
        lang = langtest.LANGUAGES["zig"]
        names = [f["name"] for f in lang.functions(ZIG)]
        from ap.engine import testing
        start = {"status": "unsupported", "reason": "there is no proof method for zig in this version"}
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            cls.got = dict(zip(names, pool.map(lambda n: testing.add(dict(start), ZIG, "zig", n, specs.get(n)), names)))

    def holds(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertIn("not a proof", f["reason"])
        self.assertEqual(f["tested"]["unread"], [])
        return f["tested"]["ran"]

    def fails(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        return f["failures"][0]

    def test_through_the_report(self):
        one = ZIG[ZIG.index("/// requires"):ZIG.index("// requires: xs.len")].replace("    assert(lo <= hi);\n", "")
        f = report(one)["clamp"]
        self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertIn("not a proof", f["reason"])

    def test_correct_functions(self):
        for name in ("clamp", "maxOf", "bumpAll", "find", "hasDigit", "sum3", "twice", "addWide"):
            self.assertGreater(self.holds(name), 50, name)

    def test_wrong_function(self):
        fail = self.fails("maxWrong")
        xs = fail["inputs"]["xs"]
        self.assertTrue(xs and all(x < 0 for x in xs))
        self.assertEqual(fail["outcome"], "returns 0")

    def test_index_out_of_bounds(self):
        fail = self.fails("at")
        self.assertGreaterEqual(fail["inputs"]["i"], len(fail["inputs"]["xs"]))
        self.assertIsNone(fail["clause"])
        self.assertIn("index out of bounds", fail["outcome"])

    def test_wraparound(self):
        fail = self.fails("addWraps")
        total = fail["inputs"]["a"] + fail["inputs"]["b"]
        self.assertFalse(-2 ** 31 <= total < 2 ** 31)
        self.assertEqual(fail["outcome"], "returns %d" % ((total + 2 ** 31) % 2 ** 32 - 2 ** 31))
        self.assertEqual(fail["clause"], "result == a + b")

    def test_overflow_panics(self):
        fail = self.fails("addPanics")
        self.assertGreater(fail["inputs"]["a"] + fail["inputs"]["b"], 255)
        self.assertLessEqual(max(fail["inputs"].values()), 255)
        self.assertEqual(fail["outcome"], "panics: integer overflow")

    def test_given_inputs_at_the_limit_of_a_wide_type(self):
        from ap.engine import langtest, project
        spec = project.source_specs(ZIG, "zig")["addWide"]
        top = 2 ** 127 - 1
        # the first is not an i128, so it is not run
        got = langtest.test(langtest.LANGUAGES["zig"], ZIG, "addWide", spec, given=[[top + 1, 0], [top, 0], [top, 1]])
        self.assertEqual(got["failure"]["inputs"], {"a": top, "b": 1})
        self.assertEqual(got["failure"]["outcome"], "returns %d" % -2 ** 127)

    def test_declining(self):
        self.holds("declines")
        fail = self.fails("stops")
        self.assertLess(fail["inputs"]["n"], 1)
        self.assertEqual(fail["outcome"], "panics: n is too small")
        fail = self.fails("divide")             # an error for b == 0 is no failure; a negative divisor breaks the clause
        a, b = fail["inputs"]["a"], fail["inputs"]["b"]
        self.assertLess(b, 0)
        self.assertGreater(a // b * b, a)

    def test_stack_overflow(self):
        self.assertIn("signal 11", self.fails("deep")["outcome"])

    def test_nothing_is_concluded(self):
        self.assertEqual(self.got["forever"]["status"], "unsupported")
        self.assertIn("did not finish", self.got["forever"]["reason"])
        self.assertIn("n = ", self.got["forever"]["reason"])
        self.assertEqual(self.got["pastEnd"]["status"], "unsupported")
        self.assertIn("no clause of the contract could be evaluated", self.got["pastEnd"]["reason"])

    def test_uncallable_functions(self):
        for name, why in (("generic", "comptime"), ("pointer", "a pointer that is not a slice"), ("pointer", "an optional"),
                          ("pointer", "anytype"), ("allocates", "an allocator"), ("Point.one", "inside a container")):
            self.assertEqual(self.got[name]["status"], "unsupported")
            self.assertIn(why, self.got[name]["reason"])


if __name__ == "__main__":
    unittest.main()
