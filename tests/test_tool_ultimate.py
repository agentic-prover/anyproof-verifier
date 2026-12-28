"""Ultimate Automizer as a plug-in tool: an automatic proof of a C function, loops included, with
signed overflow, division by zero and memory accesses checked beside the written contract."""
import os
import tempfile
import unittest
from pathlib import Path

from ap.engine import backends, project
from only_tool import only_tool
from ap.engine.toolplugins import ultimate

TOOL = ultimate.BACKEND
FOUND = bool(TOOL.detect())

# A short parameter: traced execution does not analyse the function, so the tool is asked.
# `saw` has int parameters and a loop with no invariant comment, which traced execution leaves
# "not decided".
GOOD = """
// requires: n >= 0
// ensures: result == n
short count(short n) {
    short i = 0;
    while (i < n) { i++; }
    return i;
}

// requires: n >= 0 && n <= 1000
// ensures: result >= 0 && result <= 500
int saw(int n) {
    int v = 0;
    for (int i = 0; i < n; i++) { v = v + 2; if (v >= 500) v = 0; }
    return v;
}
"""

# `bump` is right for mathematical integers and wrong for int: it must not be proved.
# `bumpok` is right only because the requires clause rules the overflow out.
# `next` is right only because unsigned arithmetic wraps.
INTEGERS = """
// ensures: result > x
int bump(short pad, int x) {
    return x + 1;
}

// requires: x < 2147483647
// ensures: result > x
int bumpok(short pad, int x) {
    return x + 1;
}

// ensures: x == 65535 ==> result == 0
// ensures: x < 65535 ==> result == x + 1
unsigned short next(unsigned short x) {
    return x + 1;
}
"""

# The result is the low n bits of x in reverse order. It is 2893 only for n >= 12 and one bit
# pattern, on one of thousands of paths; traced execution does not get there (no invariant, and no
# value the tester makes), and it can run the input Ultimate proposes.
BAD_LOOP = """
// requires: n >= 0 && n <= 20 && x >= 0 && x <= 2000000000
// ensures: result != 2893
int fold(int x, int n) {
    int h = 0;
    for (int k = 0; k < n; k++) { if (x % 2 == 1) h = 2 * h + 1; else h = 2 * h; x = x / 2; }
    return h;
}
"""

BAD_SHORT = """
// requires: d >= 0 && x >= 0
// ensures: result <= x
short quot(short x, short d) {
    return x / d;
}

// ensures: result * 2 <= x
short half(short x) { return x / 2; }

// requires: i >= 0 && i <= 4
// ensures: result >= 1 || result < 1
short pick(short i) {
    short t[4] = {1, 2, 3, 4};
    return t[i];
}
"""

BITS = """
// requires: a >= 0 && b >= 0
// ensures: result >= 0
short mix(short a, short b) { return a ^ b; }
"""

NOT_STATED = """
int calls;

// requires: d > 0
// ensures: result == x // d
short div(short x, short d) { return x / d; }

// ensures: result >= 0
int first(int *a, short n) { return n > 0 ? a[0] : 0; }

// ensures: result >= 0
short counted(short x) { calls = calls + 1; return calls > 0 ? 1 : 0; }

// requires: n >= 0 && n <= 9
// ensures: result >= 0
short tick(short n) { static short t = 0; t = t + n; return t > 0 ? 1 : 0; }

// requires: s >= 0 && s < 32
// ensures: result == 0 || result != 0
unsigned shr(unsigned x, short s) { return x >> s; }

// ensures: result == 0
int outside(short x) { extern int helper(int); return helper(x) * 0; }

// requires: x > 5 && x < 3
// ensures: result == 7
short vacuous(short x) { return x; }
"""

POSITIVE = ("tool_proved", "bounded_proof", "bounded_no_violation", "tested_no_violation", "paths_proved")


class Refusals(unittest.TestCase):
    """What makes a proof about one call from the initial state not a proof about the function."""

    def test_state_that_outlives_a_call(self):
        code = ultimate._blank(NOT_STATED)
        self.assertIn("global", ultimate.state(code, "counted")[0])
        self.assertIn("static", ultimate.state(code, "tick")[0])
        self.assertIn("shift", ultimate.state(code, "shr")[0])
        self.assertIsNone(ultimate.state(code, "vacuous")[0])       # the same file, none of it reached
        self.assertIsNone(ultimate.state("static const int T[2] = {1, 2};\nint f(int i) { return T[i]; }", "f")[0])
        self.assertIn("global", ultimate.state("int g;\nint h(void) { return g; }\nint f(int i) { return h(); }", "f")[0])

    def test_shift_amounts(self):
        for ok in ("x >> 3", "x << 31", "(x >> 4) ^ 77", "a[x >> 2]", "x >>= 1;"):
            self.assertFalse(ultimate.shifts(ok), ok)
        for bad in ("x >> s", "x << 32", "1 << 2 + s", "x >> (s)", "x << 0x10", "x <<= n;"):
            self.assertTrue(ultimate.shifts(bad), bad)


@unittest.skipUnless(FOUND, "Ultimate Automizer (Ultimate.py with Java 21, on Linux) is not installed")
class UltimateTool(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.root = Path(self.dir.name)
        self.old = {k: os.environ.get(k) for k in ("ANYPROOF_FUNCTION_SECONDS", "ANYPROOF_ULTIMATE_SECONDS")}
        os.environ["ANYPROOF_FUNCTION_SECONDS"] = "3"
        os.environ["ANYPROOF_ULTIMATE_SECONDS"] = "50"

    def tearDown(self):
        for k, v in self.old.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        self.dir.cleanup()

    def confirmed(self, f):
        """The input is the tool's, and the real function failed on it."""
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        self.assertIn("proposed by ultimate; the real function was run" , f["universal"]["failures"][0]["evidence"])

    def check(self, text):
        (self.root / "a.c").write_text(text)
        with only_tool():
            got = project.check_file(self.root, "a.c", fresh=True, backend="ultimate")
        self.assertNotIn("error", got)
        return {f["name"]: f for f in got["functions"]}

    def test_loops_are_proved_with_no_invariant_written(self):
        fs = self.check(GOOD)
        for name in ("count", "saw"):
            f = fs[name]
            self.assertEqual(f["status"], "tool_proved", f)
            self.assertEqual(f["backend"]["tool"], "ultimate")
            self.assertEqual(f["backend"]["method"], backends.DEDUCTIVE)
            self.assertTrue(f["backend"]["invariants"], f)                  # Ultimate's own, none was written
            self.assertIn("integer (Default) settings with every signed operation checked for overflow",
                          f["backend"]["settings"]["proof"])
            self.assertIn("Termination is not proved", f["reason"])
            self.assertIn("found an input that meets the requires clauses and returns", f["reason"])
        self.assertIn("i <= n", fs["count"]["backend"]["invariants"][0])
        # what AnyProof asks after a proof under requires clauses: an impossible result is not proved,
        # the input that returns is given as its counterexample
        absurd = TOOL.check(GOOD, "c", "count", {"requires": ["n >= 0"], "ensures": ["1 == 0"]}, {})
        self.assertEqual(absurd["status"], "potential_counterexample", absurd)
        self.assertGreaterEqual(absurd["failures"][0]["inputs"]["n"], 0)

    def test_an_impossible_result_is_never_proved(self):
        text = "short keep(short x) { return x; }\n"
        got = TOOL.check(text, "c", "keep", {"requires": ["x > 3"], "ensures": ["1 == 0"]}, {})     # nothing cached
        self.assertEqual(got["status"], "potential_counterexample", got)
        self.assertGreater(got["failures"][0]["inputs"]["x"], 3)
        got = TOOL.check(text, "c", "keep", {"requires": ["x > 5", "x < 3"], "ensures": ["1 == 0"]}, {})
        self.assertEqual(got["status"], "inconclusive", got)                # no input: said so, not "proved"
        self.assertIn("no input meets the requires clauses", got["reason"])

    def test_mathematical_integers_do_not_hide_an_overflow(self):
        fs = self.check(INTEGERS)
        b = fs["bump"]
        self.confirmed(b)
        fail = b["backend"]["failures"][0]
        self.assertEqual(fail["inputs"]["x"], 2 ** 31 - 1)                  # the one int for which x + 1 overflows
        self.assertIn("overflow", fail["what"])
        self.assertEqual(fail["line"], 4)
        for name in ("bumpok", "next"):
            self.assertEqual(fs[name]["status"], "tool_proved", fs[name])
            self.assertEqual(fs[name]["backend"]["tool"], "ultimate")

    def test_wrong_loop_is_reproduced_on_the_real_function(self):
        f = self.check(BAD_LOOP)["fold"]
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        self.assertEqual(f["found_by"], "ultimate")
        fail = f["backend"]["failures"][0]
        x, n = fail["inputs"]["x"], fail["inputs"]["n"]
        self.assertTrue(0 <= n <= 20 and 0 <= x <= 2000000000, fail)        # the requires clause holds
        h = 0
        for _ in range(n):
            h, x = 2 * h + x % 2, x // 2
        self.assertEqual(h, 2893)                                           # and the real result is the forbidden one
        self.assertIn("result != 2893", fail["what"])

    def test_wrong_functions_with_narrow_parameters(self):
        fs = self.check(BAD_SHORT)
        q = fs["quot"]
        self.confirmed(q)
        fail = q["backend"]["failures"][0]
        self.assertEqual(fail["inputs"]["d"], 0)           # the division by zero the requires clause allows
        self.assertGreaterEqual(fail["inputs"]["x"], 0)
        self.assertIn("division by zero", fail["what"])
        self.assertEqual(fail["line"], 5)
        h = fs["half"]
        self.confirmed(h)
        x = h["backend"]["failures"][0]["inputs"]["x"]
        self.assertTrue(-32768 <= x < 0 and x % 2 == 1, x)                  # C rounds towards zero: -(-x // 2) * 2 > x
        self.assertGreater(-(-x // 2) * 2, x)
        self.assertIn("result * 2 <= x", h["backend"]["failures"][0]["what"])
        p = fs["pick"]
        self.confirmed(p)        # the contract itself holds of any result
        self.assertEqual([x["inputs"] for x in p["backend"]["failures"]], [{"i": 4}])
        self.assertIn("pointer dereference", p["backend"]["failures"][0]["what"])
        self.assertEqual(p["backend"]["failures"][0]["line"], 15)

    def test_bitwise_code_is_proved_with_the_bit_precise_settings(self):
        f = self.check(BITS)["mix"]
        self.assertEqual(f["status"], "tool_proved", f)
        self.assertIn("bit-precise (Bitvector) settings", f["backend"]["settings"]["proof"])

    def test_what_cannot_be_stated_or_decided_is_not_reported_as_checked(self):
        fs = self.check(NOT_STATED)
        for name in ("div", "first", "counted", "tick", "shr"):             # refused: the tool is not run
            self.assertNotIn(fs[name]["status"], POSITIVE, fs[name])
            self.assertNotIn("backend", fs[name], fs[name])
        for name, why in (("outside", "UNKNOWN"), ("vacuous", "no input meets the requires clauses")):
            self.assertNotIn(fs[name]["status"], POSITIVE, fs[name])
            self.assertEqual(fs[name]["backend"]["status"], "inconclusive", fs[name])
            self.assertIn(why, fs[name]["backend"]["reason"])


if __name__ == "__main__":
    unittest.main()
