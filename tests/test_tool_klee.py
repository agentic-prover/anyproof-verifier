"""KLEE as a plug-in tool: symbolic execution of a C function's bitcode, reported as bounded."""
import os
import tempfile
import unittest
from pathlib import Path

from ap.engine import backends, project
from only_tool import only_tool

KLEE = next((b for b in backends.REGISTRY if b.name == "klee"), None)
FOUND = bool(KLEE is not None and KLEE.adapter and KLEE.detect())

# short parameters: traced execution does not analyse them, so the tool is asked
GOOD = """
// requires: x >= -100 && x <= 100
// ensures: result >= 0 && result <= 100
short clampabs(short x) {
    return x < 0 ? -x : x;
}

// requires: x >= 0 && x <= 999
// ensures: result >= 0 && result <= 3
short digits(short x) {
    short d = 0;
    while (x > 0) { x = x / 10; d++; }
    return d;
}
"""

# an int loop without an invariant: traced execution leaves it open, and can run a proposed input
BAD_LOOP = """
// requires: n >= 0 && n <= 40
// ensures: result >= n
int steps(int n) {
    int s = 0;
    for (int i = 1; i <= n; i++) { s += i; if (i == 37) s = 0 - 5; }
    return s;
}
"""

BAD_SHORT = """
// requires: d >= 0 && x >= 0
// ensures: result <= x
short quot(short x, short d) {
    return x / d;
}

// ensures: result >= 0
short absval(short x) {
    return x < 0 ? -x : x;
}

// requires: a > 0 && b > 0
// ensures: result > 0
int add(short a, int b) {
    return a + b;
}
"""

NOT_STATED = """
// requires: d > 0
// ensures: result == x // d
short div(short x, short d) {
    return x / d;
}

// requires: x >= 0
// ensures: result >= 0
int viafloat(short x) { double d = x; return d * 0.5 > 3.0 ? x : 1; }

// ensures: result == 0
int outside(short x) { extern int system(const char *); return system("true") * x; }

// ensures: result >= 0
int first(int *a, short n) { return n > 0 ? a[0] : 0; }
"""

POSITIVE = ("tool_proved", "bounded_proof", "bounded_no_violation", "tested_no_violation", "paths_proved")


@unittest.skipUnless(FOUND, "klee (with the clang of its LLVM version) is not installed")
class KleeTool(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.root = Path(self.dir.name)
        self.old = os.environ.get("ANYPROOF_FUNCTION_SECONDS")
        os.environ["ANYPROOF_FUNCTION_SECONDS"] = "3"

    def tearDown(self):
        if self.old is None:
            os.environ.pop("ANYPROOF_FUNCTION_SECONDS", None)
        else:
            os.environ["ANYPROOF_FUNCTION_SECONDS"] = self.old
        self.dir.cleanup()

    def confirmed(self, f):
        """The input is the tool's, and the real function failed on it."""
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        self.assertIn("proposed by klee; the real function was run" , f["universal"]["failures"][0]["evidence"])

    def check(self, text):
        (self.root / "a.c").write_text(text)
        with only_tool():
            got = project.check_file(self.root, "a.c", fresh=True, backend="klee")
        self.assertNotIn("error", got)
        return {f["name"]: f for f in got["functions"]}

    def test_correct_functions_are_bounded_never_proved(self):
        fs = self.check(GOOD)
        for name in ("clampabs", "digits"):
            f = fs[name]
            self.assertEqual(f["status"], "bounded_proof", f)
            self.assertEqual(f["backend"]["tool"], "klee")
            self.assertEqual(f["backend"]["method"], backends.BOUNDED)
            self.assertIn("beyond these limits", f["reason"])
            self.assertIn("every path", f["reason"])
        self.assertEqual(fs["clampabs"]["backend"]["paths"], 2)
        self.assertEqual(fs["digits"]["backend"]["paths"], 4)      # 0, 1..9, 10..99, 100..999

    def test_wrong_loop_is_reproduced_on_the_real_function(self):
        f = self.check(BAD_LOOP)["steps"]
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        if "found_by" not in f:
            # traced execution reached the 37th turn by itself this time (it depends on the machine's load):
            # ask KLEE directly, so that its own counterexample is what the rest checks
            from ap.engine import project as _p
            from ap.engine import universal as _u
            spec = {k: [_u.c_ops(c) for c in v] for k, v in _p.source_specs(BAD_LOOP, "c")["steps"].items()}
            f = {"backend": KLEE.check(BAD_LOOP, "c", "steps", spec, {})}
            self.assertEqual(f["backend"]["status"], "potential_counterexample", f)
        else:
            self.assertEqual(f["found_by"], "klee")
        n = f["backend"]["failures"][0]["inputs"]["n"]
        self.assertTrue(37 <= n <= 40, n)                  # the requires clause holds, and from 37 on
        s = 0                                              # the real result is below n
        for i in range(1, n + 1):
            s = -5 if i == 37 else s + i
        self.assertLess(s, n)
        self.assertIn("result >= n", f["backend"]["failures"][0]["what"])

    def test_wrong_functions_with_narrow_parameters(self):
        fs = self.check(BAD_SHORT)
        q = fs["quot"]
        self.confirmed(q)
        fail = q["backend"]["failures"][0]
        self.assertEqual(fail["inputs"]["d"], 0)           # the division by zero the requires clause allows
        self.assertGreaterEqual(fail["inputs"]["x"], 0)
        self.assertIn("divide by zero", fail["what"])
        self.assertEqual(fail["line"], 5)
        a = fs["absval"]
        self.confirmed(a)
        self.assertEqual(a["backend"]["failures"][0]["inputs"], {"x": -32768})   # -x does not fit a short
        self.assertIn("result >= 0", a["backend"]["failures"][0]["what"])
        s = fs["add"]
        self.confirmed(s)
        got = s["backend"]["failures"][0]
        self.assertIn("overflow", got["what"])
        self.assertTrue(got["inputs"]["a"] > 0 and got["inputs"]["b"] > 0)
        self.assertGreater(got["inputs"]["a"] + got["inputs"]["b"], 2 ** 31 - 1)

    def test_what_cannot_be_stated_or_followed_is_not_positive(self):
        fs = self.check(NOT_STATED)
        for name in ("div", "viafloat", "outside", "first"):
            self.assertNotIn(fs[name]["status"], POSITIVE, fs[name])
            self.assertNotIn((fs[name].get("backend") or {}).get("status"), POSITIVE, fs[name])
        # a clause that has no exact C form, and a pointer parameter: the tool is not asked at all
        self.assertIsNone(KLEE.check(NOT_STATED, "c", "div", {"requires": ["d > 0"], "ensures": ["result == x // d"]}, {}))
        self.assertIsNone(KLEE.check(NOT_STATED, "c", "first", {"ensures": ["result >= 0"]}, {}))
        self.assertIsNone(KLEE.check(GOOD, "c", "clampabs", {"raises": {"E": "x < 0"}}, {}))
        # a value KLEE made concrete, and code outside the file: no result either way
        self.assertEqual(fs["viafloat"]["backend"]["status"], "inconclusive")
        self.assertIn("partial", fs["viafloat"]["backend"]["reason"])
        self.assertEqual(fs["outside"]["backend"]["status"], "inconclusive")

    def test_requires_that_nothing_meets_is_not_a_pass(self):
        got = KLEE.check("short f(short x) { return x; }\n", "c", "f",
                         {"requires": ["x > 3", "x < 2"], "ensures": ["result == 7"]}, {})
        self.assertEqual(got["status"], "inconclusive")


if __name__ == "__main__":
    unittest.main()
