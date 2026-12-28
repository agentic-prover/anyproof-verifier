"""DeepState as a chosen method: a test of the real function, never called a proof."""
import os
import tempfile
import unittest
from unittest import mock

from ap.engine.toolplugins import deepstate
from tests.test_tool_aflpp import C_FILE, TRICKS, Cases

SPEC = {"requires": ["a <= b"], "ensures": ["a <= result and result <= b"]}


@unittest.skipUnless(deepstate.BACKEND.detect(), "DeepState was not found")
class DeepStateChosen(Cases, unittest.TestCase):
    TOOL, SEARCH, FAST = deepstate.BACKEND, 3, {"seconds": 1}
    TRICKS = [t for t in TRICKS if t not in ("#define abort() (void)0", "#define main other")]     # each costs a build

    def test_planted_failures(self):
        ask = lambda text, name, ens, req=(), lang="cpp": self.TOOL.check(
            text, lang, name, {"requires": list(req), "ensures": list(ens)}, {"seconds": 2})
        for text, name, ens, holds in (
                ("int next(int a) { return a + 1; }\n", "next", ["result > a or result <= a"], lambda i: i["a"] == 2 ** 31 - 1),
                ("int quot(int a, int b) { return a / b; }\n", "quot", ["result == result"], lambda i: i["b"] in (0, -1)),
                ("bool both(bool a, bool b) { return a || b; }\n", "both", ["result == (a != b)"], lambda i: i["a"] and i["b"]),
                ("int at(int i) { int t[4] = {1, 2, 3, 4}; return t[i]; }\n", "at", ["result > 0"], lambda i: not 0 <= i["i"] < 4)):
            got = ask(text, name, ens)
            self.assertEqual(got["status"], "potential_counterexample", got)
            self.assertTrue(holds(got["failures"][0]["inputs"]), got)
        # one value in four thousand million: not found, and said as a test only
        got = ask("int magic(int n) { return n == 1234567 * 3 ? 1 : 0; }\n", "magic", ["result == 0"])
        self.assertEqual(got["status"], "tested_no_violation", got)
        self.assertIn("not a proof", got["reason"])

    def test_success_without_work_is_not_a_pass(self):
        """The tool's own words, or none, without runs of the function."""
        real = deepstate.DeepState.launch
        say = "Done fuzzing! Ran %d tests (9 tests/second) with %d failed/%d passed/%d abandoned tests\n"
        for code, log in ((0, ""), (0, say % (900, 0, 900, 0)), (0, say % (0, 0, 0, 0)), (0, say % (900, 0, 0, 900)),
                          (0, "Passed: AnyProof_Contract\n"), (1, ""), (127, "cannot execute")):
            with mock.patch.object(deepstate.DeepState, "launch", lambda self, argv, d, env, limit: (setattr(self, "_ended", 0), (code, log))[1]):
                got = self.TOOL.check(C_FILE, "c", "mid_ok", SPEC, self.FAST)
            self.assertEqual(got["status"], "inconclusive", (code, log, got))
        self.assertIs(deepstate.DeepState.launch, real)


class Installation(unittest.TestCase):
    def test_missing_or_broken(self):
        with tempfile.TemporaryDirectory() as d, mock.patch.dict(os.environ, {"ANYPROOF_TOOLS": d, "HOME": d}):
            self.assertIsNone(deepstate.BACKEND.detect())
            self.assertIsNone(deepstate.BACKEND.check(C_FILE, "c", "mid_ok", SPEC, {}))
            for p in ("src/src/include/deepstate/DeepState.hpp", "build/libdeepstate.a"):
                os.makedirs(os.path.dirname(os.path.join(d, "deepstate", p)), exist_ok=True)
                open(os.path.join(d, "deepstate", p), "w").close()
            got = deepstate.BACKEND.check(C_FILE, "c", "mid_ok", SPEC, {"seconds": 1})
            if got is not None:             # with a clang++ here: the program cannot be built
                self.assertEqual(got["status"], "inconclusive")


if __name__ == "__main__":
    unittest.main()
