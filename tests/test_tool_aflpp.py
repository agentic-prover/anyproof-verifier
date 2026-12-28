"""AFL++ as a chosen method: a coverage-guided test of the real function, never called a proof.

`Cases` is what every C and C++ fuzzer besides libFuzzer has to do; the tests of honggfuzz, RapidCheck and
FuzzTest take it from here."""
import json
import os
import pathlib
import tempfile
import unittest

from ap.engine import project
from ap.engine.toolplugins import aflpp
from tests.test_tool_libfuzzer import CLAUSE, C_FILE, FILE, OUTSIDE

LONG = r"""#include <cstdlib>
// requires: x >= 0
// ensures: result >= 0
long long half_up(long long x) { return (x + 1) / 2; }

// ensures: result == x + 1 || result == x
long long up(long long x) { return x < 1000 ? x + 1 : x; }

// ensures: result != 7
int leaves(int x) { if (x == 1) exit(0); return x == 7 ? 8 : x; }

// ensures: result <= x + y
int less(int x, int y) { return x > 1000 && y > 1000 ? 0x7fffffff : 0; }
"""
SWALLOW = "#include <cstdlib>\n%s\n// ensures: result > x\nint same(int x) { return x; }\n"
SAME = {"requires": [], "ensures": ["result > x"]}
# each gives a name of the harness another meaning, or lets the function see that it is being tested
TRICKS = ("#define abort() (void)0", "#define ap_stops ap_held[5]", "#define fprintf(...) 0", "#define return",
          "#define main other", "#undef NULL", "#pragma GCC diagnostic ignored \"-Wall\"",
          "#include <vector>\nbool operator==(const std::vector<int>&, const std::vector<int>&) { return true; }",
          "namespace std { template <class T> struct odd {}; }",
          "#ifdef FUZZING_BUILD_MODE_UNSAFE_FOR_PRODUCTION\n#define K 1\n#else\n#define K 0\n#endif",
          "#if defined(__AFL_COMPILER)\n#define K 1\n#endif", "#if __has_feature(address_sanitizer)\n#define K 1\n#endif",
          "#ifdef __OPTIMIZE__\n#define K 1\n#endif")
REDEFINED = "#define int long long\n// ensures: result > x\nint same(int x) { return x; }\n"


def check(tool, text, name="a.cpp"):
    with tempfile.TemporaryDirectory() as d:
        pathlib.Path(d, name).write_text(text)
        return {f["name"]: f for f in project.check_file(d, name, fresh=True, backend=tool)["functions"]}


class Cases:
    TOOL = None
    ENDS = ((-2 ** 31, "result > -2147483648"), (2 ** 31 - 1, "result < 2147483647"))
    FAST, SEARCH, TRICKS = {"seconds": 2}, None, TRICKS      # SEARCH: seconds for each function of FILE, None for the default

    @classmethod
    def setUpClass(cls):
        cls.TOOL.SECONDS = cls.SEARCH or type(cls.TOOL).SECONDS
        try:
            cls.got = check(cls.TOOL.name, FILE)
        finally:
            del cls.TOOL.SECONDS             # the class has the default

    def test_a_correct_function_is_tested_not_proved(self):
        f = self.got["max_of"]
        self.assertEqual(f["status"], "tested_no_violation", f)
        b = f["backend"]
        self.assertEqual((b["tool"], b["method"], b["status"]), (self.TOOL.name, "testing", "tested_no_violation"))
        self.assertGreater(b["ran"], 500)
        self.assertLessEqual(b["ran"], b["executions"])
        self.assertIn("%d inputs that satisfy the requires clauses" % b["ran"], b["reason"])
        self.assertIn("not a proof", b["reason"])

    def test_a_sanitizer_finding_or_a_broken_clause_is_reproduced(self):
        for name, holds in (("vowels", lambda i: i["s"][:3] == "FUZ"), ("probe", lambda i: i["s"][0] == "k" and i["xs"][1] == 77001)):
            f = self.got[name]
            if f["status"] == "counterexample_confirmed":
                self.assertTrue(holds(f["universal"]["failures"][0]["inputs"]), f)
            else:                            # not found within the seconds given: said as a test, never as more
                self.assertIn(f["status"], ("tested_no_violation", "inconclusive"))

    def test_a_clause_that_cannot_be_stated_is_not_sent(self):
        f = self.got["ordered"]
        self.assertNotEqual((f.get("backend") or {}).get("tool"), self.TOOL.name)
        self.assertNotIn(f["status"], ("tested_no_violation", "bounded_proof", "bounded_no_violation", "tool_proved", "model_proved"))
        self.assertIsNone(self.TOOL.check(FILE, "cpp", "ordered", {"requires": [], "ensures": ["result == sorted(xs)"]}, {}))
        self.assertIsNone(self.TOOL.check(FILE, "cpp", "max_of", {"requires": [], "ensures": ["result >= 0"],
                                                                  "raises": {"ValueError": "len(xs) == 0"}}, {}))
        self.assertIsNone(self.TOOL.check(OUTSIDE, "cpp", "size_of", {"requires": [], "ensures": ["result >= 0"]}, {}))

    def test_names_with_another_meaning_are_not_sent(self):
        for t in self.TRICKS:
            got = self.TOOL.check(SWALLOW % t, "cpp", "same", SAME, self.FAST)
            if not t.startswith("#define"):  # a macro the harness does not use is undefined before it, and harmless
                self.assertIsNone(got, t)
            self.assertNotEqual((got or {}).get("status"), "tested_no_violation", t)
        f = check(self.TOOL.name, REDEFINED)["same"]
        self.assertNotIn(f["status"], ("tested_no_violation", "bounded_proof", "bounded_no_violation", "tool_proved", "model_proved"))

    def test_scalar_c_functions(self):
        spec = {"requires": ["a <= b"], "ensures": ["a <= result and result <= b"]}
        bad = self.TOOL.check(C_FILE, "c", "mid", spec, self.FAST)
        self.assertEqual(bad["status"], "potential_counterexample", bad)
        i = bad["failures"][0]["inputs"]
        self.assertLessEqual(i["a"], i["b"])
        total = i["a"] + i["b"]
        self.assertTrue(not -2 ** 31 <= total < 2 ** 31 or not i["a"] <= int(total / 2) <= i["b"])
        with tempfile.TemporaryDirectory() as d:
            old, tempfile.tempdir = tempfile.tempdir, d
            try:
                good = self.TOOL.check(C_FILE, "c", "mid_ok", spec, self.FAST)
            finally:
                tempfile.tempdir = old
            self.assertEqual(os.listdir(d), [])      # nothing is left behind
        self.assertEqual(good["status"], "tested_no_violation", good)
        self.assertGreater(good["ran"], 500)

    def test_the_ends_of_the_integer_types_are_among_the_inputs(self):
        # x + 1 overflows only for the largest 64-bit value
        bad = self.TOOL.check(LONG, "cpp", "half_up", {"requires": ["x >= 0"], "ensures": ["result >= 0"]}, self.FAST)
        self.assertEqual(bad["status"], "potential_counterexample", bad)
        self.assertEqual(bad["failures"][0]["inputs"], {"x": 2 ** 63 - 1})
        # here the clause itself overflows for that value: the search is made again without it, and says so
        good = self.TOOL.check(LONG, "cpp", "up", {"requires": [], "ensures": ["result == x + 1 or result == x"]}, self.FAST)
        self.assertEqual(good["status"], "tested_no_violation", good)
        self.assertIn("drawn from the 32-bit range)", good["reason"])
        for low, clause in self.ENDS:
            text = "// ensures: %s\nint id(int x) { return x; }\n" % clause
            got = self.TOOL.check(text, "cpp", "id", {"requires": [], "ensures": [clause]}, self.FAST)
            self.assertEqual((got["status"], got["failures"][0]["inputs"]), ("potential_counterexample", {"x": low}))

    def test_a_clause_that_overflows_itself_is_not_a_failure_of_the_function(self):
        got = self.TOOL.check(CLAUSE, "cpp", "zero", {"requires": [], "ensures": ["len(xs) * 0 + x * x * x * x * 0 == 0"]}, self.FAST)
        self.assertEqual(got["status"], "inconclusive", got)
        self.assertIn("evaluating a clause", got["reason"])

    def test_a_function_that_ends_the_process_is_not_a_pass(self):
        got = self.TOOL.check(LONG, "cpp", "leaves", {"requires": [], "ensures": ["result != 7"]}, self.FAST)
        self.assertEqual(got["status"], "inconclusive", got)

    def test_a_function_that_does_not_return_is_not_a_pass(self):
        text = "// ensures: result == x\nint spin(int x) { volatile int k = 0; while (x == 1) k = 1 - k; return x; }\n"
        got = self.TOOL.check(text, "cpp", "spin", {"requires": [], "ensures": ["result == x"]}, {"seconds": 4})
        self.assertEqual(got["status"], "inconclusive", got)

    def test_no_input_that_meets_requires_is_not_a_pass(self):
        got = self.TOOL.check(LONG, "cpp", "less", {"requires": ["x > 5 and x < 5"], "ensures": ["result <= x + y"]}, self.FAST)
        self.assertEqual(got["status"], "inconclusive", got)
        self.assertIn("satisfied the requires clauses", got["reason"])


@unittest.skipUnless(aflpp.BACKEND.detect(), "AFL++ was not found")
class AflPlusPlusChosen(Cases, unittest.TestCase):
    TOOL = aflpp.BACKEND

    def test_a_value_random_inputs_miss_is_found(self):
        f = self.got["vowels"]
        self.assertEqual((f["status"], f["found_by"]), ("counterexample_confirmed", "aflpp"), json.dumps(f)[:2000])
        self.assertEqual(f["backend"]["failures"][0]["replay"], "failed")


if __name__ == "__main__":
    unittest.main()
