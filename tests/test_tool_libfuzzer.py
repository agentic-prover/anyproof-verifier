"""libFuzzer as a chosen method: a coverage-guided test of the real function, never called a proof."""
import pathlib
import tempfile
import unittest

from ap.engine import project
from ap.engine.toolplugins import libfuzzer

TOOL = libfuzzer.BACKEND

FILE = r"""#include <vector>
#include <string>
#include <algorithm>

// requires: len(xs) > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
int max_of(const std::vector<int>& xs) {
    return *std::max_element(xs.begin(), xs.end());
}

// ensures: result >= 0
// ensures: result <= len(s)
int vowels(const std::string& s) {
    int n = 0;
    for (char c : s) if (c == 'a' || c == 'e' || c == 'i' || c == 'o' || c == 'u') n++;
    if (s.size() >= 3 && s[0] == 'F' && s[1] == 'U' && s[2] == 'Z') return -1;
    return n;
}

// requires: len(s) > 0
// ensures: result >= 0
int probe(const std::string& s, const std::vector<int>& xs) {
    if (s[0] == 'k' && xs.size() == 3 && xs[1] == 77001) return xs[5];
    return 0;
}

// ensures: result == sorted(xs)
std::vector<int> ordered(std::vector<int> xs) {
    std::sort(xs.begin(), xs.end());
    return xs;
}
"""

OUTSIDE = r"""#include <string>
#include <cstdio>
// ensures: result >= 0
int size_of(const std::string& p) { FILE* f = fopen(p.c_str(), "r"); if (!f) return 0; fclose(f); return 1; }
"""

C_FILE = r"""
// requires: a <= b
// ensures: a <= result && result <= b
int mid(int a, int b) {
    return (a + b) / 2;
}

// requires: a <= b
// ensures: a <= result && result <= b
int mid_ok(int a, int b) {
    return a + (int)(((long long)b - a) / 2);
}
"""

CLAUSE = r"""#include <vector>
// ensures: len(xs) * 0 + x * x * x * x * 0 == 0
int zero(long long x, const std::vector<int>& xs) {
    return 0;
}
"""


def check(text, name="a.cpp"):
    with tempfile.TemporaryDirectory() as d:
        pathlib.Path(d, name).write_text(text)
        report = project.check_file(d, name, fresh=True, backend="libfuzzer")
    return {f["name"]: f for f in report["functions"]}


@unittest.skipUnless(TOOL.detect(), "no clang++ that links -fsanitize=fuzzer was found")
class LibFuzzerChosen(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = check(FILE)

    def test_a_correct_function_is_tested_not_proved(self):
        f = self.got["max_of"]
        self.assertEqual(f["status"], "tested_no_violation")
        b = f["backend"]
        self.assertEqual((b["tool"], b["method"], b["status"]), ("libfuzzer", "testing", "tested_no_violation"))
        self.assertGreater(b["ran"], 1000)                  # executions that satisfied `requires`
        self.assertLessEqual(b["ran"], b["executions"])
        self.assertIn("%d inputs that satisfy the requires clauses" % b["ran"], b["reason"])
        self.assertIn("not a proof", b["reason"])

    def test_a_value_random_inputs_miss_is_found_and_reproduced(self):
        f = self.got["vowels"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        self.assertEqual(f["found_by"], "libfuzzer")        # the 200 generated inputs of the tester did not find it
        s = f["universal"]["failures"][0]["inputs"]["s"]
        self.assertEqual(s[:3], "FUZ")                      # the one prefix on which the function returns -1
        self.assertEqual(f["backend"]["failures"][0]["what"], "ensures clause violated: result >= 0")
        self.assertEqual(f["backend"]["failures"][0]["replay"], "failed")

    def test_a_sanitizer_finding_inside_the_function_is_a_failure(self):
        f = self.got["probe"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        got = f["universal"]["failures"][0]["inputs"]
        self.assertTrue(got["s"].startswith("k") and len(got["xs"]) == 3 and got["xs"][1] == 77001)   # then xs[5] is read
        if f.get("found_by") == "libfuzzer":
            self.assertIn("inside the function", f["backend"]["failures"][0]["what"])

    def test_a_clause_that_cannot_be_stated_is_not_sent(self):
        f = self.got["ordered"]
        self.assertNotEqual((f.get("backend") or {}).get("tool"), "libfuzzer")
        self.assertNotIn(f["status"], ("tested_no_violation", "bounded_proof", "bounded_no_violation", "tool_proved", "model_proved"))
        spec = {"requires": [], "ensures": ["result == sorted(xs)"]}
        self.assertIsNone(TOOL.check(FILE, "cpp", "ordered", spec, {}))
        self.assertIsNone(TOOL.check(FILE, "cpp", "max_of", {"requires": [], "ensures": ["result >= 0"],
                                                             "raises": {"ValueError": "len(xs) == 0"}}, {}))

    def test_source_that_reaches_outside_is_not_run(self):
        self.assertIsNone(TOOL.check(OUTSIDE, "cpp", "size_of", {"requires": [], "ensures": ["result >= 0"]}, {}))

    def test_scalar_c_functions(self):
        spec = {"requires": ["a <= b"], "ensures": ["a <= result and result <= b"]}
        bad = TOOL.check(C_FILE, "c", "mid", spec, {})
        self.assertEqual(bad["status"], "potential_counterexample")
        i = bad["failures"][0]["inputs"]
        self.assertLessEqual(i["a"], i["b"])
        total = i["a"] + i["b"]
        self.assertTrue(not -2 ** 31 <= total < 2 ** 31 or not i["a"] <= int(total / 2) <= i["b"])   # overflow, or a wrong middle
        good = TOOL.check(C_FILE, "c", "mid_ok", spec, {"runs": 100000})
        self.assertEqual(good["status"], "tested_no_violation")
        self.assertGreater(good["ran"], 1000)

    def test_a_clause_that_overflows_itself_is_not_a_failure_of_the_function(self):
        got = TOOL.check(CLAUSE, "cpp", "zero", {"requires": [], "ensures": ["len(xs) * 0 + x * x * x * x * 0 == 0"]}, {})
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("evaluating a clause", got["reason"])


if __name__ == "__main__":
    unittest.main()
