"""C++ beyond the part that is also C: tested with sanitizers, never called proved."""
import shutil
import unittest

FILE = r"""#include <vector>
#include <string>
#include <algorithm>

// requires: len(xs) > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
int max_of(const std::vector<int>& xs) {
    return *std::max_element(xs.begin(), xs.end());
}

// ensures: len(result) == len(xs)
// ensures: forall(k, 0, len(xs), result[k] == xs[len(xs) - 1 - k])
std::vector<int> reversed(std::vector<int> xs) {
    std::reverse(xs.begin(), xs.end());
    return xs;
}

// ensures: result >= 0
int total(const std::vector<int>& xs) {
    int s = 0;
    for (int x : xs) s += x;
    return s < 0 ? -s : s;
}

// requires: len(xs) > 0
// ensures: result == xs[i]
int pick(const std::vector<int>& xs, int i) {
    return xs[i];
}

// ensures: len(result) == len(s)
std::string upper(const std::string& s) {
    std::string r = s;
    for (auto& c : r) c = (char)std::toupper((unsigned char)c);
    return r;
}

// requires: len(xs) > 0
// ensures: exists(k, 0, len(xs), xs[k] == result)
int first_pos(const std::vector<int>& xs) {
    for (int x : xs) if (x > 0) return x;
    return 0;
}
"""

OUTSIDE = r"""
#include <fstream>
#include <string>
// ensures: result >= 0
int lines(const std::string& p) { std::ifstream f(p); int n = 0; std::string s; while (std::getline(f, s)) n++; return n; }
"""


@unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
class CppTested(unittest.TestCase):
    def functions(self, text):
        from ap.engine import project
        report = project.traced_report(text, "cpp", project.source_specs(text, "cpp"), 4000)
        return {f["name"]: f for f in report["functions"]}

    def test_containers_are_tested_and_failures_are_real(self):
        got = self.functions(FILE)
        self.assertEqual({n: f["status"] for n, f in got.items()}, {
            "max_of": "tested_no_violation", "reversed": "tested_no_violation", "upper": "tested_no_violation",
            "total": "counterexample_confirmed", "pick": "counterexample_confirmed",
            "first_pos": "counterexample_confirmed"})
        self.assertIn("not a proof", got["max_of"]["reason"])
        fail = lambda n: got[n]["universal"]["failures"][0]
        xs = fail("total")["inputs"]["xs"]              # signed overflow: the sum leaves the 32-bit range
        partial, over = 0, False
        for x in xs:
            partial += x
            over = over or not -2 ** 31 <= partial < 2 ** 31
        self.assertTrue(over or abs(partial) == 2 ** 31)
        p = fail("pick")["inputs"]
        self.assertFalse(0 <= p["i"] < len(p["xs"]))    # the index is out of range
        self.assertTrue(all(x <= 0 for x in fail("first_pos")["inputs"]["xs"]))

    def test_nothing_that_reaches_outside_is_run(self):
        got = self.functions(OUTSIDE)
        self.assertEqual(got["lines"]["status"], "unsupported")
        self.assertIn("not run on generated inputs", got["lines"]["reason"])


NARROW = r"""#include <vector>

// ensures: result >= 0
int narrow(const std::vector<int>& xs, int x, int y) {
    if (xs.size() == 2 && y > 1000 && y < 100000 && x == y * 7 + 13) return -1;
    return (int)xs.size();
}
"""


@unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
class CppBounded(unittest.TestCase):
    """ESBMC, where installed, is asked about what testing left open. Its counterexample is a
    proposal: only the failing run of the real function makes it a failure."""

    def test_counterexample_is_confirmed_by_a_real_run(self):
        import tempfile
        from pathlib import Path
        from ap.engine import backends, project
        if not backends.Esbmc().detect():
            self.skipTest("ESBMC is not installed")
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "b.cpp").write_text(NARROW)
            plain = project.check_file(d, "b.cpp", fresh=True, backend="traced")["functions"][0]
            self.assertEqual(plain["status"], "tested_no_violation")        # generated inputs miss it
            mixed = project.check_file(d, "b.cpp", fresh=True, backend="hybrid")["functions"][0]
        self.assertEqual(mixed["status"], "counterexample_confirmed")
        fail = mixed["universal"]["failures"][0]
        self.assertIn("the real function was run", fail["evidence"])
        self.assertTrue(1000 < fail["inputs"]["y"] < 100000)
        self.assertEqual(fail["inputs"]["x"], fail["inputs"]["y"] * 7 + 13)


if __name__ == "__main__":
    unittest.main()
