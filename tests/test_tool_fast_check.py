"""fast-check as a chosen method for TypeScript and JavaScript: a passing run is a test with its
number of inputs, a failing run is a shrunk input that is run on the real function again."""
import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ap.engine import backends, project  # noqa: E402
from ap.engine.toolplugins import fast_check  # noqa: E402

TOOL = fast_check.BACKEND
FOUND = TOOL.detect()

# The own tester of AnyProof runs first; it makes integers near zero, near the constants of at most
# six digits in the file, and a few fixed large ones (1000, 46341, 2**31 - 1). The wrong functions
# below are wrong only on values strictly between 5,000,000 and 2,000,000,000, which it never makes,
# so that the failures here are found by fast-check.
TS = """
// requires: len(xs) > 0
// ensures: result >= xs[0]
// ensures: all(result >= xs[k] for k in range(len(xs)))
export function top(xs: number[]): number {
    let m = xs[0];
    for (const x of xs) { if (x > m) m = x; }
    return m;
}

// ensures: result == len(xs)
export function count(xs: number[]): number {
    let n = 0;
    for (const x of xs) { if (x <= 5000000 || x >= 2000000000) n++; }
    return n;
}

// requires: a >= 0 and b >= 0
// ensures: result >= a
export function add(a: number, b: number): number {
    if (a > 7000000 && a < 2000000000 && b > 30) return a - 1;
    return a + b;
}

// ensures: result == xs[len(xs)]
export function never(xs: number[]): number {
    return 0;
}

// requires: n > 5 and n < 3
// ensures: result == n
export function vacuous(n: number): number {
    return n;
}

// ensures: result == sorted(xs)
export function same(xs: number[]): number[] {
    return xs;
}

// ensures: len(result) == len(s)
// ensures: flag ==> result == s
export function keep(s: string, flag: boolean): string {
    return s;
}
"""

JS = """
/**
 * @param {number[]} xs
 * @param {number} lo
 */
// requires: lo >= 0
// ensures: result >= 0 and result <= len(xs)
function above(xs, lo) {
    let n = 0;
    for (const x of xs) { if (x > lo) n++; }
    return n;
}

/**
 * @param {number} n
 */
// ensures: result >= n
function bump(n) {
    if (n > 9000000 && n < 2000000000) return n - 1;
    return n + 1;
}
"""

OUTSIDE = """
// ensures: result >= 0
export function stamp(n: number): number {
    return Date.now() > n ? 1 : 0;
}
"""


def check(source, name):
    with tempfile.TemporaryDirectory() as d:
        Path(d, name).write_text(source, encoding="utf-8")
        report = project.check_file(d, name, fresh=True, backend="fast-check")
    return {f["name"]: f for f in report["functions"]}


@unittest.skipUnless(FOUND, "fast-check (or node) is not installed")
class FastCheckTool(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ts = check(TS, "unit_fc.ts")
        cls.js = check(JS, "unit_fc.js")

    def test_registered_as_a_test_tool_that_runs_code(self):
        b = next(b for b in backends.REGISTRY if b.name == "fast-check")
        self.assertIs(b, TOOL)
        self.assertTrue(b.adapter and b.executes_code)
        self.assertEqual(b.method, backends.TESTING)
        # it runs the project's code, so it is used only when chosen
        self.assertNotIn("fast-check", [x.name for x, _ in backends.active("typescript", "auto")])
        self.assertIn("fast-check", [x.name for x, _ in backends.active("typescript", "fast-check")])

    def test_correct_function_is_tested_not_proved(self):
        f = self.ts["top"]
        self.assertEqual(f["status"], "tested_no_violation")
        b = f["backend"]
        self.assertEqual(b["tool"], "fast-check")
        self.assertEqual(b["method"], "testing")
        self.assertEqual(b["status"], "tested_no_violation")
        self.assertEqual(b["runs"], TOOL.RUNS)
        self.assertEqual(b["evaluated"], [TOOL.RUNS, TOOL.RUNS])      # each clause, on every input
        self.assertIn("%d inputs" % TOOL.RUNS, b["reason"])
        self.assertIn("not a proof", b["reason"])

    def test_strings_booleans_and_implication(self):
        b = self.ts["keep"]["backend"]
        self.assertEqual((b["tool"], b["status"], b["runs"]), ("fast-check", "tested_no_violation", TOOL.RUNS))

    def test_shrinking_gives_a_minimal_list(self):
        f = self.ts["count"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        self.assertEqual(f["found_by"], "fast-check")
        item = f["backend"]["failures"][0]
        xs = item["inputs"]["xs"]
        self.assertEqual(len(xs), 1, xs)                    # one element is enough to break it
        self.assertEqual(xs, [5000001])                     # and the smallest one that does
        self.assertGreater(item["shrinks"], 0)
        self.assertEqual(item["replay"], "failed")
        # the input genuinely violates `result == len(xs)`: the function leaves this element out
        self.assertTrue(5000000 < xs[0] < 2000000000)
        run = f["universal"]["failures"][0]
        self.assertEqual(run["inputs"], {"xs": xs})
        self.assertEqual(run["outcome"], "returns 0")
        self.assertEqual(run["clause"], "result == len(xs)")

    def test_two_parameters_with_a_precondition(self):
        f = self.ts["add"]
        self.assertEqual(f["status"], "counterexample_confirmed")
        got = f["backend"]["failures"][0]["inputs"]
        self.assertEqual(got, {"a": 7000001, "b": 31})
        a, b = got["a"], got["b"]
        self.assertTrue(a >= 0 and b >= 0)                  # satisfies requires
        self.assertTrue(7000000 < a < 2000000000 and b > 30)    # the branch that returns a - 1 < a

    def test_clause_never_evaluated_is_not_a_pass(self):
        f = self.ts["never"]
        self.assertNotIn(f["status"], ("tested_no_violation", "tool_proved", "bounded_proof", "bounded_no_violation"))
        self.assertEqual(f["backend"]["status"], "inconclusive")
        self.assertIn("could not be evaluated", f["backend"]["reason"])

    def test_precondition_nothing_satisfies_is_not_a_pass(self):
        f = self.ts["vacuous"]
        self.assertNotEqual(f["status"], "tested_no_violation")
        self.assertEqual(f["backend"]["status"], "inconclusive")

    def test_contract_that_cannot_be_stated_is_not_checked(self):
        f = self.ts["same"]
        self.assertNotEqual((f.get("backend") or {}).get("tool"), "fast-check")
        self.assertNotIn(f["status"], ("tool_proved", "bounded_proof", "bounded_no_violation"))
        spec = {"requires": [], "ensures": ["result == sorted(xs)"]}
        self.assertIsNone(TOOL.check(TS, "typescript", "same", spec, {}))
        # a clause is never dropped: one unreadable clause among readable ones refuses the whole contract
        spec = {"requires": [], "ensures": ["len(result) == len(xs)", "result == sorted(xs)"]}
        self.assertIsNone(TOOL.check(TS, "typescript", "same", spec, {}))
        self.assertIsNone(TOOL.check(TS, "typescript", "same", {"requires": ["sorted(xs) == xs"], "ensures": ["len(result) == len(xs)"]}, {}))

    def test_source_that_reaches_outside_is_not_run(self):
        f = check(OUTSIDE, "unit_out.ts")["stamp"]
        self.assertIsNone(f.get("backend"))
        self.assertNotEqual(f["status"], "tested_no_violation")
        self.assertIsNone(TOOL.check(OUTSIDE, "typescript", "stamp", {"requires": [], "ensures": ["result >= 0"]}, {}))

    def test_javascript_with_jsdoc_types(self):
        ok = self.js["above"]
        self.assertEqual(ok["status"], "tested_no_violation")
        self.assertEqual((ok["backend"]["tool"], ok["backend"]["status"]), ("fast-check", "tested_no_violation"))
        bad = self.js["bump"]
        self.assertEqual(bad["status"], "counterexample_confirmed")
        n = bad["backend"]["failures"][0]["inputs"]["n"]
        self.assertEqual(n, 9000001)
        self.assertTrue(9000000 < n < 2000000000)           # where it returns n - 1, which is below n

    def test_node_may_read_only_the_work_folder_and_the_packages(self):
        found = TOOL.packages()
        with tempfile.TemporaryDirectory() as work:
            argv = TOOL.command(os.path.join(work, "unit.ts"), work, found)
        self.assertIn("--permission", argv)
        reads = sorted(a.split("=", 1)[1] for a in argv if a.startswith("--allow-fs-read="))
        packages = [os.path.realpath(p) for p in [found["folder"]] + found["needs"]]
        self.assertEqual(reads, sorted([os.path.realpath(work)] + packages))
        self.assertEqual([os.path.basename(p) for p in packages], ["fast-check", "pure-rand"])
        self.assertFalse([a for a in argv if a.startswith("--allow") and not a.startswith("--allow-fs-read=")])


if __name__ == "__main__":
    unittest.main()
