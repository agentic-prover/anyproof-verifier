"""testing/quick as an AnyProof method: Go functions tested against their written contract."""
import os
import tempfile
import unittest

from ap.engine import langtest, project
from ap.engine.toolplugins import testing_quick

SOURCE = """package main

// requires: lo <= hi
// ensures: result >= lo && result <= hi
func clamp(x int, lo int, hi int) int {
	if x < lo {
		return lo
	}
	if x > hi {
		return hi
	}
	return x
}

// ensures: result >= a && result >= b
func wrongMax(a int64, b int64) int64 {
	if a > b {
		return a
	}
	return a
}

// ensures: result == (x == 2147483647)
func top(x int32) bool {
	return x+1 < x && x > 5 && x != 2147483647
}

// ensures: result >= 0
func absolute(x int) int {
	if x < 0 {
		return -x
	}
	return x
}

// ensures: result == xs[0]
func first(xs []int) int {
	return xs[0]
}

// ensures: forall(k, 0, len(xs), result >= xs[k])
func largest(xs []int) int {
	m := 0
	for i, x := range xs {
		if i == 0 || x > m {
			m = x
		}
	}
	return m
}

// ensures: len(result) <= len(s)
func same(s string) string {
	return s
}

// requires: x > 5 && x < 5
// ensures: result == x
func never(x int) int {
	return x
}

// ensures: result == cube(x)
func unknown(x int) int {
	return x * x * x
}
"""

OUTSIDE = """package main

import "os"

// ensures: result == x
func f(x int) int {
	os.Remove("x")
	return x
}
"""

RETYPED = """package main

type int = uint8

// ensures: result >= 0
func f(x int) int {
	return x
}
"""

# a file that asks whether it is being tested, one that takes a name of the test program, and one that takes a name its clauses use
TELLS = """package main

import "testing"

// ensures: result == x
func f(x int) int {
	if testing.Testing() {
		return x
	}
	return 0
}
"""

TAKES = """package main

func TestContract(t int) {
}

// ensures: result == x
func f(x int) int {
	return x
}
"""

LENGTH = """package main

func len(s string) int {
	return 1
}

// ensures: len(result) == 1
func f(s string) string {
	return s
}
"""


def check(text):
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "unit.go"), "w", encoding="utf-8") as fh:
            fh.write(text)
        report = project.check_file(d, "unit.go", fresh=True, backend="testing-quick")
    return {f["name"]: f for f in report["functions"]}


@unittest.skipUnless(testing_quick.BACKEND.detect(), "testing/quick is not installed")
class TestingQuickTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = check(SOURCE)

    def failing(self, name):
        """The input the tool itself reports (AnyProof's own tester may find the failure first), confirmed on the real function."""
        spec = project.source_specs(SOURCE, "go")[name]
        got = testing_quick.BACKEND.check(SOURCE, "go", name, spec, {})
        self.assertEqual(got["status"], "potential_counterexample", got)
        inputs = got["failures"][0]["inputs"]
        self.assertTrue(langtest.test(langtest.LANGUAGES["go"], SOURCE, name, spec, given=[list(inputs.values())])["failure"], got)
        return inputs

    def test_a_correct_function_is_tested(self):
        for name in ("clamp", "largest", "same"):
            f = self.got[name]
            self.assertEqual(f["status"], "tested_no_violation", f)
            self.assertEqual(f["backend"]["tool"], "testing-quick")
            self.assertIn("not a proof", f["reason"])

    def test_wrong_functions_are_found(self):
        x = self.failing("wrongMax")
        self.assertLess(x["a"], x["b"])
        self.assertEqual(self.failing("first"), {"xs": []})

    def test_the_ends_of_the_types_are_tried(self):
        self.assertEqual(self.failing("top"), {"x": 2147483647})
        self.assertEqual(self.failing("absolute"), {"x": -2 ** 63})

    def test_what_cannot_be_stated_or_run_is_not_a_pass(self):
        for name in ("never", "unknown"):
            self.assertIn(self.got[name]["status"], ("unsupported", "inconclusive"), self.got[name])
        for text in (OUTSIDE, RETYPED, TELLS, TAKES, LENGTH):
            got = testing_quick.BACKEND.check(text, "go", "f", project.source_specs(text, "go")["f"], {})
            self.assertIn((got or {}).get("status"), (None, "inconclusive"), got)


if __name__ == "__main__":
    unittest.main()
