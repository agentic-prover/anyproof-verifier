"""Go has no proof method here: its contracts are tested on generated inputs, and say so."""
import shutil
import unittest

GO_FILE = """package mathx

import "sort"

// requires: lo <= hi
// ensures: lo <= result && result <= hi
// ensures: (x < lo || x > hi) || result == x
func Clamp(x, lo, hi int) int {
	if x < lo {
		return lo
	}
	if x > hi {
		return hi
	}
	return x
}

// requires: len(xs) > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
func MaxOf(xs []int) int {
	best := xs[0]
	for _, x := range xs {
		if x > best {
			best = x
		}
	}
	return best
}

// Wrong only when every element is negative.
// requires: len(xs) > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
func MaxWrong(xs []int) int {
	best := 0
	for _, x := range xs {
		if x > best {
			best = x
		}
	}
	return best
}

// requires: n >= 0
// ensures: result == xs[n]
func At(xs []int32, n int) int32 {
	return xs[n]
}

// Sorts in place: the clause compares the list afterwards with the list at entry.
// ensures: len(xs) == len(old(xs))
// ensures: forall(k, 1, len(xs), xs[k - 1] <= xs[k])
func Sorted(xs []int) {
	sort.Ints(xs)
}

// ensures: result == a + b
func Add32(a, b int32) int32 {
	return a + b
}
"""

GO_SHAPES = """package shapes

import "errors"

type Stack struct{ items []int }

// ensures: result >= 0
func (s *Stack) Size() int {
	return len(s.items)
}

// ensures: result == x
func Same[T any](x T) T {
	return x
}

// requires: b != 0
// ensures: result == tdiv(a, b)
func Div(a, b int) (int, error) {
	if b == 0 {
		return 0, errors.New("division by zero")
	}
	return a / b, nil
}

// Declines every input below 10: those are not failures.
// ensures: result == a - 10
func Above(a int64) (int64, error) {
	if a < 10 {
		return 0, errors.New("too small")
	}
	return a - 10, nil
}

// ensures: result == a
func Pair(a int) (int, int) {
	return a, a
}

// The clause cannot be evaluated when xs is empty: that is not a pass.
// ensures: result == xs[0]
func First(xs []int) int {
	if len(xs) == 0 {
		return 0
	}
	return xs[0]
}

// ensures: result >= 0
// ensures: result == (a if a > 0 else 0)
func Positive(a int) int {
	if a > 0 {
		return a
	}
	return 0
}
"""

GO_OUTSIDE = """package main

import "os"

// ensures: result >= 0
func Count(n int) int {
	os.Remove("x")
	return n * n
}
"""

GO_GROUP = """package main

import (
	"fmt"
	"os/exec"
)

// ensures: len(result) >= 0
func Name(n int) string {
	exec.Command("true")
	return fmt.Sprint(n)
}
"""


@unittest.skipUnless(shutil.which("go"), "go is not installed")
class GoIsTested(unittest.TestCase):

    def functions(self, text):
        from ap.engine import project
        report = project.traced_report(text, "go", project.source_specs(text, "go"), 4000)
        return {f["name"]: f for f in report["functions"]}

    def test_contracts_are_tested(self):
        got = self.functions(GO_FILE)
        self.assertEqual({n: f["status"] for n, f in got.items()}, {
            "Clamp": "tested_no_violation", "MaxOf": "tested_no_violation", "MaxWrong": "counterexample_confirmed",
            "At": "counterexample_confirmed", "Sorted": "tested_no_violation", "Add32": "counterexample_confirmed"})
        for name in ("Clamp", "MaxOf", "Sorted"):
            self.assertIn("not a proof", got[name]["reason"])
            self.assertIn("no proof method", got[name]["reason"])
            self.assertGreater(got[name]["universal"]["tested"]["ran"], 20)

    def test_a_failure_is_a_real_input(self):
        got = self.functions(GO_FILE)
        fail = got["MaxWrong"]["universal"]["failures"][0]
        xs = fail["inputs"]["xs"]
        self.assertTrue(xs and all(x < 0 for x in xs))      # only an all-negative list breaks it
        self.assertEqual(fail["outcome"], "returns 0")
        self.assertIn("exists", fail["clause"])

    def test_a_panic_is_a_failure(self):
        fail = self.functions(GO_FILE)["At"]["universal"]["failures"][0]
        self.assertGreaterEqual(fail["inputs"]["n"], len(fail["inputs"]["xs"]))     # allowed by requires, outside the slice
        self.assertIn("index out of range", fail["outcome"])
        self.assertIsNone(fail["clause"])

    def test_a_clause_is_about_integers_not_words(self):
        # a + b wraps in int32; the clause is evaluated without wrapping, so the wrap is found
        fail = self.functions(GO_FILE)["Add32"]["universal"]["failures"][0]
        total = fail["inputs"]["a"] + fail["inputs"]["b"]
        self.assertFalse(-2 ** 31 <= total < 2 ** 31)

    def test_what_is_not_tested(self):
        got = self.functions(GO_SHAPES)
        self.assertEqual({n: f["status"] for n, f in got.items()}, {
            "Stack.Size": "unsupported", "Same": "tested_no_violation", "Div": "tested_no_violation",
            "Above": "tested_no_violation", "Pair": "unsupported", "First": "unsupported",
            "Positive": "tested_no_violation"})
        self.assertIn("Not tested", got["Stack.Size"]["reason"])
        self.assertIn("type parameters T = int and no others", got["Same"]["reason"])
        self.assertIn("(int, int)", got["Pair"]["reason"])
        self.assertIn("could not be evaluated", got["First"]["reason"])
        # the clause Go cannot express is named as not evaluated, next to the pass
        self.assertIn("not evaluated", got["Positive"]["reason"])
        self.assertTrue(got["Positive"]["universal"]["tested"]["unread"])

    def test_nothing_that_reaches_outside_is_run(self):
        for text, name in ((GO_OUTSIDE, "Count"), (GO_GROUP, "Name")):
            got = self.functions(text)
            self.assertEqual(got[name]["status"], "unsupported")
            self.assertIn("not run on generated inputs", got[name]["reason"])

    def test_the_import_gate_does_not_depend_on_layout(self):
        from ap.engine import langtest
        from ap.engine.langplugins import go
        text = 'package p\nimport /* x */ (\n\tf "fmt"; o `os`)\n// ensures: result == n\nfunc Id(n int) int { return n }\n'
        fn = go.LANGUAGE.functions(text)[0]
        self.assertIn('imports "os"', go.LANGUAGE.gate(text, fn))
        # the function does not use it and is run without it; one that does is not run, whatever the package is called here
        self.assertEqual(langtest.test(go.LANGUAGE, text, "Id", {"ensures": ["result == n"]}).get("ran"), 200)
        for body in ("o.Exit(n); return n", "o . Exit(n); return n", "defer o.\nExit(n); return n", "return help(n)"):
            uses = text.replace("return n", body) + "func help(n int) int { o.Remove(\"x\"); return n }\n"
            got = langtest.test(go.LANGUAGE, uses, "Id", {"ensures": ["result == n"]})
            self.assertIn("os", got.get("skipped", ""), (body, got))
        self.assertIn("skipped", langtest.test(go.LANGUAGE, text.replace("o `os`", ". `os`").replace("return n", "Exit(n); return n"), "Id", {}))

    def test_signatures(self):
        from ap.engine.langplugins import go
        text = ('package p\n\n// func Hidden(a int) int {\nfunc Sum(a, b int, xs [][]int64, f float64) (total int64, err error) {\n'
                '\treturn 0, nil\n}\nfunc (p *P) M(a int) {}\nfunc V(xs ...int) int { return 0 }\n')
        got = {f["name"]: f for f in go.LANGUAGE.functions(text)}
        self.assertEqual(sorted(got), ["P.M", "Sum", "V"])
        self.assertEqual(got["Sum"]["params"], [("a", "int"), ("b", "int"), ("xs", "[][]int64"), ("f", "float64")])
        self.assertEqual((got["Sum"]["line"], got["Sum"]["ret"]), (4, "int64"))
        self.assertEqual([go.LANGUAGE.kind(t) for _, t in got["Sum"]["params"]], ["int", "int", "list:list:int", "float"])
        self.assertIsNone(got["P.M"]["params"][0][1])
        self.assertEqual((go.LANGUAGE.kind(got["V"]["params"][0][1]), got["V"]["go"]["spread"]), ("list:int", True))


if __name__ == "__main__":
    unittest.main()
