"""Gobra as a plug-in: a total-correctness proof of the function as copied, of the contract as written, with
machine integers, and nothing weaker reported as one. Go's own tester runs first; a tested result is
reopened for the tool that was named."""
import re
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import project
from ap.engine.toolplugins import gobra

SOURCE = '''package demo

const Limit = 1000

// requires: lo <= hi
// ensures: result >= lo && result <= hi
// ensures: (x >= lo && x <= hi) ==> result == x
func Clamp(x, lo, hi int) int {
	if x < lo {
		return lo
	} else if x > hi {
		return hi
	}
	return x
}

// requires: 0 <= a && a <= 1000000 && 0 <= b && b <= 1000000
// ensures: result == a + b
func AddSmall(a int, b int) int {
	return a + b
}

// wraps for large values
// ensures: result == a + b
func AddAny(a int, b int) int {
	return a + b
}

// contradictory requires
// requires: x > 5 && x < 3
// ensures: result == 77
func Never(x int) int {
	return x
}

// requires: 0 <= n && n <= 1000
// ensures: result == n * (n + 1) // 2
func Sum(n int) int {
	total := 0
	// invariant: total * 2 == i * (i - 1) && 1 <= i
	for i := 1; i <= n; i++ {
		total += i
	}
	return total
}

// the same loop without its invariant
// requires: 0 <= n && n <= 1000
// ensures: result == n * (n + 1) // 2
func SumBare(n int) int {
	total := 0
	for i := 1; i <= n; i++ {
		total += i
	}
	return total
}

// ensures: result == all(xs[k] > 0 for k in range(len(xs)))
func AllPositive(xs []int) bool {
	// invariant: forall(k, 0, i, xs[k] > 0)
	for i, x := range xs {
		_ = i
		if x <= 0 {
			return false
		}
	}
	return true
}

// requires: 0 <= i && i < len(s) && s[i] < 100
// ensures: s[i] == old(s[i]) + 1
// ensures: forall(k, 0, len(s), k == i || s[k] == old(s[k]))
func Bump(s []int, i int) {
	s[i]++
}

// the two slices may be the same one
// requires: len(a) > 0 && len(b) > 0
// ensures: b[0] == old(b[0])
func Alias(a []int, b []int) {
	a[0] = 1
}

// requires: b != 0
// ensures: result * b <= a || result * b >= a
func Div(a int, b int) int {
	return a / b
}

// the loop condition wraps on its second evaluation: Gobra alone proves anything here
// ensures: result == 5
func Hole() int {
	x := 1
	// invariant: x > 0
	// decreases: 0
	for x+1 > 0 {
		x = x + (9223372036854775807 - x)
	}
	return x
}

// ensures: result == 0
func Spin(n int) int {
	for n >= 0 {
	}
	return 0
}

// requires: x >= 0
// ensures: result == x
func Down(x int) int {
	if x == 0 {
		return 0
	}
	return 1 + Down(x-1)
}

// never ends for a negative x
// requires: x < 10
// ensures: result == 0
func DownAny(x int) int {
	if x == 0 {
		return 0
	}
	return DownAny(x - 1)
}
'''

MORE = '''package demo

// a helper whose contract is wrong: it must not be believed
// ensures: result > x
func liar(x int) int {
	return x
}

// ensures: result > x
func UseLiar(x int) int {
	return liar(x)
}

// requires: 0 <= x && x <= 100
// ensures: result == 2 * x
func double(x int) int { return x * 2 }

// requires: 0 <= x && x <= 100
// ensures: result == 2 * x + 1
func UseDouble(x int) int { return double(x) + 1 }

// a clause that divides by a parameter
// ensures: result == a // b
func ClauseDiv(a int, b int) int { return 0 }

// a clause that reads outside the slice
// ensures: s[0] == s[0]
func ClauseIndex(s []int) int { return 0 }

// ensures: result == 0
//@ trusted
func Trusted(x int) int { return x }

// ensures: result == 0
func Assumed(x int) int {
	//@ assume false
	/*@ assume x == 0 @*/
	return x
}

// ensures: result == 8
func Shift(x int) int { return 1 << 3 }

// ensures: result == len(s)
func Text(s string) int { return len(s) }

// requires: x < 50
// ensures: result == x
func Narrow(x int) int { return int(int8(x)) }

// requires: x > 0
// ensures: result == 1
func Throws(x int) int {
	if x == 123456 {
		panic("no")
	}
	return 1
}

// ensures: result == x + 1
func Wide(x int32) int64 { return int64(x) + 1 }

// ensures: result == x + 1
func Late(x int32) int64 { return int64(x + 1) }

// ensures: result >= 0
func Skips(n int) int {
	for i := 0; i < 3; i++ {
		if i == 1 {
			continue
		}
	}
	return 0
}

// ensures: result == 1
func Local(x int) int {
	const c = 1
	return c
}

// floor and truncation differ
// requires: x == 0 - 7
// ensures: result == x // 2
func Floor(x int) int { return x / 2 }

// requires: x == 0 - 7
// ensures: result == tdiv(x, 2)
func Trunc(x int) int { return x / 2 }

const (
	A = 7
	B
)

// the second constant repeats the first; 010 is eight
// ensures: result == 18
func Values() int { return B + 010 }

// requires: x == 7 && y == 0 - 2
// ensures: result == 0 - 1
func Rem(x int, y int) int { return x % y }

// two slices may hold the same elements without being the same slice, or be the same
// requires: len(a) == 1 && len(b) == 1 && a[0] == b[0]
// ensures: 1 == 0
func Readers(a []int, b []int) int { return a[0] }

func bump(s []int) int {
	if len(s) > 0 {
		s[0] = 5
	}
	return 1
}

// requires: len(s) > 0 && s[0] == 1
// ensures: s[0] == 1
func ViaCall(s []int) int {
	x := bump(s)
	return x
}

// Go does not say whether s[0] is read before or after the call
// requires: len(s) > 0 && s[0] == 1
// ensures: result == 2
func Order(s []int) int { return s[0] + bump(s) }

var global = 3

// ensures: result == 3
func Global(x int) int { return global }
'''


# what the plug-in itself must answer (without the tester before it, which would find some of these):
# a name -> the source, and words of the reason why nothing is proved, or None for a proof
WANTED = {
    "Clamp": (SOURCE, None), "AddSmall": (SOURCE, None), "Sum": (SOURCE, None), "AllPositive": (SOURCE, None),
    "Down": (SOURCE, None), "Trunc": (MORE, None),
    # machine integers wrap
    "AddAny": (SOURCE, "overflow"), "Div": (SOURCE, "overflow"), "Late": (MORE, "overflow"), "Narrow": (MORE, "overflow"),
    # loops and recursion: a loop condition that wraps, no invariant, no end
    "Hole": (SOURCE, "did not prove"), "SumBare": (SOURCE, "did not prove"), "Spin": (SOURCE, "terminat"),
    "DownAny": (SOURCE, "terminat|overflow"),
    "Never": (SOURCE, "no input meets"), "UseLiar": (MORE, "in liar"), "ClauseIndex": (MORE, "well-formed"),
    # annotations in the user's own comments are not passed on
    "Trusted": (MORE, "did not prove"), "Assumed": (MORE, "did not prove"),
    "Throws": (MORE, "did not prove"), "Floor": (MORE, "did not prove"),
    "Values": (MORE, "did not prove"), "Rem": (MORE, "did not prove"), "Readers": (MORE, "did not prove"),
    "ViaCall": (MORE, "did not prove"),
    "Skips": (MORE, "does not support continue"), "Local": (MORE, "does not support constants"),
}
# functions or contracts that are not given to Gobra at all
OUTSIDE = {"ClauseDiv": MORE, "Shift": MORE, "Text": MORE, "Alias": SOURCE, "Order": MORE, "Global": MORE}


@unittest.skipUnless(gobra.BACKEND.detect(), "Gobra is not installed")
class TestGobra(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        def ask(name):
            source = (WANTED.get(name) or (OUTSIDE.get(name),))[0]
            return name, gobra.BACKEND.check(source, "go", name, specs(source)[name], {})
        with ThreadPoolExecutor(3) as pool:
            cls.got = dict(pool.map(ask, list(WANTED) + list(OUTSIDE)))

    def test_the_answers(self):
        for name, (_, words) in WANTED.items():
            with self.subTest(name):
                got = self.got[name]
                if words is None:
                    self.assertEqual(got["status"], "tool_proved", got)
                    self.assertIn("termination included", got["reason"])
                else:
                    self.assertEqual(got["status"], "inconclusive", got)
                    self.assertRegex(got["reason"], words)

    def test_what_cannot_be_stated_is_not_asked(self):
        for name in OUTSIDE:
            with self.subTest(name):
                self.assertIsNone(self.got[name])

    def check(self, source, name):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "demo.go").write_text(keep(source, name), encoding="utf-8")
            rows = project.check_file(d, "demo.go", fresh=True, backend="gobra")["functions"]
        return next(r for r in rows if r["name"] == name)

    def test_proofs_through_the_project(self):
        for source, name in ((SOURCE, "Bump"), (MORE, "UseDouble"), (MORE, "Wide")):
            with self.subTest(name):
                f = self.check(source, name)
                self.assertEqual(f["status"], "tool_proved", f)
                self.assertEqual(f["backend"]["tool"], "gobra")

    def test_no_proof_through_the_project(self):
        for source, name in ((SOURCE, "AddAny"), (MORE, "Throws"), (MORE, "ClauseDiv")):
            with self.subTest(name):
                f = self.check(source, name)
                self.assertNotEqual(f["status"], "tool_proved", f)
                self.assertNotEqual((f.get("backend") or {}).get("status"), "tool_proved", f)

    def test_a_wrong_function_is_confirmed_by_the_real_run(self):
        source = "package demo\n\n// ensures: result > x\nfunc Same(x int) int {\n\treturn x\n}\n"
        f = self.check(source, "Same")
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        self.assertRegex(gobra.BACKEND.check(source, "go", "Same", {"ensures": ["result > x"]}, {})["reason"], "did not prove")

    def test_an_answer_without_its_two_expected_errors_proves_nothing(self):
        made = gobra.generate(SOURCE, "Clamp", specs(SOURCE)["Clamp"])
        g, spec = gobra.BACKEND, specs(SOURCE)["Clamp"]
        a = "Error at: <unit.go:%d:9> Postcondition might not hold. \nAssertion false might not hold.\n" % made["impossible"]
        b = "Error at: <unit.go:%d:9> Expression may cause integer overflow. \nExpression x + 1\n" % made["wraps"]
        self.assertEqual(g.judge(made, 1, a + b + "Gobra found 2 errors.", "Clamp", spec)["status"], "tool_proved")
        for code, out in ((0, "Gobra found no errors."), (1, a + "Gobra found 1 error."), (1, b + "Gobra found 1 error."),
                          (1, a + b + "Gobra found 3 errors."), (1, a + b), (1, ""), (1, a + b + "Exception\nGobra found 2 errors."),
                          (1, a + b + "Error at: <unit.go:3:1> Something\nelse\nGobra found 3 errors.")):
            self.assertEqual(g.judge(made, code, out, "Clamp", spec)["status"], "inconclusive", out)


def specs(source):
    """name -> contract, read as AnyProof reads it."""
    out, rows = {}, source.split("\n")
    for i, row in enumerate(rows, 1):
        m = re.match(r"func (\w+)", row)
        if m:
            out[m.group(1)] = gobra.written(rows, i) or {}
    return out


def keep(source, name):
    """A file with the function `name`, the functions it calls and their comments."""
    parts = source.split("\n\n")
    text = {re.search(r"^func (\w+)", p, re.M).group(1): p for p in parts if re.search(r"^func \w+", p, re.M)}
    called = [p for n, p in text.items() if n != name and re.search(r"\b%s\(" % n, text[name])]
    return "\n\n".join(["package demo"] + called + [text[name]]) + "\n"


if __name__ == "__main__":
    unittest.main()
