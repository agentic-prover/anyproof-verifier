"""Go's built-in fuzzer as a chosen method: a test, never a proof; a failure only after AnyProof's own run."""
import os
import shutil
import tempfile
import unittest

from ap.engine import project
from ap.engine.toolplugins import go_fuzz

PASSING = """package mathx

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

// AnyProof's own generator makes no integer above 2147483647, so it has no input for this one.
// requires: x > 4000000000
// ensures: result > 0
func Big(x int64) int64 {
	return x / 2
}

// The clause language's conditional has no Go form: the contract cannot be stated for the harness.
// ensures: result == (a if a > b else b)
func Larger(a, b int) int {
	if a > b {
		return a
	}
	return b
}

// A list of strings is not a fuzz argument this adapter decodes.
// ensures: result == len(xs)
func Count(xs []string) int {
	return len(xs)
}
"""

FAILING = """package bugs

// Wrong on exactly one string. The four bytes are compared one by one, each its own branch.
// ensures: result >= 0
func Magic(s string) int {
	if len(s) == 4 && s[0] == 'F' && s[1] == 'U' && s[2] == 'Z' && s[3] == 'Z' {
		return -1
	}
	return len(s)
}

// Wrong on exactly one list.
// ensures: result == len(xs)
func Triple(xs []int32) int {
	if len(xs) == 3 {
		if xs[0] == 7 {
			if xs[1] == -3 {
				if xs[2] == 9 {
					return 0
				}
			}
		}
	}
	return len(xs)
}
"""

NOT_TEXT = """package raw

// Wrong only on strings that start with two bytes that are not UTF-8.
// ensures: result >= 0
func Bytes(s string) int {
	if len(s) > 1 && s[0] == 0xff && s[1] == 0xfe {
		return -1
	}
	return len(s)
}
"""

OUTSIDE = """package outside

import "os"

// ensures: result >= 0
func Size(name string) int {
	b, _ := os.ReadFile(name)
	return len(b)
}
"""


def check(source, budget, backend="go-fuzz"):
    old = os.environ.get("ANYPROOF_GO_FUZZTIME")
    os.environ["ANYPROOF_GO_FUZZTIME"] = budget
    try:
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "unit.go"), "w", encoding="utf-8") as fh:
                fh.write(source)
            report = project.check_file(d, "unit.go", fresh=True, backend=backend)
    finally:
        if old is None:
            os.environ.pop("ANYPROOF_GO_FUZZTIME", None)
        else:
            os.environ["ANYPROOF_GO_FUZZTIME"] = old
    assert not report.get("error"), report.get("error")
    return {f["name"]: f for f in report["functions"]}


class Reading(unittest.TestCase):
    """The parts that read what Go wrote; no tool is run."""

    def test_list_decoding_is_the_inverse_of_the_seed_encoding(self):
        for xs in ([], [0], [-1, 1], [7, -3, 9], [2 ** 63 - 1, -(2 ** 63)], [300, -300, 2 ** 31]):
            self.assertEqual(go_fuzz.varints(go_fuzz.encode(xs)), xs)
        self.assertEqual(go_fuzz.varints(b"\x0e\x05\x12"), [7, -3, 9])
        self.assertEqual(go_fuzz.varints(b"\x0e\x80"), [7])              # an incomplete encoding ends the list
        self.assertEqual(go_fuzz.varints(b"\x8e\x00\x05"), [7, -3])      # a longer encoding of the same number
        self.assertEqual(go_fuzz.varints(b"\xff" * 10 + b"\x02"), [])    # more than 64 bits
        self.assertEqual(go_fuzz.wrap(2 ** 31, "int32"), -(2 ** 31))
        self.assertEqual(go_fuzz.wrap(-(2 ** 31) - 1, "int32"), 2 ** 31 - 1)

    def test_corpus_file(self):
        text = ('go test fuzz v1\nint(-5)\nint64(9223372036854775807)\nrune(\'a\')\nrune(\'\\n\')\nint32(-7)\n'
                'bool(true)\nstring("a\\"b\\x00\\u00e9\\n")\n[]byte("\\x0e\\x05\\x12\\xff")\nfloat64(-2.5)\n'
                'math.Float64frombits(0x3ff8000000000000)\n')
        self.assertEqual(go_fuzz.corpus(text), [-5, 2 ** 63 - 1, 97, 10, -7, True, 'a"b\x00\u00e9\n',
                                                b"\x0e\x05\x12\xff", -2.5, 1.5])
        for bad in ("int(5)\n", "go test fuzz v1\nuint(5)\n", 'go test fuzz v1\nstring("\\q")\n', "go test fuzz v2\nint(1)\n"):
            with self.assertRaises(go_fuzz.Unparsed):
                go_fuzz.corpus(bad)
        with self.assertRaises(UnicodeError):       # a string that is not text is not turned into one
            go_fuzz.corpus('go test fuzz v1\nstring("\\xff\\xfe")\n')

    def test_refusals_without_running(self):
        b = go_fuzz.BACKEND
        self.assertEqual(b.name, "go-fuzz")
        self.assertTrue(b.executes_code)
        spec = {"requires": [], "ensures": ["result >= 0"]}
        self.assertIsNone(b.check(OUTSIDE, "go", "Size", spec, {}))                  # reaches the file system
        self.assertIsNone(b.check(PASSING, "go", "Count", {"ensures": ["result == len(xs)"]}, {}))
        self.assertIsNone(b.check(PASSING, "go", "Larger", {"ensures": ["result == (a if a > b else b)"]}, {}))
        self.assertIsNone(b.check(PASSING, "go", "Clamp", dict(spec, raises={"ValueError": "lo > hi"}), {}))
        self.assertIsNone(b.check("package p\n\nfunc Zero() int {\n\treturn 0\n}\n", "go", "Zero", spec, {}))
        self.assertIsNone(b.check(PASSING, "go", "Clamp", {}, {}))
        os.environ["ANYPROOF_GO_FUZZTIME"] = "forever"
        try:
            self.assertEqual(b.check(PASSING, "go", "Big", {"requires": ["x > 4000000000"], "ensures": ["result > 0"]},
                                     {})["status"], "inconclusive")
        finally:
            os.environ.pop("ANYPROOF_GO_FUZZTIME")


@unittest.skipUnless(shutil.which("go") and go_fuzz.BACKEND.detect(), "go is not installed")
class Fuzzing(unittest.TestCase):
    def test_passing_functions_are_tested_not_proved(self):
        fs = check(PASSING, "3s")
        clamp, big = fs["Clamp"], fs["Big"]
        # AnyProof's own tester passed Clamp first; the fuzzer's passing run is kept beside it
        self.assertEqual(clamp["status"], "tested_no_violation")
        self.assertEqual(clamp["backend"]["tool"], "go-fuzz")
        self.assertEqual(clamp["backend"]["method"], "testing")
        self.assertEqual(clamp["backend"]["status"], "tested_no_violation")
        self.assertGreater(clamp["backend"]["executions"], 200)
        self.assertIn("not deterministic", clamp["backend"]["reason"])
        self.assertIn("not a proof", clamp["backend"]["reason"])
        self.assertIn("%d executions" % clamp["backend"]["executions"], clamp["backend"]["reason"])
        self.assertIn("not a proof", clamp["reason"])
        # the own tester had no input for Big: here the fuzzer's result is the function's status
        self.assertEqual(big["status"], "tested_no_violation")
        self.assertEqual(big["engine_status"], "unsupported")
        self.assertEqual(big["backend"]["tool"], "go-fuzz")
        self.assertGreater(big["backend"]["executions"], 0)
        self.assertIn("go-fuzz", big["reason"])
        self.assertIn("not a proof", big["reason"])
        # a contract or a signature the harness cannot state: nothing from this tool
        for name in ("Larger", "Count"):
            self.assertNotEqual((fs[name].get("backend") or {}).get("tool"), "go-fuzz", name)
            self.assertNotIn("go-fuzz", fs[name].get("reason") or "", name)

    def test_values_that_random_inputs_miss(self):
        alone = check(FAILING, "3s", backend="auto")
        for name in ("Magic", "Triple"):        # 200 generated inputs each: no failure seen
            self.assertEqual(alone[name]["status"], "tested_no_violation", name)
        fs = check(FAILING, "40s")              # the budget is an upper limit: fuzzing stops at the failure
        magic, triple = fs["Magic"], fs["Triple"]
        for f in (magic, triple):
            self.assertEqual(f["status"], "counterexample_confirmed", f.get("reason"))
            self.assertEqual(f["found_by"], "go-fuzz")
            self.assertEqual(f["backend"]["failures"][0]["replay"], "failed")
        s = magic["universal"]["failures"][0]["inputs"]["s"]
        self.assertEqual(s, "FUZZ")             # the one string on which Magic returns -1, against result >= 0
        self.assertEqual(magic["backend"]["failures"][0]["inputs"], {"s": "FUZZ"})
        xs = triple["universal"]["failures"][0]["inputs"]["xs"]
        self.assertEqual(xs, [7, -3, 9])        # the one list on which Triple returns 0, not 3
        self.assertIn("result == len(xs)", triple["backend"]["failures"][0]["what"])

    def test_failure_on_a_string_that_is_not_text_is_not_confirmed(self):
        f = check(NOT_TEXT, "5s")["Bytes"]
        self.assertEqual(f["status"], "potential_counterexample")
        self.assertEqual(f["backend"]["tool"], "go-fuzz")
        item = f["backend"]["failures"][0]
        self.assertNotIn("inputs", item)
        self.assertIn("\\xff\\xfe", item["what"])
        self.assertIn("result >= 0", item["what"])

    def test_failing_seed_is_read_from_the_seed_corpus(self):
        spec = {"requires": [], "ensures": ["result == a + b"]}
        text = "package p\n\nfunc Add32(a, b int32) int32 {\n\treturn a + b\n}\n"
        os.environ["ANYPROOF_GO_FUZZTIME"] = "3s"
        try:
            res = go_fuzz.BACKEND.check(text, "go", "Add32", spec, {})
        finally:
            os.environ.pop("ANYPROOF_GO_FUZZTIME")
        self.assertEqual(res["status"], "potential_counterexample")
        got = res["failures"][0]["inputs"]
        wrapped = (got["a"] + got["b"] + 2 ** 31) % 2 ** 32 - 2 ** 31
        self.assertNotEqual(wrapped, got["a"] + got["b"])       # the 32-bit sum is not the sum


if __name__ == "__main__":
    unittest.main()
