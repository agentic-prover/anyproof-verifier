"""WebAssembly text files are tested against their contracts in wasmtime; there is no proof method, and the result says so."""
import unittest

WASM = r"""(module
  (memory 1)
  (data (i32.const 8) "\05")
  (global $count (mut i32) (i32.const 0))

  ;; requires: lo <= hi
  ;; ensures: result >= lo && result <= hi
  ;; ensures: (x >= lo && x <= hi) ==> result == x
  (func $clamp (export "clamp") (param $x i32) (param $lo i32) (param $hi i32) (result i32)
    (if (i32.lt_s (local.get $x) (local.get $lo)) (then (return (local.get $lo))))
    (if (i32.gt_s (local.get $x) (local.get $hi)) (then (return (local.get $hi))))
    (local.get $x))

  ;; ensures: result >= a && result >= b
  (func (export "max_unsigned") (param $a i32) (param $b i32) (result i32)
    (select (local.get $a) (local.get $b) (i32.gt_u (local.get $a) (local.get $b))))

  ;; ensures: result == a + b
  (func $add (export "add") (param $a i32) (param $b i32) (result i32)
    (i32.add (local.get $a) (local.get $b)))

  ;; ensures: result == a + b
  (func $add64 (param $a i64) (param $b i64) (result i64)
    (i64.add (local.get $a) (local.get $b)))
  (export "add64" (func $add64))

  ;; ensures: result == tdiv(a, b)
  (func (export "div") (param $a i32) (param $b i32) (result i32)
    (i32.div_s (local.get $a) (local.get $b)))

  ;; requires: b != 0
  ;; ensures: result == tdiv(a, b)
  (func (export "div_nonzero") (param $a i32) (param $b i32) (result i32)
    (i32.div_s (local.get $a) (local.get $b)))

  ;; requires: n >= 0 && n <= 1000
  ;; ensures: result * 2 == n * (n + 1)
  ;; ensures: forall(k, 0, n, k < result + 1)
  (func (export "sum") (param $n i32) (result i32) (local $s i32)
    (block $out
      (loop $again
        (br_if $out (i32.eqz (local.get $n)))
        (local.set $s (i32.add (local.get $s) (local.get $n)))
        (local.set $n (i32.sub (local.get $n) (i32.const 1)))
        (br $again)))
    (local.get $s))

  ;; ensures: result == 1
  (func (export "first_call") (result i32)
    (global.set $count (i32.add (global.get $count) (i32.const 1)))
    (i32.store (i32.const 100) (i32.add (i32.load (i32.const 100)) (i32.const 1)))
    (i32.mul (global.get $count) (i32.load (i32.const 100))))

  ;; requires: at >= 0
  ;; ensures: result >= 0 && result <= 5
  (func (export "peek") (param $at i32) (result i32)
    (i32.load8_u (local.get $at)))

  ;; requires: n > 0
  ;; ensures: result > 0
  (func (export "never") (param $n i32) (result i32)
    (if (i32.eq (local.get $n) (i32.const 3)) (then (unreachable)))
    (local.get $n))

  ;; requires: n >= 0
  ;; ensures: result >= 0
  (func $deep (export "deep") (param $n i32) (result i32)
    (call $deep (i32.add (local.get $n) (i32.const 1))))

  ;; ensures: result == 0
  (func (export "spin") (param $n i32) (result i32)
    (loop $l (br $l)) (i32.const 0))

  ;; ensures: result[0] == b && result[1] == a
  (func (export "swap") (param $a i32) (param $b i64) (result i64 i32)
    (local.get $b) (local.get $a))

  ;; ensures: result == 2 * x
  (func (export "twice") (param $x f64) (result f64)
    (f64.add (local.get $x) (local.get $x)))

  ;; ensures: result == x + 0.1
  (func (export "tenth") (param $x f64) (result f64)
    (f64.add (local.get $x) (f64.const 0.1)))

  ;; ensures: result == x % 4294967296
  (func (export "zero_extend") (param $x i32) (result i64)
    (i64.extend_i32_u (local.get $x)))

  ;; ensures: result == p0 * 2
  (func (export "unnamed") (param i32) (result i64)
    (i64.mul (i64.extend_i32_s (local.get 0)) (i64.const 2)))

  ;; ensures: result == 0
  (func $hidden (param $n i32) (result i32) (i32.const 0))

  ;; ensures: result == result
  (func (export "shadow") (param $result i32) (result i32) (i32.const 0))

  ;; ensures: result == 0
  (func (export "vector") (param $v v128) (result i32) (i32.const 0))

  ;; ensures: result == 0
  (func (export "nothing") (param $n i32))

  ;; requires: n > 5 && n < 3
  ;; ensures: result == 7
  (func (export "nobody") (param $n i32) (result i32) (i32.const 0))

  ;; ensures: tdiv(1, 0) == result
  (func (export "no_value") (param $n i32) (result i32) (i32.const 0))

  (; the next one is a comment
  ;; ensures: result == 1
  (func (export "commented") (result i32) (i32.const 0))
  ;)
)
"""

OUTSIDE = r"""(module
  (import "env" "now" (func $now (result i32)))
  ;; ensures: result >= 0
  (func (export "asks") (param $n i32) (result i32) (call $now)))
"""

# the same, written so that a pattern on the text does not see it
OUTSIDE_HIDDEN = r"""(module
  ( (; hidden ;) import "env" "now" (func $now (result i32)))
  ;; ensures: result == n
  (func (export "asks") (param $n i32) (result i32) (local.get $n)))
"""

INVALID = r"""(module
  ;; ensures: result == n
  (func (export "bad") (param $n i32) (result i32) (local.get $n) (i64.const 1)))
"""

SAME_LINE = r"""(module
  ;; ensures: result == 1
  (func (export "one") (result i32) (i32.const 1)) (func (export "two") (result i32) (i32.const 2)))
"""


def installed():
    from ap.engine.backends import find_tool
    return bool(find_tool("wasmtime-python"))


def run_file(text):
    from ap.engine import project
    report = project.traced_report(text, "wasm", project.source_specs(text, "wasm"), 4000)
    return {f["name"]: f for f in report["functions"]}


@unittest.skipUnless(installed(), "wasmtime (as wasmtime-python) is not installed")
class WasmTested(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.got = run_file(WASM)

    def failure(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        return f["universal"]["failures"][0]

    def test_contracts_and_signatures_are_read(self):
        from ap.engine import langtest, project
        specs = project.source_specs(WASM, "wasm")
        self.assertEqual(specs["clamp"], {"requires": ["lo <= hi"], "ensures": [
            "result >= lo && result <= hi", "(x >= lo && x <= hi) ==> result == x"]})
        self.assertEqual(specs["add64"], {"ensures": ["result == a + b"]})
        fns = {f["name"]: f for f in langtest.LANGUAGES["wasm"].functions(WASM)}
        self.assertEqual(fns["clamp"]["line"], 9)
        self.assertEqual(fns["swap"]["params"], [("a", "i32"), ("b", "i64")])
        self.assertNotIn("commented", fns)

    def test_correct_functions_are_tested_not_proved(self):
        for name in ("clamp", "sum", "swap", "twice", "zero_extend", "unnamed"):
            f = self.got[name]
            self.assertEqual(f["status"], "tested_no_violation", f)
            self.assertIn("not a proof", f["reason"])
            self.assertEqual(f["universal"]["tested"]["unread"], [])
            self.assertGreater(f["universal"]["tested"]["ran"], 50)

    def test_numbers_are_read_as_signed(self):
        fail = self.failure("max_unsigned")
        a, b = fail["inputs"]["a"], fail["inputs"]["b"]
        self.assertNotEqual(a < 0, b < 0)               # only opposite signs tell the two readings apart
        self.assertEqual(fail["outcome"], "returns %d" % min(a, b))

    def test_wraparound_is_a_contract_violation_in_both_widths(self):
        for name, bits in (("add", 32), ("add64", 64)):
            fail = self.failure(name)
            exact = fail["inputs"]["a"] + fail["inputs"]["b"]
            self.assertFalse(-(2 ** (bits - 1)) <= exact < 2 ** (bits - 1))
            self.assertEqual(fail["outcome"], "returns %d" % ((exact + 2 ** (bits - 1)) % 2 ** bits - 2 ** (bits - 1)))
            self.assertEqual(fail["clause"], "result == a + b")

    def test_traps_are_failures(self):
        fail = self.failure("div")
        i = fail["inputs"]
        self.assertTrue(i["b"] == 0 or (i["a"], i["b"]) == (-2 ** 31, -1), i)
        self.assertIsNone(fail["clause"])
        self.assertRegex(fail["outcome"], "integer (division by zero|overflow)")
        self.assertEqual(self.failure("never")["inputs"], {"n": 3})
        self.assertIn("unreachable", self.failure("never")["outcome"])
        self.assertIn("stack overflow", self.failure("deep")["outcome"])
        fail = self.failure("peek")
        self.assertGreaterEqual(fail["inputs"]["at"], 65536)
        self.assertIn("memory out of bounds", fail["outcome"])

    def test_the_one_overflow_of_division_is_found_when_given(self):
        from ap.engine import langtest, project
        spec = project.source_specs(WASM, "wasm")["div_nonzero"]
        got = langtest.test(langtest.LANGUAGES["wasm"], WASM, "div_nonzero", spec, given=[[7, -2], [-2 ** 31, -1]])
        self.assertEqual(got["failure"]["inputs"], {"a": -2 ** 31, "b": -1})
        self.assertIn("integer overflow", got["failure"]["outcome"])
        # a given value outside the type is not run at all, and is not changed into another one
        got = langtest.test(langtest.LANGUAGES["wasm"], WASM, "div_nonzero", spec, given=[[2 ** 31, 1]])
        self.assertEqual((got["ran"], got["failure"]), (0, None))

    def test_memory_and_globals_are_fresh_for_each_call(self):
        self.assertEqual(self.got["first_call"]["status"], "tested_no_violation", self.got["first_call"])

    def test_clauses_are_exact(self):
        self.assertEqual(self.failure("tenth")["clause"], "result == x + 0.1")     # a rounded sum is not the sum

    def test_a_call_without_end_is_not_a_result(self):
        f = self.got["spin"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("did not finish", f["reason"])

    def test_what_cannot_be_called_or_said_is_unsupported(self):
        for name, why in (("$hidden", "not exported"), ("shadow", "cannot use this name"), ("vector", "type of v"),
                          ("nothing", "has none"), ("nobody", "no generated input"), ("no_value", "could not be evaluated")):
            f = self.got[name]
            self.assertEqual(f["status"], "unsupported", f)
            self.assertIn(why, f["reason"])

    def test_modules_with_imports_are_not_run(self):
        for text in (OUTSIDE, OUTSIDE_HIDDEN):
            f = run_file(text)["asks"]
            self.assertEqual(f["status"], "unsupported", f)
            self.assertIn("not run on generated inputs", f["reason"])

    def test_an_invalid_module_and_a_contract_that_could_belong_to_two_functions(self):
        f = run_file(INVALID)["bad"]
        self.assertEqual(f["status"], "unsupported", f)
        self.assertIn("not valid", f["reason"])
        got = run_file(SAME_LINE)
        self.assertEqual(got["one"]["status"], "tested_no_violation")
        self.assertEqual(got["two"]["status"], "unsupported")


class WasmText(unittest.TestCase):
    def test_reading_the_text_format(self):
        from ap.engine.langplugins import wasm
        text = '(func (export "a)b") (param i32 i64) (result i32) (; (; ( ;) ;) i32.const 0) ;; )\n(func $g)'
        a, b = wasm.function_list(text)
        self.assertEqual((a["exports"], a["params"], a["results"]), (["a)b"], [(None, "i32"), (None, "i64")], ["i32"]))
        self.assertEqual((b["id"], b["line"]), ("$g", 2))
        for bad in ("(func", "(func))", "(; (func)", "(module) (module)"):
            with self.assertRaises(SyntaxError, msg=bad):
                wasm.function_list(bad)


if __name__ == "__main__":
    unittest.main()
