"""Owi as a plug-in tool: symbolic execution of WebAssembly functions, reported as bounded."""
import tempfile
import unittest
from pathlib import Path

from ap.engine import backends, project

OWI = next((b for b in backends.REGISTRY if b.name == "owi"), None)
FOUND = bool(OWI is not None and OWI.adapter and OWI.detect())
POSITIVE = ("tool_proved", "bounded_proof", "bounded_no_violation", "tested_no_violation", "paths_proved")

GOOD = r"""(module $m
  (memory 1)
  (data (i32.const 0) "\01\02\03\04")
  (global $g (mut i32) (i32.const 5))

  ;; requires: a > -2147483648
  ;; ensures: result == abs(a) && result >= 0
  (func $abs (export "abs") (param $a i32) (result i32)
    (if (result i32) (i32.lt_s (local.get $a) (i32.const 0))
      (then (i32.sub (i32.const 0) (local.get $a))) (else (local.get $a))))

  ;; requires: b != 0 && b >= -9 && b <= 9 && a >= -300 && a <= 300
  ;; ensures: result == tdiv(a, b)
  (func (export "div") (param $a i32) (param $b i32) (result i32)
    (i32.div_s (local.get $a) (local.get $b)))

  ;; requires: 0 <= n <= 12
  ;; ensures: result * 2 == n * (n + 1)
  (func (export "sum") (param $n i32) (result i32) (local $s i32)
    (block $out (loop $again
      (br_if $out (i32.eqz (local.get $n)))
      (local.set $s (i32.add (local.get $s) (local.get $n)))
      (local.set $n (i32.sub (local.get $n) (i32.const 1)))
      (br $again)))
    (local.get $s))

  ;; requires: at >= 0 && at < 4
  ;; ensures: result == at + 1
  (func (export "peek") (param $at i32) (result i32) (i32.load8_u (local.get $at)))

  ;; ensures: result == 6
  (func (export "count") (result i32)
    (global.set $g (i32.add (global.get $g) (i32.const 1))) (global.get $g))
)
"""

# wrong on one input in 2^32 or 2^64, which generated inputs do not meet
BAD = r"""(module
  ;; ensures: result == a
  (func (export "needle") (param $a i32) (result i32)
    (if (i32.eq (i32.mul (local.get $a) (i32.const 3)) (i32.const 1234567891)) (then (return (i32.const 0))))
    (local.get $a))

  ;; ensures: result >= 0
  (func (export "trapped") (param $a i64) (result i32)
    (if (i64.eq (local.get $a) (i64.const -987654321987)) (then (unreachable)))
    (i32.const 1))

  ;; requires: a >= 0
  ;; ensures: result == 0
  (func (export "stray") (param $a i32) (result i32)
    (if (i32.eq (local.get $a) (i32.const 987654321)) (then (return (i32.load (local.get $a)))))
    (i32.const 0))
  (memory 1)
)
"""

OPEN = r"""(module
  (memory 1 3)
  (table 1 funcref)
  ;; requires: n >= 0
  ;; ensures: result == 0
  (func (export "long") (param $n i32) (result i32)
    (loop $l (local.set $n (i32.sub (local.get $n) (i32.const 1))) (br_if $l (i32.ge_s (local.get $n) (i32.const 0))))
    (i32.const 0))
)
"""


def spec(*ensures, requires=()):
    return {"requires": list(requires), "ensures": list(ensures)}


def one(params, result, body, extra=""):
    return '(module %s\n(func $f (export "f") %s (result %s) %s))' % (extra, params, result, body)


@unittest.skipUnless(FOUND, "owi is not installed")
class OwiTool(unittest.TestCase):
    def check(self, text):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "a.wat").write_text(text)
            got = project.check_file(Path(d), "a.wat", fresh=True, backend="owi")
        self.assertNotIn("error", got)
        return {f["name"]: f for f in got["functions"]}

    def ask(self, text, contract):
        return OWI.check(text, "wasm", "f", contract, {})

    def test_correct_functions_are_bounded_never_proved(self):
        fs = self.check(GOOD)
        self.assertEqual(sorted(fs), ["abs", "count", "div", "peek", "sum"])
        for name, f in fs.items():
            self.assertEqual(f["status"], "bounded_proof", f)
            self.assertEqual(f["backend"]["tool"], "owi")
            self.assertEqual(f["backend"]["method"], backends.BOUNDED)
            self.assertIn("beyond these limits", f["reason"])
            self.assertIn("every path", f["reason"])

    @unittest.skipUnless(backends.find_tool("wasmtime-python"), "wasmtime is not installed")
    def test_a_counterexample_is_run_on_the_real_function(self):
        fs = self.check(BAD)
        for name, f in fs.items():
            self.assertEqual(f["status"], "counterexample_confirmed", f)
            self.assertEqual(f["found_by"], "owi")
        a = fs["needle"]["universal"]["failures"][0]["inputs"]["a"]
        self.assertEqual(a * 3 % 2 ** 32, 1234567891)
        self.assertNotEqual(a, 0)
        self.assertEqual(fs["trapped"]["universal"]["failures"][0]["inputs"], {"a": -987654321987})
        self.assertIn("unreachable", fs["trapped"]["universal"]["failures"][0]["outcome"])
        self.assertEqual(fs["stray"]["universal"]["failures"][0]["inputs"], {"a": 987654321})

    def test_a_run_that_was_cut_short_is_not_a_result(self):
        from ap.engine.toolplugins import owi
        saved, owi.SECONDS = owi.SECONDS, 4
        try:
            got = OWI.check(OPEN.replace("(table 1 funcref)", ""), "wasm", "long", spec("result == 0", requires=["n >= 0"]), {})
        finally:
            owi.SECONDS = saved
        self.assertEqual(got["status"], "inconclusive", got)
        self.assertIn("time limit", got["reason"])

    def test_what_has_no_exact_translation_is_not_sent(self):
        same = one("(param $a i32)", "i32", "(local.get $a)")
        wide = one("(param $a i64) (param $b i64)", "i64", "(i64.add (local.get $a) (local.get $b))")
        for text, contract in (
                (wide, spec("result == a + b")),                       # the sum in the clause may need 65 bits
                (same, spec("result * a * a * a >= 0")), (same, spec("forall(k, 0, a, k >= 0)")), (same, spec("result")),
                (same, spec("result == 1.5")), (same, spec("result == b")), (same, spec("(a > 0) == result")),
                (same, dict(spec("result == a"), raises={"trap": "a < 0"})),
                (one("(param $a f32)", "i32", "(i32.const 0)"), spec("result == 0")),
                (one("(param $a i32)", "i32", "(memory.grow (local.get $a))", "(memory 1)"), spec("result != 1")),
                (one("(param $a i32)", "i32", "(f32.eq (f32.const 1) (f32.const 1))"), spec("result == 1")),
                ('(module (func $z)\n(func $f (export "f") (result i32) (call 0) (i32.const 0)))', spec("result == 0")),
                (one("(param $a i32)", "i32", "(i32.const 0)", "(func $ap_assert (param i32))"), spec("result == 0"))):
            self.assertIsNone(self.ask(text, contract), (text, contract))
        self.assertIsNotNone(self.ask(same, spec("result == a")))
        self.assertIsNotNone(self.ask(one("(param $a i32)", "i32", "(memory.size)", "(memory 1)"), spec("result == 1")))
        self.assertNotEqual((self.check(OPEN)["long"].get("backend") or {}).get("tool"), "owi")      # it has a table

    def test_a_contract_that_checks_nothing_is_not_a_pass(self):
        same = one("(param $a i32)", "i32", "(local.get $a)")
        self.assertEqual(self.ask(same, spec("result == 7", requires=["a > 5", "a < 3"]))["status"], "inconclusive")
        # a clause without a value on an accepted input: neither a pass nor a failure of the function
        for clause in ("a == 0 || tdiv(1, a) <= 1", "tdiv(a, a) == 1", "a // a >= 0"):
            got = self.ask(same, spec(clause))
            self.assertEqual(got["status"], "bounded_no_violation" if "||" in clause else "inconclusive", got)
        self.assertEqual(self.ask(same, spec("tdiv(a, a) == 1", requires=["a != 0"]))["status"], "bounded_no_violation")
        self.assertEqual(self.ask(same, spec("a // a == 1", requires=["7 % a >= 0 || a < 0"]))["status"], "bounded_no_violation")

    def test_two_addresses_that_may_be_the_same(self):
        text = one("(param $a i32) (param $b i32)", "i32", "(i32.store8 (local.get $a) (i32.const 9)) (i32.load8_u (local.get $b))",
                   "(memory 1)")
        near = ["0 <= a < 5", "0 <= b < 5"]
        self.assertEqual(self.ask(text, spec("result == (9 if a == b else 0)", requires=near))["status"], "bounded_no_violation")
        got = self.ask(text, spec("result == 0", requires=near))
        self.assertEqual(got["status"], "potential_counterexample", got)
        self.assertEqual(got["failures"][0]["inputs"]["a"], got["failures"][0]["inputs"]["b"])

    def test_clauses_mean_what_they_mean_in_python(self):
        """Each clause is given to Owi for the function that returns 0, on one pinned input, and must be judged as
        the exact evaluator judges it."""
        from ap.engine import langtest
        from ap.engine.langplugins import lua
        zero = one("(param $a i32) (param $b i64)", "i32", "(i32.const 0)")
        clauses = ("a // b == -4", "a % b == 1", "tdiv(a, b) == -3", "rem(a, b) == -1", "min(a, b) < max(a, b) - 8", "abs(a) == 7",
                   "a < b < 5", "(a > 0 ? 1 : 2) == 2", "a > 7 ==> tdiv(1, 0) == 1", "a * a == 49", "-a == 7", "old(a) == a - result",
                   "a % 4294967296 > 2147483647", "(a > 0) == (b > 0)", "result == 0 && !(a > b)")
        for a, b in ((-7, 2), (7, -2), (-6, 3)):
            for clause in clauses:
                text = clause.replace("(a > 0 ? 1 : 2)", "(1 if a > 0 else 2)")
                env = {"a": a, "b": b}
                want = lua.evaluate(langtest.clause_tree(text), {"now": env, "old": env, "result": 0})
                self.assertIsInstance(want, bool)
                got = self.ask(zero, spec(text, requires=["a == %d" % a, "b == %d" % b]))
                self.assertEqual(got["status"], "bounded_no_violation" if want else "potential_counterexample", (clause, a, b, got))
                if not want:
                    self.assertEqual(got["failures"][0]["inputs"], env)


if __name__ == "__main__":
    unittest.main()
