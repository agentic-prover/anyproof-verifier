"""The Move Prover: what it proves, and that it cannot be led to a false proof."""
import concurrent.futures
import tempfile
import unittest
from pathlib import Path

MOVE = '''module shop::m {
    use std::vector;

    // requires: a <= 1000 && b <= 1000
    // ensures: result == a + b
    public fun add(a: u64, b: u64): u64 { a + b }

    // ensures: result == a + b
    public fun add_open(a: u64, b: u64): u64 { a + b }

    // ensures: result == a + b
    fun wrap(a: u8, b: u8): u8 { ((((a as u16) + (b as u16)) % 256) as u8) }

    // ensures: result == 2 * a
    fun shift(a: u8): u8 { a << 1 }

    // ensures: result == x
    fun picky(x: u64): u64 { assert!(x > 3, 7); x }

    // requires: a > 3 && a < 2
    // ensures: result == 0
    fun contradiction(a: u64): u64 { a }

    // ensures: result // 0 == result // 0
    fun by_zero(a: u64): u64 { a }

    // ensures: v[len(v)] == v[len(v)]
    fun past_end(v: vector<u64>): u64 { 1 }

    // ensures: a < 5 || (a // (a - 9) == a // (a - 9))
    fun by_zero_later(a: u64): u64 { a }

    // requires: v[i] == v[i]
    // ensures: result == i
    fun requires_no_value(v: vector<u64>, i: u64): u64 { i }

    // requires: i < len(v)
    // requires: v[i] == 3
    // ensures: result == 3
    fun requires_in_order(v: vector<u64>, i: u64): u64 { *vector::borrow(&v, i) }

    // requires: b != 0 && a > -1000
    // ensures: result == tdiv(a, b)
    // ensures: a == b * tdiv(a, b) + rem(a, b)
    fun toward_zero(a: i64, b: i64): i64 { a / b }

    // requires: b != 0 && a > -1000
    // ensures: result == a // b
    fun not_floor(a: i64, b: i64): i64 { a / b }

    // requires: b != 0
    // ensures: result == tdiv(a, b)
    fun least_by_minus_one(a: i64, b: i64): i64 { a / b }

    // ensures: len(v) == len(old(v)) + 1
    // ensures: v[len(v) - 1] == x
    // ensures: forall(k, 0, len(old(v)), old(v)[k] == v[k])
    public fun push(v: &mut vector<u8>, x: u8) { vector::push_back(v, x) }

    // ensures: result == n
    fun loop_open(n: u64): u64 { let i = 0; while (i < n) { i = i + 1; }; i }

    // ensures: result == n
    fun loop_proved(n: u64): u64 { let i = 0; while ({ spec { invariant i <= n; }; i < n }) { i = i + 1; }; i }

    // ensures: result == 7
    fun forever(n: u64): u64 { while (true) { n = n ^ 1; }; n }

    fun wrong_helper(a: u64): u64 { a }
    spec wrong_helper { ensures result == 0; }
    // ensures: result == 0
    fun rests_on_it(a: u64): u64 { wrong_helper(a) }

    // ensures: result == 1
    fun recursive(a: u64): u64 { if (a == 0) 1 else recursive(a - 1) }

    // ensures: result == x
    fun native_too(x: u64): u64 { assert!(x > 3, 7); x }
    spec native_too { aborts_if x <= 3; ensures result > 3; }

    // ensures: x in x
    fun not_stated(x: u64): u64 { x }

    // ensures: result == x
    fun removes(x: u64, v: vector<u64>): u64 { vector::remove(&mut v, 0); x }
}
'''

ONE = '''module 0x42::m {
%s
    // ensures: result == 0
    fun f(x: u64): u64 { %s }
}
'''


def installed():
    from ap.engine.toolplugins import move_prover
    return bool(move_prover.BACKEND.detect())


def clauses(text):
    from ap.engine import project, universal
    return {n: {k: [universal.c_ops(c) for c in s.get(k, [])] for k in ("requires", "ensures")}
            for n, s in project.source_specs(text, "move").items()}


class Printing(unittest.TestCase):
    """Reading and printing need no tool."""

    def refusal(self, helper, body="0"):
        from ap.engine.toolplugins import move_prover
        got = move_prover.BACKEND.plan(ONE % (helper, body), "f", {"ensures": ["result == 0"]})
        return got.get("reason")

    def test_what_a_proof_may_not_rest_on(self):
        self.assertIsNone(self.refusal(""))
        self.assertIsNone(self.refusal("    // assume nothing\n    const A: vector<u8> = b\"assume\";"))
        self.assertIsNone(self.refusal("    spec fun twice(x: num): num { x + x }"))
        for helper, body, why in (
                ("", "spec { assume x == 0; }; x", "assume"),
                ("    spec f { pragma verify = false; }", "x", "pragma"),
                ("    spec f { pragma aborts_if_is_partial; }", "1 / x", "pragma"),
                ("    spec module { pragma verify = false; }", "x", "pragma"),
                ("    spec module { axiom false; }", "x", "axiom"),
                ("    fun h(x: u64): u64 { x }\n    spec h { pragma opaque; ensures result == 0; }", "h(x)", "opaque"),
                ("    native fun h(x: u64): u64;\n    spec h { ensures result == 0; }", "h(x)", "native"),
                ("    struct S has drop { v: u64 }\n    spec S { invariant v == 0; }", "x", "invariant"),
                ("    spec fun bad(x: num): num { bad(x) + 1 }\n    spec f { ensures bad(1) == 0; }", "x", "recursive"),
                ("    spec fun a(x: num): num { b(x) + 1 }\n    spec fun b(x: num): num { a(x) }", "x", "recursive"),
                ("    fun h(x: u64): u64 { 1 + h(x) }\n    spec f { ensures h(1) == h(1); }", "x", "recursive"),
                ("    spec fun any(x: num): num;", "x", "no body"),
                ("    spec fun len(x: num): num { 0 }", "x", "another meaning"),
                ("    use std::error;", "x", "std::error"),
                ("    spec schema Z { ensures result == 0; }", "x", "schema"),
                ("    fun h(g: |u64|u64, x: u64): u64 { g(x) }", "h(|y| y, x)", "function values")):
            self.assertIn(why, self.refusal(helper, body) or "", helper + body)

    def test_a_clause_is_printed_exactly_or_not_at_all(self):
        from ap.engine.langtest import Unreadable
        from ap.engine.toolplugins.move_prover import Clauses
        nat, whole = ("int", 0, 255), ("int", -128, 127)
        c = Clauses({"a": nat, "i": whole, "v": ("list", nat, 0, 64)}, nat, {"v"}, False)
        self.assertEqual(c.clause("result == a + 1"), ("((result == (a + 1)))", None))
        self.assertEqual(c.clause("a // 2 == 0")[0], "(((a / 2) == 0))")
        self.assertIn("(2 != 0)", c.clause("a // 2 == 0")[1])
        self.assertIn("if (i < 0)", c.clause("i // 2 == 0")[0])         # `/` rounds toward zero in a spec
        self.assertIn("old(v)[a]", c.clause("old(v)[a] == v[a]")[0])
        self.assertIn("a < len(old(v))", c.clause("old(v)[a] == v[a]")[1])
        self.assertIn("==>", c.clause("a < len(v) and v[a] == 0")[1])   # read only where the first part holds
        for text in ("v < 3", "a == true", "x == 1", "a", "a / 2 == 1", "a in v", "all(e == 1 for e in v)", "v[0:1] == v",
                     "forall(k, k, 3, k == 1)", "a == 'x'", "old(result) == 1"):
            with self.assertRaises(Unreadable, msg=text):
                c.clause(text)
        with self.assertRaises(Unreadable):
            Clauses({"a": nat}, None, set(), True).clause("result == a")


@unittest.skipUnless(installed(), "the Move Prover (aptos, Boogie, Z3, the Move standard library) is not installed")
class Prover(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        from ap.engine.langplugins import move
        from ap.engine.toolplugins.move_prover import BACKEND
        specs = clauses(MOVE)
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            cls.got = dict(pool.map(lambda f: (f["name"], BACKEND.check(MOVE, "move", f["name"], specs.get(f["name"]), {})),
                                    move.LANGUAGE.functions(MOVE)))

    def proved(self, name):
        self.assertEqual(self.got[name]["status"], "tool_proved", self.got[name])
        self.assertIn("Termination", self.got[name]["reason"])
        return self.got[name]

    def open(self, name, why):
        self.assertEqual(self.got[name]["status"], "inconclusive", self.got[name])
        self.assertIn(why, self.got[name]["reason"])

    def refuted(self, name):
        self.assertEqual(self.got[name]["status"], "potential_counterexample", self.got[name])
        return self.got[name]["failures"][0]["inputs"]

    def test_proofs(self):
        for name in ("add", "requires_in_order", "toward_zero", "push", "loop_proved"):
            self.proved(name)

    def test_the_functions_own_spec_block_is_named(self):
        got = self.proved("native_too")
        self.assertIn("aborts_if x <= 3", got["native_contract"])
        self.assertIn("except where the aborts_if clauses", got["reason"])

    def test_machine_integers(self):
        x = self.refuted("add_open")
        self.assertGreaterEqual(x["a"] + x["b"], 2 ** 64)
        x = self.refuted("wrap")
        self.assertGreater(x["a"] + x["b"], 255)
        self.assertGreater(self.refuted("shift")["a"], 127)
        self.assertEqual(self.refuted("least_by_minus_one"), {"a": -2 ** 63, "b": -1})

    def test_rounding(self):
        x = self.refuted("not_floor")
        self.assertLess(x["a"] * x["b"], 0)
        self.assertNotEqual(x["a"] % x["b"], 0)

    def test_an_abort_is_never_passed_over(self):
        self.open("picky", "its own code 0x7")

    def test_contradictory_requires_and_endless_loops_prove_nothing(self):
        self.open("contradiction", "ensures false")
        self.open("forever", "ensures false")

    def test_a_clause_without_a_value_is_not_proved(self):
        self.open("by_zero", "has a value")
        self.open("past_end", "has a value")
        self.open("by_zero_later", "has a value")
        self.open("requires_no_value", "requires clause may have no value")

    def test_an_unproved_helper(self):
        self.assertNotEqual(self.refuted("rests_on_it")["a"], 0)
        self.assertNotEqual(self.got["wrong_helper"]["status"], "tool_proved")
        self.open("recursive", "recursive")
        self.open("removes", "remove, which is not verified here")

    def test_a_loop_without_an_invariant(self):
        self.open("loop_open", "did not make the real function fail")

    def test_a_clause_that_cannot_be_stated(self):
        self.assertIsNone(self.got["not_stated"])

    def test_a_time_limit_is_not_a_proof(self):
        from ap.engine.toolplugins.move_prover import BACKEND
        got = BACKEND.check(MOVE, "move", "add", clauses(MOVE)["add"], {"timeout": 0.05})
        self.assertEqual(got["status"], "inconclusive")

    def test_through_the_project(self):
        from ap.engine import project
        text = ("module 0x42::m {\n// requires: x < 100\n// ensures: result == x + 1\nfun next(x: u8): u8 { x + 1 }\n"
                "// ensures: result == x + 1\nfun next_open(x: u8): u8 { x + 1 }\n"
                "// requires: x > 5 && x < 5\n// ensures: result == 3\nfun empty(x: u8): u8 { x }\n}\n// the end")
        with tempfile.TemporaryDirectory() as d:
            Path(d, "m.move").write_text(text)
            got = {f["name"]: f for f in project.check_file(d, "m.move", fresh=True)["functions"]}
        self.assertEqual(got["next"]["status"], "tool_proved", got["next"])
        self.assertEqual(got["next"]["backend"]["tool"], "move-prover")
        self.assertEqual(got["next_open"]["status"], "counterexample_confirmed")
        self.assertNotIn(got["empty"]["status"], ("tool_proved", "tested_no_violation"))


if __name__ == "__main__":
    unittest.main()
