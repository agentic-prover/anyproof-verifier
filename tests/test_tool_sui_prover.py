"""The Sui Prover as a chosen method for Move: a proof only of the contract as written, else no claim."""
import unittest

from ap.engine import langtest
from ap.engine.toolplugins import sui_prover as tool

F = "public fun f"
module = lambda body: "module 0x42::m {\n%s\n}\n" % body
MAX = module(F + "(a: u64, b: u64): u64 { if (a > b) { a } else { b } }")
SAME = module(F + "(a: u64): u64 { a }")
GOOD, BAD, OPEN = "tool_proved", "potential_counterexample", "inconclusive"
# checked with the prover
CASES = {
    "max": (MAX, [], ["result == max(a, b)"], (GOOD,)),
    "bounded": (module(F + "(a: u64, b: u64): u64 { a + b }"), ["a + b <= 18446744073709551615"], ["result == a + b"], (GOOD,)),
    "overflow": (module(F + "(a: u64, b: u64): u64 { a + b }"), [], ["result == a + b"], (BAD, OPEN)),
    "cast": (module(F + "(a: u64): u8 { a as u8 }"), [], ["result == a"], (BAD, OPEN)),
    "rare": (module(F + "(a: u256): u256 { if (a == 1234567890123456789012345678901234567890) { 0 } else { a } }"), [], ["result == a"], (BAD, OPEN)),
    "vacuous": (SAME, ["a < 3 && a > 5"], ["result == 99"], (OPEN,)),
    "no value": (MAX, [], ["a // b == a // b"], (OPEN,)),
}
# decided from the text alone
REFUSED = {
    "loop": F + "(a: u64): u64 { while (a > 3) { }; a }",
    "recursion": F + "(a: u64): u64 { f(a) }",
    "mutual recursion": "fun g(a: u64): u64 { f(a) }\n" + F + "(a: u64): u64 { g(a) }",
    "assumption": F + "(a: u64): u64 { prover::prover::requires(false); a }",
    "attribute": "#[ext(axiom)]\n" + F + "(a: u64): u64 { a }",
    "method": "fun to_int(x: u64): u64 { 0 }\nuse fun to_int as u64.to_int;\n" + F + "(a: u64): u64 { a }",
    "library": F + "(a: u64): u64 { std::u64::max(a, 3) }",
    "native": "native fun g(a: u64): u64;\n" + F + "(a: u64): u64 { g(a) }",
    "vector": F + "(a: u64): u64 { let v = vector[a]; a }",
    "name of the check": "fun ap_contract() { }\n" + F + "(a: u64): u64 { a }",
}


def ask(text, requires, ensures):
    return tool.BACKEND.check(text, "move", "f", {"requires": requires, "ensures": ensures}, {})


class TestClauses(unittest.TestCase):
    def printed(self, clause, before=False):
        return tool.Clauses({"a": "int", "b": "int", "p": "bool"}, "int", before).clause(clause)

    def test_a_division_states_that_the_divisor_is_not_zero(self):
        self.assertIn("b.to_int() != 0u8.to_int()", self.printed("result == a // b")[1])
        self.assertIsNone(self.printed("result == a // 2")[1])

    def test_what_has_no_agreed_meaning_is_refused(self):
        for clause in ("(a - 5) // 2 <= a", "result == a % (b - 1)", "a[0] == 1", "result == p", "foo(a)", "len(a) == 1", "c == 1", "a"):
            with self.subTest(clause), self.assertRaises(langtest.Unreadable):
                self.printed(clause)
        with self.assertRaises(langtest.Unreadable):
            self.printed("a // b > 1", True)


@unittest.skipUnless(tool.BACKEND.detect(), "the Sui Prover is not installed")
class TestSuiProver(unittest.TestCase):
    def test_every_case_has_its_status(self):
        for name, (text, requires, ensures, expected) in CASES.items():
            with self.subTest(name):
                got = ask(text, requires, ensures)
                self.assertIn(got["status"], expected, got)

    def test_refused_without_a_run(self):
        for name, body in REFUSED.items():
            with self.subTest(name):
                got = ask(module(body), [], ["result == a"])
                self.assertEqual(got["status"], "inconclusive", got)
                self.assertIn("not checked", got["reason"])


if __name__ == "__main__":
    unittest.main()
