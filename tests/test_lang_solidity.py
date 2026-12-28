"""Solidity: the signature reader, the exact clause printer, and solc's SMTChecker as the method.

There is no test runner for Solidity, so AnyProof's own core must end as "not tested" and never
as a pass. The tool tests are skipped when solc or z3 is not found.
"""
import tempfile
import unittest
from pathlib import Path

from ap.engine import backends, langtest, project, testing
from ap.engine.langplugins import solidity as plug
from ap.engine.toolplugins import solc_smtchecker as tool

HAVE = tool.BACKEND.detect()
MAXU = 2 ** 256 - 1
HEAD = "// SPDX-License-Identifier: UNLICENSED\npragma solidity >=0.8.0;\n\n"

SOURCE = HEAD + """\
// requires: lo <= hi
// ensures: lo <= result && result <= hi
// ensures: (lo <= x && x <= hi) ==> result == x
function clamp(int64 x, int64 lo, int64 hi) pure returns (int64) {
    if (x < lo) return lo;
    return x > hi ? hi : x;
}

contract Vault {
    uint256 total;
    mapping(address => uint256) balances;

    /// @notice the larger of two
    // ensures: result >= a && result >= b
    function larger(uint256 a, uint256 b) internal pure returns (uint256) {
        return a >= b ? a : a;      // wrong: the second branch should be b
    }

    // ensures: result >= amount
    function withFee(uint256 amount) public view returns (uint256) {
        return amount + total / 100;
    }

    // requires: amount > 0
    function deposit(uint256 amount) external {
        total += amount;
        balances[msg.sender] += amount;
    }
}

library Maths {
    // requires: a <= 1000 && b <= 1000
    // ensures: result == a + b
    function sum(uint16 a, uint16 b) internal pure returns (uint16 r) { r = a + b; }
}

interface IThing { function f(uint256 a) external pure returns (uint256); }
"""


# with Foundry installed, solc's proposed input is run on the real function in the EVM
FOUND = "counterexample_confirmed" if backends.find_tool("forge") else "potential_counterexample"


def check(source, name="unit.sol", **more):
    with tempfile.TemporaryDirectory() as d:
        Path(d, name).write_text(source, encoding="utf-8")
        rep = project.check_file(d, name, fresh=True, backend="solc-smtchecker", **more)
    return rep, {f["name"]: f for f in rep["functions"]}


class Reader(unittest.TestCase):
    def test_file_type_is_registered(self):
        from ap.engine import api
        self.assertEqual(api.LANGS.get(".sol"), "solidity")
        self.assertIn("solidity", langtest.LANGUAGES)

    def test_signatures(self):
        fns = {f["name"]: f for f in plug.LANGUAGE.functions(SOURCE)}
        self.assertEqual(sorted(fns), ["Maths.sum", "Vault.deposit", "Vault.larger", "Vault.withFee", "clamp"])
        self.assertEqual(fns["clamp"]["params"], [("x", "int64"), ("lo", "int64"), ("hi", "int64")])
        self.assertEqual(fns["clamp"]["ret"], "int64")
        self.assertEqual(fns["clamp"]["line"], 7)
        self.assertEqual(fns["Vault.larger"]["params"], [("a", "uint256"), ("b", "uint256")])
        self.assertEqual(fns["Maths.sum"]["ret"], "uint16")
        self.assertEqual(SOURCE.split("\n")[fns["Vault.larger"]["line"] - 1].strip()[:15], "function larger")

    def test_a_function_that_is_not_pure_has_a_parameter_without_a_type(self):
        fns = {f["name"]: f for f in plug.LANGUAGE.functions(SOURCE)}
        for name in ("Vault.withFee", "Vault.deposit"):
            first = fns[name]["params"][0]
            self.assertIsNone(first[1])
            self.assertIn("contract state", first[0])
        self.assertTrue(all(t for _, t in fns["Vault.larger"]["params"]))

    def test_signatures_are_not_read_out_of_comments_and_strings(self):
        text = HEAD + '/* function a(uint x) pure {} */\n// function b() pure {}\n' \
                      'function c(string memory s, uint8[] memory xs, address payable to) pure returns (uint, bool) ' \
                      '{ string memory t = "function d() pure {}"; return (1, true); }\n'
        fns = plug.LANGUAGE.functions(text)
        self.assertEqual([f["name"] for f in fns], ["c"])
        self.assertEqual(fns[0]["params"], [("s", "string memory"), ("xs", "uint8[] memory"), ("to", "address payable")])
        self.assertIsNone(fns[0]["ret"])
        self.assertEqual([plug.LANGUAGE.kind(t) for _, t in fns[0]["params"]], [None, None, None])

    def test_kinds(self):
        k = plug.LANGUAGE.kind
        self.assertEqual([k("uint"), k("int8"), k("uint256"), k("bool")], ["int", "int", "int", "bool"])
        self.assertEqual([k("uint7"), k("uint264"), k("address"), k("bytes32"), k("uint256[]")], [None] * 5)

    def test_contract_comments_are_found_with_the_readers_lines(self):
        specs = project.source_specs(SOURCE, "solidity")
        self.assertEqual(specs["clamp"], {"requires": ["lo <= hi"], "ensures": [
            "lo <= result && result <= hi", "(lo <= x && x <= hi) ==> result == x"]})
        self.assertEqual(specs["Vault.larger"], {"ensures": ["result >= a && result >= b"]})
        self.assertEqual(specs["Vault.deposit"], {"requires": ["amount > 0"]})
        self.assertEqual(specs["Maths.sum"]["ensures"], ["result == a + b"])

    def test_the_own_test_core_never_passes(self):
        got = langtest.test(plug.LANGUAGE, SOURCE, "clamp", {"ensures": ["result >= lo"]})
        self.assertIn("no test runner for Solidity", got["skipped"])
        got = langtest.test(plug.LANGUAGE, SOURCE, "Vault.withFee", {"ensures": ["result >= amount"]})
        self.assertIn("contract state", got["skipped"])
        res = testing.add({"status": "unsupported", "reason": "x"}, SOURCE, "solidity", "clamp", {})
        self.assertEqual(res["status"], "unsupported")
        self.assertEqual(res["tested"]["ran"], 0)
        got = testing.confirm(SOURCE, "solidity", "clamp", {"ensures": ["result > hi"]}, {"x": 1, "lo": 0, "hi": 2})
        if FOUND == "counterexample_confirmed":
            self.assertEqual((got["inputs"], got["clause"]), ({"x": 1, "lo": 0, "hi": 2}, "result > hi"))
        else:
            self.assertIsNone(got)


class Clauses(unittest.TestCase):
    T = {"a": "uint8", "b": "uint256", "s": "int16", "t": "int256", "ok": "bool"}

    def pr(self, text, ret="uint8"):
        return plug.LANGUAGE.clause(text, self.T, ret)

    def test_integers_are_widened_to_256_bits_of_their_own_signedness(self):
        self.assertEqual(self.pr("result == a + b"), "((uint256(result) == (uint256(a) + uint256(b))))")
        self.assertEqual(self.pr("s - 1 < t"), "(((int256(s) - int256(1)) < int256(t)))")
        self.assertEqual(self.pr("a + 2 * 3 <= 300"), "(((uint256(a) + uint256(6)) <= uint256(300)))")

    def test_unary_minus_is_a_subtraction_the_checker_reports(self):
        self.assertEqual(self.pr("-s <= t"), "(((int256(0) - int256(s)) <= int256(t)))")
        self.assertEqual(self.pr("s >= -5"), "((int256(s) >= int256(-5)))")
        self.assertEqual(self.pr("abs(s) >= 0"),
                         "(((int256(s) < int256(0) ? (int256(0) - int256(s)) : int256(s)) >= int256(0)))")

    def test_connectives(self):
        self.assertEqual(self.pr("ok ==> a > 0"), "(!ok || ((uint256(a) > uint256(0))))")
        self.assertEqual(self.pr("not ok or a == b"), "((!ok) || ((uint256(a) == uint256(b))))")
        self.assertEqual(self.pr("a <= b <= 9"), "((uint256(a) <= uint256(b)) && (uint256(b) <= uint256(9)))")
        self.assertEqual(self.pr("max(a, b) // 2 == old(a) % 3"),
                         "((((uint256(a) >= uint256(b) ? uint256(a) : uint256(b)) / uint256(2)) == "
                         "(uint256(a) % uint256(3))))")

    def test_what_cannot_be_stated_exactly_is_refused(self):
        for text in ("a < s",                    # signed with unsigned
                     "a >= -1",                  # a negative constant with an unsigned value
                     "-a <= 0",                  # the negation of an unsigned value
                     "s // 2 == t",              # floor division of signed values
                     "t < 2 ** 255",             # a form that is not printed
                     "b <= %d" % (2 ** 256),     # a constant that does not fit
                     "a + 1",                    # not a condition
                     "ok < 1", "total > 0", "len(a) == 0", "forall(k, 0, a, k >= 0)", "a / 2 == 1"):
            with self.assertRaises(langtest.Unreadable, msg=text):
                self.pr(text)
        with self.assertRaises(langtest.Unreadable):
            plug.LANGUAGE.clause("result == a", self.T, None)        # no result
        self.assertEqual(self.pr("tdiv(s, 2) == rem(t, 3)"), "(((int256(s) / int256(2)) == (int256(t) % int256(3))))")


@unittest.skipUnless(HAVE, "solc or z3 is not installed")
class Checker(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report, cls.f = check(SOURCE)

    def test_a_correct_pure_function_is_proved_by_the_tool(self):
        f = self.f["clamp"]
        self.assertEqual(f["status"], "tool_proved", f)
        self.assertEqual(f["backend"]["tool"], "solc-smtchecker")
        self.assertEqual(f["backend"]["method"], "deductive")
        self.assertEqual(f["backend"]["goals"], 2)
        self.assertEqual(f["engine_status"], "unsupported")
        self.assertIn("int256(lo) <= int256(hi)", f["backend"]["translated_contract"]["requires"][0])

    def test_a_requires_clause_that_keeps_the_sum_in_range_makes_a_library_function_provable(self):
        f = self.f["Maths.sum"]
        self.assertEqual(f["status"], "tool_proved", f)

    def test_a_wrong_function_gets_a_counterexample_with_inputs_that_break_the_contract(self):
        f = self.f["Vault.larger"]
        self.assertEqual(f["status"], FOUND, f)
        self.assertEqual(f["backend"]["tool"], "solc-smtchecker")
        item = f["backend"]["failures"][0]
        self.assertEqual(" ".join(item["what"].split()), "ensures clause violated: result >= a and result >= b")
        a, b = item["inputs"]["a"], item["inputs"]["b"]
        self.assertTrue(0 <= a <= MAXU and 0 <= b <= MAXU)
        result = a if a >= b else a                      # what the function returns
        self.assertFalse(result >= a and result >= b)
        if FOUND == "potential_counterexample":
            self.assertIn("not reproduced", f["reason"])

    def test_a_function_that_reads_state_is_not_analysed_and_says_why(self):
        for name in ("Vault.withFee", "Vault.deposit"):
            f = self.f[name]
            self.assertEqual(f["status"], "unsupported", f)
            self.assertIn("Not tested either", f["reason"])
            self.assertIn("contract state", f["reason"])
            self.assertEqual(f["backend"]["status"], "inconclusive")
            self.assertIn("only pure functions are checked", f["backend"]["reason"])

    def test_nothing_is_reported_as_tested(self):
        self.assertNotIn("tested_no_violation", {f["status"] for f in self.f.values()})
        self.assertEqual(self.report["chosen_method"], "solc-smtchecker")


@unittest.skipUnless(HAVE, "solc or z3 is not installed")
class Overflow(unittest.TestCase):
    """Contracts that depend on what happens when a number does not fit."""
    @classmethod
    def setUpClass(cls):
        cls.report, cls.f = check(HEAD + """\
// ensures: result >= a
function add(uint256 a, uint256 b) pure returns (uint256) {
    return a + b;
}

// ensures: result == a + b
function wrap(uint256 a, uint256 b) pure returns (uint256) {
    unchecked { return a + b; }
}

// ensures: result == a + b
function wrap8(uint8 a, uint8 b) pure returns (uint8) {
    unchecked { return a + b; }
}

// ensures: result >= 0
function magnitude(int256 a) pure returns (int256) {
    return a < 0 ? -a : a;
}

// requires: a < 0
// ensures: result == 7
function never(uint256 a) pure returns (uint256) {
    return a;
}

// ensures: result <= a
function half(uint256 a) pure returns (uint256) {
    return a / 2;
}
""")

    def test_checked_arithmetic_that_can_overflow_is_a_possible_failure(self):
        f = self.f["add"]
        self.assertEqual(f["status"], FOUND, f)
        item = f["backend"]["failures"][0]
        self.assertIn("overflow", item["what"].lower())
        self.assertIn("reverts", item["what"])
        self.assertEqual(item["line"], 6)
        self.assertGreater(item["inputs"]["a"] + item["inputs"]["b"], MAXU)       # the sum does not fit

    def test_a_clause_about_a_sum_that_does_not_fit_256_bits_is_not_proved(self):
        f = self.f["wrap"]
        self.assertEqual(f["status"], "unsupported", f)
        self.assertEqual(f["backend"]["status"], "inconclusive")
        self.assertIn("cannot be evaluated in 256 bits", f["backend"]["reason"])

    def test_wrapping_in_a_narrow_type_breaks_a_clause_about_integers(self):
        f = self.f["wrap8"]
        self.assertEqual(f["status"], FOUND, f)
        item = f["backend"]["failures"][0]
        a, b = item["inputs"]["a"], item["inputs"]["b"]
        self.assertTrue(0 <= a <= 255 and 0 <= b <= 255)
        self.assertNotEqual((a + b) % 256, a + b)        # the function returns the wrapped sum

    def test_a_revert_solc_does_not_report_keeps_the_function_from_being_proved(self):
        f = self.f["magnitude"]
        self.assertEqual(f["status"], "unsupported", f)
        self.assertEqual(f["backend"]["status"], "inconclusive")
        self.assertIn("unary minus", f["backend"]["reason"])

    def test_a_contract_no_input_can_meet_is_not_proved(self):
        f = self.f["never"]
        self.assertEqual(f["status"], "unsupported", f)
        self.assertIn("no input that meets the requires clauses", f["backend"]["reason"])

    def test_the_control_is_proved(self):
        self.assertEqual(self.f["half"]["status"], "tool_proved", self.f["half"])


@unittest.skipUnless(HAVE, "solc or z3 is not installed")
class Refusals(unittest.TestCase):
    def run_one(self, source, name, spec=None):
        return tool.BACKEND.check(HEAD + source, "solidity", name, spec, {})

    def test_a_clause_that_cannot_be_stated_is_not_sent(self):
        src = "function f(uint8 a, int8 b) pure returns (uint8) { return a; }\n"
        self.assertIsNone(self.run_one(src, "f", {"ensures": ["result > b"]}))
        self.assertIsNone(self.run_one(src, "f", {"ensures": ["result == a"], "raises": {"Panic": "a > 3"}}))
        self.assertEqual(self.run_one(src, "f", {"ensures": ["result == a"]})["status"], "tool_proved")

    def test_shapes_that_are_not_checked(self):
        for src, name, word in (
                ("function f(uint8[] memory xs) pure returns (uint256) { return xs.length; }\n", "f", "type of xs"),
                ("function f(uint8 a) pure returns (uint8, uint8) { return (a, a); }\n", "f", "one integer or bool"),
                ("function f(uint8 a) pure returns (uint8) { return a; }\n"
                 "function f(uint16 a) pure returns (uint16) { return a; }\n", "f", "more than once"),
                ("contract C { function f(uint8 a) external pure returns (uint8) { return a; } }\n", "C.f", "external"),
                ("abstract contract C { function f(uint8 a) public pure returns (uint8) { return a; } }\n", "C.f",
                 "abstract"),
                ("function ap_x(uint8 a) pure returns (uint8) { return a; }\n", "ap_x", "ap_"),
                ("function f(uint8 a) pure returns (uint8) { return a +; }\n", "f", "could not compile this file")):
            got = self.run_one(src, name, {"ensures": ["result == a"]} if "(uint8 a)" in src else {})
            self.assertEqual(got["status"], "inconclusive", src)
            self.assertIn(word, got["reason"], src)

    def test_a_failure_in_another_function_of_the_contract_is_not_this_functions(self):
        src = ("contract C {\n    uint8 n;\n"
               "    function bump(uint8 by) public { n += by; }\n"
               "    // ensures: result == a\n"
               "    function same(uint8 a) private pure returns (uint8) { return a; }\n"
               "    function twice(uint8 a) internal pure returns (uint8) { return a * 2; }\n"
               "    // ensures: result >= a\n"
               "    function viaTwice(uint8 a) public pure returns (uint8) { return twice(a); }\n}\n")
        self.assertEqual(self.run_one(src, "C.same", {"ensures": ["result == a"]})["status"], "tool_proved")
        got = self.run_one(src, "C.viaTwice", {"ensures": ["result >= a"]})
        self.assertEqual(got["status"], "potential_counterexample", got)
        self.assertEqual(got["failures"][0]["line"], 9)                # in the function it calls
        self.assertGreater(got["failures"][0]["inputs"]["a"] * 2, 255)

    def test_a_public_function_is_checked_only_on_calls_that_meet_its_requires_clauses(self):
        src = ("contract C {\n"
               "    function sum(uint8 a, uint8 b) public pure returns (uint8) { return a + b; }\n"
               "    function user(uint8 a) public pure returns (uint8) { return sum(a, 1); }\n}\n")
        got = self.run_one(src, "C.sum", {"requires": ["a <= 100 and b <= 100"], "ensures": ["result == a + b"]})
        self.assertEqual(got["status"], "inconclusive", got)       # user() can overflow in sum, by another call
        self.assertIn("through user", got["reason"])
        alone = src.replace("sum(a, 1); }", "a; }")
        got = self.run_one(alone, "C.sum", {"requires": ["a <= 100 and b <= 100"], "ensures": ["result == a + b"]})
        self.assertEqual(got["status"], "tool_proved", got)
        self.assertIn("internal instead of public", got["reason"])
        got = self.run_one(alone, "C.sum", {"requires": ["a <= 200 and b <= 100"], "ensures": ["result == a + b"]})
        self.assertEqual(got["status"], "potential_counterexample", got)
        i = got["failures"][0]["inputs"]
        self.assertTrue(i["a"] <= 200 and i["b"] <= 100 and i["a"] + i["b"] > 255, i)
        self.assertEqual(got["failures"][0]["line"], 5)
        got = self.run_one(alone, "C.sum", {"ensures": ["result == a + b"]})        # no requires: a direct call counts
        self.assertEqual(got["status"], "potential_counterexample", got)
        self.assertGreater(sum(got["failures"][0]["inputs"].values()), 255)

    def test_an_enum_conversion_whose_failure_solc_does_not_report_is_not_proved(self):
        src = ("enum Side { Buy, Sell }\n"
               "function side(uint8 a) pure returns (bool) { return Side(a) == Side.Buy || a >= 1; }\n")
        got = self.run_one(src, "side", {"ensures": ["result"]})      # true on every run that returns; 2 reverts
        self.assertEqual(got["status"], "inconclusive", got)
        self.assertIn("conversion to an enum", got["reason"])

    def test_a_loop_is_proved_without_a_bound_or_left_open(self):
        src = ("function count(uint8 n) pure returns (uint256 s) {\n"
               "    for (uint256 i = 0; i < n; i++) { s += 1; }\n}\n")
        got = self.run_one(src, "count", {"ensures": ["result == n"]})
        self.assertIn(got["status"], ("tool_proved", "inconclusive"), got)
        wrong = self.run_one(src, "count", {"ensures": ["result < n"]})
        self.assertEqual(wrong["status"], "potential_counterexample", wrong)


if __name__ == "__main__":
    unittest.main()
