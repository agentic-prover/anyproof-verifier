"""Echidna (coverage-guided fuzzer) on Solidity functions."""
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from ap.engine import project
from ap.engine.toolplugins import echidna, echidna as tool

HAVE = tool.BACKEND.detect()
SOURCE = """\
// SPDX-License-Identifier: UNLICENSED
pragma solidity >=0.8.0;

contract Vault {
    uint256 total;
    constructor(uint256 t) { require(t == 77); total = t; }
    // names of the language with another meaning: the generated checks must not use them
    function assert(bool) internal pure { }
    function require(bool) internal pure { }

    // ensures: result >= a && result >= b
    function larger(uint256 a, uint256 b) internal pure returns (uint256) { return a >= b ? a : a; }

    // ensures: result >= a
    function plus(uint256 a, uint256 b) public pure returns (uint256) { return a + b; }

    // ensures: result == a
    function edge(int128 a) public pure returns (int128) { return a == type(int128).min ? int128(0) : a; }

    // ensures: result >= amount
    function withFee(uint256 amount) public view returns (uint256) { return amount + total / 100; }
}

library Maths {
    // requires: lo <= hi
    // ensures: lo <= result && result <= hi
    // ensures: (lo <= x && x <= hi) ==> result == x
    function clamp(int64 x, int64 lo, int64 hi) internal pure returns (int64) {
        if (x < lo) return lo;
        return x > hi ? hi : x;
    }

    // requires: a > 5
    // requires: a < 3
    // ensures: result == a + 1
    function never(uint8 a) internal pure returns (uint8) { return a; }

    // ensures: result == a + b
    function wraps(uint256 a, uint256 b) internal pure returns (uint256) { unchecked { return a + b; } }

    // ensures: result == a
    function spins(uint8 a) internal pure returns (uint8) { while (a == 7) { } return a; }

    // ensures: exists(k, 0, 9, result == k)
    function digit(uint8 a) internal pure returns (uint8) { return a % 10; }

    // ensures: 2 * result <= a
    function half(int256 a) internal pure returns (int256) { return a / 2; }

    // ensures: result == b
    function second(uint8 a, int64 b) internal pure returns (int64) { return b % 2 == -1 && a < 200 ? b + 1 : b; }

    // requires: a >= 0
    // ensures: 2 * result <= a
    function halved(int256 a) internal pure returns (int256) { return a / 2; }

    // ensures: result == a
    function same(uint256 a) internal pure returns (uint256) { return a; }

    // ensures: result == 3
    function three() internal pure returns (uint8) { return 3; }
}
"""
POSITIVE = ("tested_no_violation", "bounded_proof", "bounded_no_violation", "tool_proved")


@unittest.skipUnless(HAVE, "echidna, crytic-compile, forge or solc is not installed")
class Fuzzer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "unit.sol").write_text(SOURCE)
            report = project.check_file(Path(d), "unit.sol", fresh=True, backend="echidna")
        cls.got = {f["name"]: f for f in report["functions"]}

    def failing(self, name):
        f = self.got[name]
        self.assertIn(f["status"], ("counterexample_confirmed", "potential_counterexample"), f)
        self.assertIn("in Foundry's EVM", f["backend"]["failures"][0]["reason"])
        return f["backend"]["failures"][0]["inputs"]

    def reason(self, name):
        f = self.got[name]
        self.assertNotIn(f["status"], POSITIVE + ("counterexample_confirmed", "potential_counterexample"), f)
        return (f.get("backend") or {}).get("reason") or ""

    def test_failures(self):
        i = self.failing("Vault.larger")                     # also with assert and require redefined
        self.assertLess(i["a"], i["b"])
        i = self.failing("Vault.plus")
        self.assertGreaterEqual(i["a"] + i["b"], 2 ** 256)
        self.assertEqual(self.failing("Vault.edge"), {"a": -2 ** 127})      # the smallest value alone

    def test_negative_numbers_are_among_the_inputs(self):
        i = self.failing("Maths.half")["a"]                  # fails for every odd negative number and no other
        self.assertTrue(i < 0 and i % 2, i)
        i = self.failing("Maths.second")
        self.assertTrue(i["b"] < 0 and i["b"] % 2 and i["a"] < 200, i)
        f = self.got["Maths.halved"]
        self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertIn("no input with a negative value of a", f["reason"])
        self.assertNotIn("negative value", self.got["Maths.clamp"]["reason"])

    def test_small_numbers_are_among_the_inputs(self):
        for v in (0, 1, 5):
            r = tool.BACKEND.check(SOURCE, "solidity", "Maths.same", {"ensures": ["result != %d" % v]}, {})
            self.assertEqual(r["status"], "potential_counterexample", r)
            self.assertEqual(r["failures"][0]["inputs"], {"a": v})

    def test_a_correct_function_is_tested_not_proved(self):
        f = self.got["Maths.clamp"]
        self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertEqual(f["backend"]["tool"], "echidna")
        self.assertGreaterEqual(f["backend"]["runs"], echidna.FEWEST)
        self.assertIn("at least %d generated inputs" % f["backend"]["runs"], f["reason"])
        self.assertIn("not a proof", f["reason"])

    def test_what_is_not_a_pass(self):
        self.assertIn("too few", self.reason("Maths.never"))
        self.assertIn("no value in 256 bits", self.reason("Maths.wraps"))
        self.assertRegex(self.reason("Maths.spins"), "gas|timed out")       # on a busy machine the time ends first
        self.assertIn("only pure functions", self.reason("Vault.withFee"))
        self.assertIn("no parameters", self.reason("Maths.three"))
        self.assertEqual(self.reason("Maths.digit"), "")            # a quantifier is not stated: not asked
        self.assertIsNone(tool.BACKEND.check(SOURCE, "solidity", "Maths.clamp", {"raises": {"x": "x < 0"}}, {}))

    def test_a_timeout_or_too_little_gas_is_not_a_pass(self):
        spec = {"requires": ["lo <= hi"], "ensures": ["result <= hi"]}
        r = tool.BACKEND.check(SOURCE, "solidity", "Maths.clamp", spec, {"timeout": 0.05})
        self.assertEqual(r["status"], "inconclusive")
        self.assertIn("timed out", r["reason"])
        with mock.patch.object(echidna, "TX_GAS", 12500000):        # the fuzzers' usual gas for a transaction
            r = tool.BACKEND.check(SOURCE, "solidity", "Maths.spins", {"ensures": ["result == a"]}, {"calls": 2000})
        self.assertEqual(r["status"], "inconclusive", r)
        self.assertIn("too little gas", r["reason"])


if __name__ == "__main__":
    unittest.main()
