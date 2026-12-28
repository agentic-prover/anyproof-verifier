"""hevm (symbolic execution of EVM bytecode, bounded) on Solidity functions."""
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from ap.engine import project
from ap.engine.toolplugins import hevm as tool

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

    // ensures: result == 3
    function three() internal pure returns (uint8) { return 3; }

    // ensures: result > 200
    function picky(uint8 a) internal pure returns (uint8) { require(a > 200, "small"); return a; }

    // requires: n <= 5
    // ensures: result == n
    function count(uint256 n) internal pure returns (uint256 s) { while (s < n) s++; }

    // requires: n <= 50
    // ensures: result == n
    function long(uint256 n) internal pure returns (uint256 s) { while (s < n) s++; }

    enum E { A, B, C }
    // ensures: result <= 2
    function enumc(uint8 a) internal pure returns (uint8) { return uint8(E(a)); }

    // ensures: result == 0
    function index(uint8 a) internal pure returns (uint8) { uint8[200] memory x; x[77] = 1; return x[a % 200]; }

    // ensures: result == a
    function rare(uint256 a) internal pure returns (uint256) { return a == 987654321987 ? 0 : a; }

    // ensures: result == 0
    function packed(uint8 a) internal pure returns (uint256) {
        bytes memory b = abi.encodePacked(a, uint8(3));
        return uint8(b[0]) == 99 ? 1 : 0;
    }

    // ensures: result == 0
    function hash(uint8 a) internal pure returns (uint256) { return uint256(keccak256(abi.encode(a))) % 251 == 17 ? 1 : 0; }
}
"""
POSITIVE = ("tested_no_violation", "bounded_proof", "bounded_no_violation", "tool_proved")


@unittest.skipUnless(HAVE, "hevm, bitwuzla, forge or solc is not installed")
class Symbolic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "unit.sol").write_text(SOURCE)
            report = project.check_file(Path(d), "unit.sol", fresh=True, backend="hevm")
        cls.got = {f["name"]: f for f in report["functions"]}

    def failing(self, name):
        f = self.got[name]
        self.assertIn(f["status"], ("counterexample_confirmed", "potential_counterexample"), f)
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

    def test_correct_functions_are_bounded_not_proved(self):
        for name in ("Maths.clamp", "Maths.picky", "Maths.three", "Maths.count"):
            f = self.got[name]
            self.assertEqual(f["status"], "bounded_proof", f)
            self.assertEqual((f["backend"]["tool"], f["backend"]["bound"]), ("hevm", tool.LOOP))
            self.assertIn("at most %d times" % tool.LOOP, f["reason"])
            self.assertIn("beyond these limits", f["reason"])

    def test_one_wrong_input_behind_each_kind_of_operation(self):
        self.assertGreaterEqual(self.failing("Maths.enumc")["a"], 3)
        self.assertEqual(self.failing("Maths.index")["a"] % 200, 77)
        self.assertEqual(self.failing("Maths.rare"), {"a": 987654321987})
        self.assertEqual(self.failing("Maths.packed"), {"a": 99})

    def test_what_is_not_a_pass(self):
        self.assertIn("no input that meets", self.reason("Maths.never"))
        self.assertIn("no value in 256 bits", self.reason("Maths.wraps"))
        self.assertIn("only partly", self.reason("Maths.spins"))
        self.assertIn("only partly", self.reason("Maths.long"))
        self.assertIn("could not be run by hevm", self.reason("Maths.hash"))
        self.assertIn("only pure functions", self.reason("Vault.withFee"))
        self.assertEqual(self.reason("Maths.digit"), "")            # a quantifier is not stated: not asked

    def test_no_output_and_a_timeout_are_not_a_pass(self):
        spec = {"requires": ["lo <= hi"], "ensures": ["result <= hi"]}
        r = tool.BACKEND.check(SOURCE, "solidity", "Maths.clamp", spec, {"timeout": 0.05})
        self.assertEqual(r["status"], "inconclusive")
        self.assertIn("timed out", r["reason"])
        with mock.patch.object(tool, "SWITCH", "no such line"):     # hevm then finds no test and exits with 0
            r = tool.BACKEND.check(SOURCE, "solidity", "Maths.clamp", spec, {})
        self.assertEqual(r["status"], "inconclusive", r)
        self.assertIn("did not report every check", r["reason"])


if __name__ == "__main__":
    unittest.main()
