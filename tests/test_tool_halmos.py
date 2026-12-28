"""Halmos (symbolic execution of EVM bytecode, bounded) on Solidity functions."""
import tempfile
import unittest
from pathlib import Path

from ap.engine import project
from ap.engine.toolplugins import foundry, halmos as tool

HAVE = tool.BACKEND.detect()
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
    constructor(uint256 t) { total = t; }

    // ensures: result == a
    function rare(uint256 a) internal pure returns (uint256) { return a * 3 / 3 == 987654321987 ? 0 : a; }

    // ensures: result >= a
    function plus(uint256 a, uint256 b) public pure returns (uint256) { return a + b; }

    // ensures: result <= a
    function div(uint256 a, uint256 b) public pure returns (uint256) { return a / b; }

    // ensures: result == 0
    function at(uint8 a) public pure returns (uint8) { uint8[4] memory x; return x[a]; }

    // ensures: result > 200
    function picky(uint8 a) public pure returns (uint8) { require(a > 200, "small"); return a; }

    // ensures: result >= amount
    function withFee(uint256 amount) public view returns (uint256) { return amount + total / 100; }
}

library Maths {
    // requires: n <= 5
    // ensures: result == n
    function count(uint256 n) internal pure returns (uint256 s) { while (s < n) s++; }

    // requires: n <= 50
    // ensures: result == n
    function long(uint256 n) internal pure returns (uint256 s) { while (s < n) s++; }

    // requires: a > 5
    // requires: a < 3
    // ensures: result == a + 1
    function never(uint8 a) internal pure returns (uint8) { return a; }

    // ensures: result == a + b
    function wraps(uint256 a, uint256 b) internal pure returns (uint256) { unchecked { return a + b; } }

    // ensures: exists(k, 0, 9, result == k)
    function digit(uint8 a) internal pure returns (uint8) { return a % 10; }
}
"""


@unittest.skipUnless(HAVE, "halmos, forge or solc is not installed")
class Symbolic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "unit.sol").write_text(SOURCE)
            report = project.check_file(Path(d), "unit.sol", fresh=True, backend="halmos")
        cls.got = {f["name"]: f for f in report["functions"]}

    def test_correct_functions_are_bounded_not_proved(self):
        for name in ("clamp", "Maths.count", "Vault.picky"):
            f = self.got[name]
            self.assertEqual(f["status"], "bounded_proof", f)
            self.assertEqual((f["backend"]["tool"], f["backend"]["bound"]), ("halmos", tool.LOOP))
            for words in ("at most %d times" % tool.LOOP, "array-length", "beyond these limits"):
                self.assertIn(words, f["reason"])

    def test_failures_and_every_panic_code(self):
        def inputs(name):
            f = self.got[name]
            self.assertIn(f["status"], ("potential_counterexample", "counterexample_confirmed"), f)
            return f["backend"]["failures"][0]["inputs"]
        i = inputs("Vault.plus")                                      # Panic 0x11
        self.assertGreaterEqual(i["a"] + i["b"], 2 ** 256)
        self.assertEqual(inputs("Vault.div")["b"], 0)                 # Panic 0x12
        self.assertGreaterEqual(inputs("Vault.at")["a"], 4)           # Panic 0x32
        # and the real EVM agrees with Halmos on the proposed input
        real = foundry.confirm(SOURCE, "Vault.plus", {"ensures": ["result >= a"]}, i)
        self.assertIn("0x11", real["outcome"])

    def test_a_rare_wrong_value_is_found(self):
        spec = {"requires": ["a < 1000000000000000"], "ensures": ["result == a"]}
        r = tool.BACKEND.check(SOURCE, "solidity", "Vault.rare", spec, {})
        self.assertNotIn(r["status"], ("bounded_proof", "bounded_no_violation"), r)
        if r["status"] == "potential_counterexample":
            self.assertEqual(r["failures"][0]["inputs"], {"a": 987654321987})

    def test_what_is_not_a_pass(self):
        def reason(name):
            f = self.got[name]
            self.assertNotIn(f["status"], ("tested_no_violation", "bounded_proof", "bounded_no_violation", "tool_proved",
                                           "potential_counterexample"), f)
            return (f.get("backend") or {}).get("reason") or ""
        self.assertIn("not every path was explored", reason("Maths.long"))
        self.assertIn("no input that meets", reason("Maths.never"))
        self.assertIn("no value in 256 bits", reason("Maths.wraps"))
        self.assertIn("only pure functions", reason("Vault.withFee"))
        self.assertEqual(reason("Maths.digit"), "")                  # a quantifier is not stated: not asked

    def test_timeout_is_not_a_pass(self):
        r = tool.BACKEND.check(SOURCE, "solidity", "clamp", {"requires": ["lo <= hi"], "ensures": ["result <= hi"]},
                               {"timeout": 0.05})
        self.assertEqual(r["status"], "inconclusive")
        self.assertIn("timed out", r["reason"])


if __name__ == "__main__":
    unittest.main()
