"""Foundry's fuzzer on Solidity functions, and the run of one given input on the real function."""
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from ap.engine import project, testing
from ap.engine.toolplugins import foundry as tool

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
    uint256 immutable_free = 1;
    constructor(uint256 t) { require(t == 77); total = t; }

    // ensures: result >= a && result >= b
    function larger(uint256 a, uint256 b) internal pure returns (uint256) {
        return a >= b ? a : a;      // wrong: the second branch should be b
    }

    // ensures: result >= a
    function plus(uint256 a, uint256 b) public pure returns (uint256) { return a + b; }

    // ensures: result > 200
    function picky(uint8 a) public pure returns (uint8) { require(a > 200, "small"); return a; }

    // ensures: result >= amount
    function withFee(uint256 amount) public view returns (uint256) { return amount + total / 100; }
}

library Maths {
    // requires: a <= 1000 && b <= 1000
    // ensures: result == a + b
    function sum(uint16 a, uint16 b) internal pure returns (uint16 r) { r = a + b; }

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

    // ensures: result >= 0
    function sig(uint8 a) internal pure returns (uint8) { return msg.data.length > 40 ? a : 0; }
}
"""


def check(source, method="foundry"):
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "unit.sol").write_text(source)
        report = project.check_file(Path(d), "unit.sol", fresh=True, backend=method)
    return {f["name"]: f for f in report["functions"]}


@unittest.skipUnless(HAVE, "forge or solc is not installed")
class Fuzzer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = check(SOURCE)

    def test_correct_functions_are_tested_not_proved(self):
        for name in ("clamp", "Maths.sum", "Vault.picky"):
            f = self.got[name]
            self.assertEqual(f["status"], "tested_no_violation", f)
            self.assertEqual((f["backend"]["tool"], f["backend"]["runs"]), ("foundry", tool.RUNS))
            self.assertIn("%d generated inputs" % tool.RUNS, f["reason"])
            self.assertIn("not a proof", f["reason"])

    def test_wrong_result_and_overflow(self):
        f = self.got["Vault.larger"]
        self.assertIn(f["status"], ("potential_counterexample", "counterexample_confirmed"))
        i = f["backend"]["failures"][0]["inputs"]
        self.assertLess(i["a"], i["b"])
        f = self.got["Vault.plus"]
        self.assertIn(f["status"], ("potential_counterexample", "counterexample_confirmed"))
        item = f["backend"]["failures"][0]
        self.assertGreaterEqual(item["inputs"]["a"] + item["inputs"]["b"], 2 ** 256)
        self.assertIn("0x11", item["what"])

    def reason(self, name):
        f = self.got[name]
        self.assertNotIn(f["status"], ("tested_no_violation", "bounded_proof", "bounded_no_violation", "tool_proved",
                                       "potential_counterexample"), f)
        return (f.get("backend") or {}).get("reason") or ""

    def test_what_is_not_a_pass(self):
        self.assertIn("gave up", self.reason("Maths.never"))
        self.assertIn("no value in 256 bits", self.reason("Maths.wraps"))
        self.assertIn("gas", self.reason("Maths.spins"))
        self.assertIn("only pure functions", self.reason("Vault.withFee"))
        self.assertIn("msg.data", self.reason("Maths.sig"))
        self.assertEqual(self.reason("Maths.digit"), "")            # a quantifier is not stated: not asked
        self.assertIsNone(tool.BACKEND.check(SOURCE, "solidity", "clamp", {"raises": {"x": "x < 0"}}, {}))

    def test_rejected_inputs_are_not_counted(self):
        # about one input in five is accepted: 50 runs need more than 60 rejected ones
        spec = {"ensures": ["result > 200"]}
        few = tool.BACKEND.check(SOURCE, "solidity", "Vault.picky", spec, {"runs": 50, "rejects": 60})
        self.assertEqual(few["status"], "inconclusive", few)
        self.assertIn("gave up", few["reason"])

    def test_one_given_input(self):
        larger, plus = {"ensures": ["result >= a && result >= b"]}, {"ensures": ["result >= a"]}
        run = lambda n, s, i: tool.confirm(SOURCE, n, s, i)
        self.assertEqual(run("Vault.larger", larger, {"a": 1, "b": 2}),
                         {"inputs": {"a": 1, "b": 2}, "outcome": "returns 1", "clause": larger["ensures"][0]})
        self.assertIsNone(run("Vault.larger", larger, {"a": 2, "b": 1}))
        f = run("Vault.plus", plus, {"a": 2 ** 256 - 1, "b": 1})
        self.assertEqual((f["clause"], f["outcome"][:11]), (None, "reverts wit"))
        # not a value of the type, an input outside the requires clauses, a declined input: no failure
        self.assertIsNone(run("Vault.plus", plus, {"a": 2 ** 256, "b": 1}))
        self.assertIsNone(run("Vault.plus", dict(plus, requires=["b == 0"]), {"a": 2 ** 256 - 1, "b": 1}))
        self.assertIsNone(run("Vault.picky", {"ensures": ["result > 200"]}, {"a": 3}))
        half = {"ensures": ["result == x"]}
        f = run("clamp", half, {"x": -9, "lo": -5, "hi": 5})
        self.assertEqual(f["outcome"], "returns -5")

    def test_confirmation_through_the_proposed_shared_change(self):
        with mock.patch.object(testing, "confirm", lambda text, lang, name, spec, inputs, seen=None, big=None: tool.confirm(text, name, spec, inputs)):
            f = check(SOURCE)["Vault.larger"]
        self.assertEqual(f["status"], "counterexample_confirmed", f)


if __name__ == "__main__":
    unittest.main()
