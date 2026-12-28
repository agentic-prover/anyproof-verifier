"""Kontrol as a chosen method for Solidity: a proof only of the contract as written, else no claim."""
import unittest

from ap.engine.toolplugins import foundry, kontrol

HEAD = "// SPDX-License-Identifier: MIT\npragma solidity >=0.8.0;\n"
unit = lambda body: HEAD + "contract C {\n%s\n}\n" % body
ask = lambda body, requires, ensures: kontrol.BACKEND.check(unit(body), "solidity", "C.f", {"requires": requires, "ensures": ensures}, {"timeout": 300})
PASSED = "PROOF PASSED: test%ap_Test.prove_contract(uint256):0\n"
PROOF = {"type": "APRProof", "admitted": False, "bounded": [], "subproof_ids": [], "node_refutations": {}}


class TestJudge(unittest.TestCase):
    """The reading of Kontrol's answer; needs no tool."""
    plan = {"requires": [], "ensures": ["result == a"]}

    def judge(self, said=PASSED, code=0, **proof):
        return kontrol.Kontrol.judge(self.plan, {"runs": 256}, said, code, dict(PROOF, **proof))["status"]

    def test_only_a_whole_proof_counts(self):
        self.assertEqual(self.judge(), "tool_proved")
        for change in ({"admitted": True}, {"bounded": [7]}, {"subproof_ids": ["x"]}, {"node_refutations": {"1": "x"}}, {"type": "EqualityProof"},
                       {"code": 1}, {"said": ""}, {"said": PASSED * 2}, {"said": PASSED.replace("PASSED", "FAILED")}):
            with self.subTest(change):
                self.assertEqual(self.judge(**change), "inconclusive")
        self.assertEqual(kontrol.Kontrol.judge(self.plan, {"runs": 256}, PASSED, 0, {})["status"], "inconclusive")


@unittest.skipUnless(kontrol.BACKEND.detect() and foundry.BACKEND.detect(), "Kontrol, forge or solc is not installed")
class TestKontrol(unittest.TestCase):
    def test_decided_before_a_proof(self):
        for body, requires, ensures, status in (
                ("function f(uint256 a) public pure returns (uint256) { unchecked { return a + 1; } }", [], ["result > a"], "potential_counterexample"),
                ("function f(uint256 a) public pure returns (uint8) { return uint8(a); }", [], ["result == a"], "potential_counterexample"),
                ("function f(uint256 a) public pure returns (uint256) { return a; }", ["a < 5 && a > 5"], ["result == 99"], "inconclusive"),
                ("function f(uint256 a) public pure returns (uint256) { return a; }", [], ["result + 1 > a"], "inconclusive"),
                ("function setUp() public {}\nfunction f(uint256 a) public pure returns (uint256) { return a; }", [], ["result == a"], "inconclusive")):
            with self.subTest(body):
                got = ask(body, requires, ensures)
                self.assertEqual(got["status"], status, got)

    def test_a_proof(self):
        got = ask("function f(uint256 a, uint256 b) public pure returns (uint256) { if (a > b) return a; return b; }", [],
                  ["result >= a && result >= b"])
        self.assertEqual(got["status"], "tool_proved", got)
        self.assertIn("Gas is not covered", got["reason"])


if __name__ == "__main__":
    unittest.main()
