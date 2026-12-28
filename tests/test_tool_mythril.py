"""Mythril: a finder for Solidity. Its "no issues" is never a result about the function."""
import json
import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from ap.engine import backends, methods, project
from ap.engine.toolplugins import foundry, mythril as tool

HEAD = "// SPDX-License-Identifier: UNLICENSED\npragma solidity >=0.8.0;\n\n"
SOURCE = HEAD + """\
// requires: lo <= hi
// ensures: lo <= result && result <= hi
function clamp(int64 x, int64 lo, int64 hi) pure returns (int64) {
    if (x < lo) return lo;
    return x > hi ? hi : x;
}

contract Vault {
    uint256 total;
    constructor(uint256 t) { total = t; }

    // ensures: result == a
    function rare(uint256 a) internal pure returns (uint256) { return a == 987654321987 ? 0 : a; }

    // ensures: result >= a
    function plus(uint256 a, uint256 b) public pure returns (uint256) { return a + b; }

    function other(uint256 a) public pure { assert(a != 5); }
    function div(uint256 a, uint256 b) public pure returns (uint256) { return a / b; }
    function wraps(uint256 a) public pure returns (uint256) { unchecked { return a + 1; } }
    function at(uint8 a) public pure returns (uint8) { uint8[4] memory x; return x[a]; }
    function minus(int64 a) public pure returns (int64) { return a < 0 ? -a : a; }
    function both(bool a, bool b) public pure returns (bool) { return a || b; }
    function picky(uint8 a) public pure returns (uint8) { require(a > 200, "small"); return a; }
    function withFee(uint256 amount) public view returns (uint256) { return amount + total / 100; }
}

library Maths {
    function sum(uint256 n) internal pure returns (uint256 s) { for (uint256 i = 0; i < n; i++) s += i; }
    function digit(uint8 a) internal pure returns (uint8) { return a % 10; }
}
"""


def ask(name, requires=(), ensures=(), source=SOURCE, **options):
    return tool.BACKEND.check(source, "solidity", name, {"requires": list(requires), "ensures": list(ensures)}, options)


class WithoutTheTool(unittest.TestCase):
    def test_it_is_a_finder(self):
        self.assertEqual(tool.BACKEND.method, backends.FINDER)
        self.assertEqual(next(m for m in methods.catalogue("solidity")[0]["methods"] if m["method"] == "mythril")["level"], "finds")

    def test_missing(self):
        with mock.patch.object(backends, "find_tool", lambda *a: None):
            self.assertIsNone(tool.BACKEND.detect())
            self.assertIsNone(ask("clamp", ["lo <= hi"], ["result <= hi"]))


@unittest.skipUnless(tool.BACKEND.detect(), "Mythril or solc is not installed")
class MythrilTool(unittest.TestCase):
    def failure(self, *args, **more):
        got = ask(*args, **more)
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        return got["failures"][0]["inputs"]

    def nothing(self, *args, **more):
        got = ask(*args, **more)
        self.assertEqual(got["status"], "inconclusive", got)
        self.assertIn("Mythril found nothing; this tool misses some failures, so that is no evidence", got["reason"])

    def test_through_the_project_also_when_named_by_the_project(self):
        source = SOURCE[:SOURCE.index("    function other")] + "}\n"
        for by_file in (False, True):
            with tempfile.TemporaryDirectory() as d:
                (Path(d) / "unit.sol").write_text(source)
                if by_file:
                    (Path(d) / ".anyproof.json").write_text('{"method": {"solidity": "mythril"}, "enough": "tested"}')
                r = project.check_file(Path(d), "unit.sol", fresh=True, backend="auto" if by_file else "mythril")
            self.assertFalse(r.get("error"))
            got = {f["name"]: f for f in r["functions"]}
            for name in ("Vault.rare", "Vault.plus"):
                f = got[name]
                # the real function was run on the proposed input in Foundry's EVM, where that is installed
                self.assertEqual(f["status"], "counterexample_confirmed" if foundry.BACKEND.detect() else "potential_counterexample", f)
            f = got["clamp"]
            self.assertNotIn(f["status"], ("bounded_proof", "bounded_no_violation", "tool_proved", "counterexample_confirmed", "potential_counterexample"), f)
            self.assertEqual(f["backend"]["status"], "inconclusive")

    def test_planted_failures_it_finds(self):
        self.assertEqual(self.failure("Vault.rare", [], ["result == a"]), {"a": 987654321987})
        i = self.failure("Vault.plus", [], ["result >= a"])
        self.assertGreaterEqual(i["a"] + i["b"], 2 ** 256)
        self.assertEqual(self.failure("Vault.div", [], ["result <= a"])["b"], 0)
        self.assertEqual(self.failure("Vault.wraps", [], ["result > a"]), {"a": 2 ** 256 - 1})
        self.assertEqual(self.failure("Vault.both", [], ["result == (a != b)"]), {"a": True, "b": True})
        self.assertEqual(self.failure("Maths.sum", ["n < 12"], ["result != 45"]), {"n": 10})

    def test_planted_failures_it_misses_are_not_a_pass(self):
        self.nothing("Vault.at", [], ["result == 0"])
        self.nothing("Vault.minus", [], ["result >= 0"])
        self.nothing("Maths.sum", ["n < 12"], ["result != 45"], loop=3)

    def test_right_functions_and_empty_contracts_get_no_positive_result(self):
        self.nothing("clamp", ["lo <= hi"], ["lo <= result && result <= hi"])
        self.nothing("Vault.picky", [], ["result > 200"])
        self.nothing("Vault.rare", ["a > 5", "a < 3"], ["result == 7"])

    def test_what_is_not_stated_is_not_a_result(self):
        self.assertIsNone(ask("Maths.digit", [], ["exists(k, 0, 9, result == k)"]))
        self.assertIsNone(ask("Vault.rare"))
        self.assertIsNone(tool.BACKEND.check(SOURCE, "solidity", "Vault.rare", {"ensures": ["result == a"], "raises": {"E": "a > 3"}}, {}))
        self.assertIn("only pure functions", ask("Vault.withFee", [], ["result >= amount"])["reason"])

    def test_a_tool_that_breaks_or_says_success_without_work(self):
        real = backends.find_tool
        ok = json.dumps({"error": None, "issues": [], "success": True})
        strange = json.dumps({"error": None, "success": True, "issues": [{"swc-id": "110", "tx_sequence": {"steps": [{"input": "0x12345678" + "0" * 64}]}}]})
        with tempfile.TemporaryDirectory() as d:
            exe = os.path.join(d, "myth")
            with mock.patch.object(backends, "find_tool", lambda n, *a: exe if n == "myth" else real(n, *a)):
                for script, nothing in (("echo '%s'" % ok, True), ("echo '%s'; exit 1" % strange, True), ("exit 0", False),
                                        ("echo '%s'; exit 3" % ok, False), ("echo 'The analysis was completed successfully.'", False),
                                        ("echo '%s'" % json.dumps({"error": "it broke", "issues": [], "success": False}), False)):
                    with open(exe, "w", encoding="utf-8") as fh:
                        fh.write("#!/bin/sh\n" + script + "\n")
                    os.chmod(exe, 0o755)
                    got = ask("Vault.rare", [], ["result == a"])
                    self.assertEqual((got["status"], "found nothing" in got["reason"]), ("inconclusive", nothing), (script, got))
                self.assertIsNone(tool.BACKEND.detect())


if __name__ == "__main__":
    unittest.main()
