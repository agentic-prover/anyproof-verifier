"""Regression tests for two false positives found in the 2026-12-26 audit."""
import ast
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import contracts, ranges

CLAMP = '''def clamp(x, lower, upper):
    if lower > upper:
        raise ValueError("bad")
    return max(lower, min(x, upper))
'''


def verdicts(text):
    raw = text.encode()
    unit = dict(clauses=[], lines=[1, 4], fingerprint="f", next=1)
    contract = dict(sha256=contracts.digest(raw), units=dict(clamp=unit))
    tree = ast.parse(text)
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "clamp")
    unit["lines"] = [fn.lineno, fn.end_lineno]
    ranges.infer(contract, raw)
    return [(c.get("evidence") or {}).get("status") for c in unit["clauses"]]


class Shadowing(unittest.TestCase):
    def test_builtin_clamp_is_still_modelled(self):
        self.assertEqual(verdicts(CLAMP), ["proved"])

    def test_no_verdict_when_a_builtin_is_rebound(self):
        for extra in ("def min(a, b):\n    return a + b\n",
                      "def max(a, b):\n    return 0\n",
                      "from other import min\n",
                      "from other import *\n",
                      "import other as max\n",
                      "min = lambda a, b: b\n",
                      "class ValueError(Exception):\n    pass\n",
                      "import builtins\nbuiltins.min = lambda a, b: b\n",
                      "def setup():\n    global max\n    max = sum\n",
                      "for min in []:\n    pass\n"):
            self.assertEqual(verdicts(CLAMP + extra), [], extra)
            self.assertEqual(verdicts(extra + CLAMP), [], extra)


class InferredClaim(unittest.TestCase):
    def test_inferred_claim_is_marked_and_never_exits_as_success(self):
        root = Path(__file__).resolve().parents[1]
        text = (root / "ap" / "verified.py").read_text()
        self.assertIn('result["claim_origin"] = "inferred from the implementation"', text)
        main = (root / "anyproof.py").read_text()
        guard = main.index('if result.get("claim_origin"):')
        success = main.index('return 0 if result["status"] in ("kernel_checked", "all_claims_checked") else 2')
        self.assertLess(guard, success)
        self.assertIn("return 4", main[guard:success])


if __name__ == "__main__":
    unittest.main()
