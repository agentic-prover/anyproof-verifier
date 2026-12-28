"""A helper's written input contract must agree with its executed guard."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import finite_certificate, kernel

RAW = b"def identity(i: int): return i\ndef caller(n: int): return identity(n)\n"


def evidence(rules):
    return dict(entry="f.py", files={"f.py": ""}, format=finite_certificate.LINEAR_FORMAT,
                feasible_input=[1], calls={"f.py:identity": dict(requires=rules)})


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class HelperTextTests(unittest.TestCase):
    def test_guard_compiler_drift(self):
        # Both the lifted and the independent physical compiler see >=.
        # Only the separate byte grammar still sees the original strict rule.
        def change(source, filename, *args, **kwargs):
            if isinstance(source, str) and source == "1 if (i > 0) else 0":
                source = "1 if (i >= 0) else 0"
            return compile(source, filename, *args, **kwargs)

        with patch.object(kernel, "compile", change, create=True):
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.check(RAW, "caller", "result == n", ["n >= 0"], evidence(["i > 0"]))

    def test_guard_comparisons(self):
        rules = ["0 < i <= 1", "i >= 1", "2 > i", "i == 1", "i != 0"]
        proof = kernel.check(RAW, "caller", "result == n", ["n == 1"], evidence(rules))
        self.assertEqual([g["requirement"] for g in proof["helper_guard_proofs"]], rules)
        source = proof["theorem"].split("def physicalSource ", 1)[1].splitlines()[0]
        for i, rule in enumerate(rules):
            self.assertIn(f"physicalGuard{i} a0_0", source)
            self.assertIn(f"theorem guardAgreement{i}", proof["theorem"])
            self.assertIn(f"AffineVC.textRequires false [[105]] [{list(rule.encode())}]", proof["theorem"])

    def test_guard_inventory(self):
        original = kernel.check_streams

        def omit(*args, **kwargs):
            result = original(*args, **kwargs)
            kwargs["guard_log"].clear()
            return result

        with patch.object(kernel, "check_streams", omit), patch.object(
                kernel, "run_lean", side_effect=AssertionError("missing guard submitted")):
            with self.assertRaisesRegex(ValueError, "Missing or changed helper guard"):
                kernel.check(RAW, "caller", "result == n", ["n > 0"], evidence(["i > 0"]))

    def test_guard_arguments(self):
        raw = (b"def delta(hi: int, lo: int): return hi - lo\n"
               b"def caller(a: int, b: int): return delta(b, a)\n")
        rule = "lo + 1 <= hi"
        cert = dict(entry="f.py", files={"f.py": ""}, format=finite_certificate.LINEAR_FORMAT,
                    feasible_input=[0, 1], calls={"f.py:delta": dict(requires=[rule])})
        proof = kernel.check(raw, "caller", "result == b - a", ["a < b"], cert)
        self.assertEqual(proof["helper_guard_proofs"], [
            dict(helper="f.py:delta", position=0, parameters=["hi", "lo"],
                 requirement=rule, theorem="guardAgreement0")])
