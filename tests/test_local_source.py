"""Source and host expansion must agree for every supported Python local."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import contracts, kernel, planner, verified
from ap.core import Project
from ap.frontends import adapters

RAW = (b"def other(n: int): return n + 1\n"
       b"def count(n: int, used: int) -> int:\n"
       b'    """Two bytes per remaining item."""\n'
       b"    remaining = n - used  # inclusive zero\n"
       b"    total = remaining * 2\n"
       b"    return total\n"
       b"def tail(n: int): return n - 1\n")
RULES = ["0 <= used <= n <= 100"]


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class LocalSourceTests(unittest.TestCase):
    def test_local_source_bound(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            db = Project(root, adapters())
            name = "count.py"
            (root / name).write_bytes(RAW)
            report = verified.check(db, name, "count", requires=RULES)
            self.assertEqual(report["status"], "kernel_checked", report.get("reason"))
            proof = report["proof"]
            self.assertFalse(proof["direct_return"])
            self.assertIn("readLocalBody names = some e", proof["theorem"])
            self.assertIn(f"def moduleBytes : WordBytes := {list(RAW)}", proof["theorem"])
            bound = report["inferred_bound"]
            self.assertEqual(bound["status"], "kernel_checked", bound.get("reason"))
            self.assertEqual(bound["claim"], "0 <= result <= 200")
            self.assertIn("readLocalBody paramBytes = some inputExpr", bound["proof"]["theorem"])
            (root / "saved.json").write_text(json.dumps(report))
            replay = verified.check(db, name, "count", bound["claim"], RULES, "saved.json")
            self.assertEqual(replay["status"], "kernel_checked", replay.get("reason"))
            (root / name).write_bytes(RAW.replace(b"n - used", b"n + used"))
            stale = verified.check(db, name, "count", bound["claim"], RULES, "saved.json")
            self.assertEqual(stale["status"], "proof_withheld")

    def test_local_drift(self):
        original = verified.obligation
        for change, law in [(RAW.replace(b"n - used", b"n + used"), "result == 2*(n+used)"),
                            (RAW.replace(b"return total", b"return n + 1"), "result == n + 1")]:
            with self.subTest(law=law), patch.object(
                    verified, "obligation", lambda raw, *a: original(change, *a)):
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    verified.prove(RAW, "python", "count", law, RULES)

    def test_local_reader(self):
        code = "".join((ROOT / "ap" / file).read_text() for file in
                       ("Affine.lean", "Syntax.lean", "Bindings.lean", "PythonSource.lean", "PythonLocals.lean"))
        code += "\nopen AffineVC\nset_option maxRecDepth 4096\n"
        header = b"def f(x: int)"
        cases = [
            (b" y = x - 1\r\n z = -(y + 2)\r\n return z", "some (.neg (.plus (.minus .x (.lit 1)) (.lit 2)))"),
            (b" y = z\n z = x\n return y", "none"),
            (b" y = x\n y = y + 1\n return y", "none"),
            (b" x = x + 1\n return x", "none"),
            (b" y = x\n  return y", "none"),
            (b" y = x\n return y\n return x", "none"),
            (b" y = x\n return y\ndef f(x: int): return x", "none"),
            (b" y = x\n unused = unknown\n return y", "none"),
            (b" y = x\n return y * x", "none"),
            (b" y = x; return y", "none"),
        ]
        inventory = set()
        for i, (body, result) in enumerate(cases):
            lines = [list(line) for line in (header + b":\r\n" + body).split(b"\n")]
            inventory.add(f"localCase{i}")
            code += (f"theorem localCase{i} : selectLocals [102] {list(header)} [[120]] {lines} = "
                     f"{result} := by rfl\n#print axioms localCase{i}\n")
        kernel.check_lean_module(code, inventory)

    def test_local_plan(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            db = Project(root, adapters())
            (root / "count.py").write_bytes(RAW)
            contracts.refresh(db, "count.py")
            claim = "0 <= result <= 200"
            contracts.specify(db, "count.py", "count", requires=RULES, ensures=[claim])
            plan = planner.source_plan(db, "count.py", "count", claim)
            self.assertEqual(plan["origin"], "source_contract")
            self.assertFalse(plan["requires_execution"])
            result = contracts.source_proof(db, **plan["certify_args"])
            self.assertEqual(result["status"], "kernel_checked", result.get("reason"))
