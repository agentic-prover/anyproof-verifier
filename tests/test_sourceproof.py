"""Check the formal expression reader independently of both host renderers."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import kernel, verified


class ExpressionBytes(unittest.TestCase):
    def test_exact_slice(self):
        self.assertEqual(verified.return_bytes(
            b'def f(x: int): return ((x - 1) * 2) # end', 'python', 'f'), b'((x - 1) * 2)')
        self.assertIsNone(verified.return_bytes(
            b'def f(x: int):\n y = x + 1\n return y', 'python', 'f'))

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_shared_drift(self):
        # Simulate both host renderers switching minus to plus.
        raw = b'int size(int x) { return x - 1; }'
        original = verified.obligation

        def drift(data, *args):
            return original(data.replace(b'-', b'+'), *args)

        with patch.object(verified, "obligation", drift), self.assertRaises(ValueError):
            verified.prove(raw, "c", "size", "result == x + 1", ["0 <= x <= 10"])

    @unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
    def test_reader(self):
        path = Path(verified.__file__).parent
        code = (path / "Affine.lean").read_text() + (path / "Syntax.lean").read_text()
        code += "\nopen AffineVC\n"
        cases = {b'x-1-2': 'some (.minus (.minus .x (.lit 1)) (.lit 2))',
                 b'-x + 2*(y-1)': 'some (.plus (.neg .x) (.left 2 (.minus .y (.lit 1))))',
                 b'12 + y * 4': 'some (.plus (.lit 12) (.right .y 4))',
                 b'x y': 'none', b'x+': 'none', b'01': 'none', b'x)': 'none',
                 b'x*y': 'none', b'unknown': 'none', b'x/2': 'none'}
        inventory = set()
        for i, (text, expected) in enumerate(cases.items()):
            inventory.add(f"parse{i}")
            code += f"theorem parse{i} : readArithmetic [[120],[121]] {list(text)} = {expected} := by rfl\n"
            code += f"#print axioms parse{i}\n"
        kernel.check_lean_module(code, inventory)
