"""The theorem must use the requested function in the original Python module."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import kernel, verified


@unittest.skipUnless(kernel.LEAN.is_file(), "Requires Lean")
class SelectionTests(unittest.TestCase):
    def test_borrowed_return(self):
        raw = b"def other(x: int): return x+1\ndef target(x: int): return x-1\n"
        original = verified.obligation

        def drift(data, *args):
            return original(data.replace(b"x-1", b"x+1"), *args)

        with patch.object(verified, "obligation", drift), patch.object(
                verified, "return_bytes", return_value=b"x+1"), self.assertRaisesRegex(ValueError, "Lean rejected"):
            verified.prove(raw, "python", "target", "result == x+1", [])

    def test_whole_module(self):
        raw = (b'def other(x: int): return x-1\r\n\r\n'
               b'def target(x: int) -> int:\r\n    """A label.\r\n'
               b'def target(x: int): return x-1\r\n    """\r\n'
               b'    # return x-1\r\n    return (x+1)  # count both ends\r\n')
        report = verified.prove(raw, "python", "target", "result == x+1", [])
        self.assertEqual(report["status"], "kernel_checked")
        text = report["proof"]["theorem"]
        self.assertIn("theorem pythonSelection", text)
        self.assertIn("matchesModule ∧ recoveredNames", text)
        self.assertIn(f"def moduleBytes : WordBytes := {list(raw)}", text)

    def test_python_selection_reader(self):
        path = Path(verified.__file__).parent
        code = "".join((path / file).read_text() for file in
                       ("Affine.lean", "Syntax.lean", "Bindings.lean", "PythonSource.lean"))
        code += "\nopen AffineVC\nset_option maxRecDepth 4096\n"
        head = b"def f(x: int)"
        cases = [
            (b"def f(x: int): return x", b"x"),
            (b"def f(x: int):\n    return x\ndef g(x: int): return x-1", b"x"),
            (b"def g(x: int): return x\ndef f(x: int):\n    return x-1", b"x-1"),
            (b"def f(x: int):\n    return x\ndef f(x: int): return x-1", None),
            (b"def f(x: int):\ndef g(x: int): return x-1", None),
            (b"def f(x: int):\n    return x\n    return x-1", None),
            (b"def g(x: int):\n    def f(x: int): return x", None),
            (b"# def f(x: int): return x", None),
            (b'"""\ndef f(x: int): return x\n"""', None),
            (b'"""\ndef f(x: int): return x', None),
            (b"def f(x: int): return x\nf = g", None),
        ]
        inventory = set()
        for i, (raw, expected) in enumerate(cases):
            inventory.add(f"select{i}")
            rhs = "none" if expected is None else f"some {list(expected)}"
            lines = [list(line) for line in raw.split(b"\n")]
            code += (f"theorem select{i} : selectPython [102] {list(head)} {lines} = {rhs} := by rfl\n"
                     f"#print axioms select{i}\n")
        kernel.check_lean_module(code, inventory)
