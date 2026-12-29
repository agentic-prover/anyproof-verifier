"""The gate ends when functions that call each other reach something it refuses (0.9.3 went round for ever)."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CODE = '''
from ap.engine import universal
text = """
def even(n: int) -> bool:
    return True if n == 0 else odd(n - 1)

def odd(n: int) -> bool:
    return False if n == 0 else even(n - 1) and strange(n)

def start(n: int) -> bool:
    return even(n)
"""
for f in ("start", "even", "odd"):
    try:
        universal.gate_python(text.replace("strange(n)", "open(n)"), f)
        print("accepted")
    except universal.Refused as e:
        print("refused", e)
'''


class Ends(unittest.TestCase):
    def test_mutual_recursion(self):
        r = subprocess.run([sys.executable, "-c", CODE], capture_output=True, text=True, timeout=60, cwd=ROOT)
        self.assertEqual(r.stdout.count("refused"), 3, r.stdout + r.stderr)


if __name__ == "__main__":
    unittest.main()
