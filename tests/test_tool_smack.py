"""SMACK as a chosen bounded method for C: bit-vectors, loops unrolled to a limit. A violation is an input that
AnyProof runs on the real function where it can; no violation is never called a proof.

The functions have a forward goto, which traced execution leaves open."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ap.engine import project  # noqa: E402
from ap.engine.toolplugins import smack  # noqa: E402

TOOL = smack.BACKEND
FOUND = TOOL.detect()
WRONG = ("counterexample_confirmed", "potential_counterexample")

FILE = """
// requires: x > -1000 and x < 1000
// ensures: result == x + 1
int next(int x) { if (x > 7) goto end; return x + 1;
end: return x + 1; }

// ensures: result == x // 2
int half(int x) { if (x > 7) goto end; return x / 2;
end: return x / 2; }

// ensures: result > x
int more(int x) { if (x > 7) goto end; return x + 1;
end: return x + 1; }

// ensures: result > x
unsigned wrap(unsigned x) { if (x > 7) goto end; return x + 1u;
end: return x + 1u; }

// ensures: result == x
int narrow(int x) { if (x > 7) goto end; return (short) x;
end: return (short) x; }

// ensures: a < 0 ==> result == 1
int mixed(int a, unsigned b) { if (a > 7) goto end; return a < b;
end: return a < b; }

// requires: x > 3 and x < 3
// ensures: result == 77
int vacuous(int x) { if (x > 7) goto end; return 1;
end: return 2; }

// ensures: result == 77
int ever(int x) { if (x > 7) goto end; x = 1;
end: while (1) { } return 0; }
"""


def run(text):
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "t.c").write_text(text, encoding="utf-8")
        return {f["name"]: f for f in project.check_file(d, "t.c", fresh=True, backend="smack")["functions"]}


class Refused(unittest.TestCase):
    def test_refused(self):
        for text in ("double f(double x) { return x; }\n", "int f(int *x) { return *x; }\n",
                     "void __VERIFIER_assume(int);\nint f(int x) { __VERIFIER_assume(0); return 1; }\n",
                     "void __SMACK_code(const char *, ...);\nint f(int x) { __SMACK_code(\"assume false;\"); return 1; }\n"):
            self.assertIsNone(TOOL.check(text, "c", "f", {"ensures": ["result == 1"]}, {}), text)
        self.assertIsNone(TOOL.check("int f(int x) { return x; }\n", "c", "f", {"ensures": ["sorted(result)"]}, {}))


@unittest.skipUnless(FOUND, "SMACK is not installed")
class Smack(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = run(FILE)

    def wrong(self, name):
        f = self.got[name]
        self.assertIn(f["status"], WRONG, f.get("reason"))
        return f["backend"]["failures"][0]["inputs"]

    def test_bounded(self):
        f = self.got["next"]
        self.assertEqual(f["status"], "bounded_proof", f.get("reason"))
        self.assertIn("smack", f["backend"]["tool"].lower())
        self.assertIn("beyond these limits", f["reason"])

    def test_division_is_not_floor(self):
        x = self.wrong("half")["x"]
        self.assertTrue(x < 0 and x % 2)

    def test_overflow_and_wrap(self):
        self.assertEqual(self.wrong("more")["x"], 2 ** 31 - 1)
        self.assertEqual(self.wrong("wrap")["x"], 2 ** 32 - 1)

    def test_conversions(self):
        x = self.wrong("narrow")["x"]
        self.assertFalse(-2 ** 15 <= x < 2 ** 15)
        self.assertLess(self.wrong("mixed")["a"], 0)

    def test_nothing_checked_is_not_positive(self):
        for name in ("vacuous", "ever"):
            self.assertNotIn(self.got[name]["status"], ("bounded_proof", "bounded_no_violation", "tool_proved"), name)

    def test_bool_input_is_read(self):
        r = TOOL.check("#include <stdbool.h>\nint f(bool b) { return b ? 2 : 0; }\n", "c", "f", {"ensures": ["result == 0"]}, {})
        self.assertEqual(r["failures"][0]["inputs"], {"b": True})


if __name__ == "__main__":
    unittest.main()
