"""Frama-C/WP must not prove a result that comes from a variable without a value."""
import os
import tempfile
import unittest

from ap.engine import backends

SOURCE = """/*@ ensures \\result == 0; assigns \\nothing; */
int minus(int a) { int x; return x - x; }
/*@ ensures \\result == 0; assigns \\nothing; */
int anded(int a) { int x[2]; x[0] = a; return x[1] & 0; }
/*@ ensures \\result == a; assigns \\nothing; */
int later(int a) { int x; x = a; return x; }
/*@ requires n > 0 && \\valid_read(xs + (0 .. n-1)); ensures \\result == xs[0]; assigns \\nothing; */
int first(int *xs, int n) { int k = 0; return xs[k]; }
"""


class Unset(unittest.TestCase):
    def test_when_it_is_asked(self):
        got = {n: backends.FramaC.unset(SOURCE, n) for n in ("minus", "anded", "later", "first", "nothere")}
        self.assertEqual(got, {"minus": True, "anded": True, "later": True, "first": False, "nothere": True})
        self.assertTrue(backends.FramaC.unset("#define V int x\nint f(int a) { V; return x - x; }", "f"))
        self.assertTrue(backends.FramaC.unset("int f(int a) { goto l; int x = 1; l: return x - x; }", "f"))

    def test_frama_c(self):
        tool = backends.FramaC()
        tool.exe = os.path.expanduser("~/.opam/anyproof/bin/frama-c")
        if not tool.detect() and not os.path.isfile(tool.exe or ""):
            self.skipTest("Frama-C is not installed")
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "unit.c")
            with open(path, "w") as fh:
                fh.write(SOURCE)
            got = {n: tool.prove(path, n, 60, tool.unset(SOURCE, n))["status"] for n in ("minus", "anded", "later", "first")}
        self.assertEqual(got, {"minus": "inconclusive", "anded": "inconclusive", "later": "tool_proved", "first": "tool_proved"})


class Strings(unittest.TestCase):
    """WP takes the characters of a string literal for 0."""
    WRONG = ['int f(int b) { return "abc"[1]; }', 'int f(int b) { char s[4] = "abc"; return s[1]; }', 'const char *const s = "abc";\nint f(int b) { return s[1]; }',
             'const char s[4] = "abc";\nint g(void) { return s[1]; }\nint f(int b) { return g(); }', '#define S "abc"\nint f(int b) { return S[1]; }',
             '#define G(x) \\\n  x "abc"[1]\nint f(int b) { G(return); }']

    def test_which_functions_reach_one(self):
        for text in self.WRONG:
            self.assertTrue(backends.FramaC.strings(text, "f"), text)
        self.assertFalse(backends.FramaC.strings('#include "a.h"\n// "abc"\nint g(void) { return "abc"[1]; }\nint f(int b) { return b == \'"\'; }', "f"))

    def test_no_proof(self):
        tool = backends.FramaC()
        if not tool.detect():
            self.skipTest("Frama-C is not installed")
        for text in self.WRONG:
            report = {"functions": [{"name": "f", "status": "unsupported"}], "specs": {"f": {"requires": [], "ensures": ["result == 0"]}}}
            tool.assist_file(text, "c", report, "", {})
            self.assertNotEqual(report["functions"][0]["status"], "tool_proved", text)


if __name__ == "__main__":
    unittest.main()
