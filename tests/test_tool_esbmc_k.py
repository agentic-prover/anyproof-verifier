"""ESBMC's k-induction for C: what counts as a proof, what blocks one, and that its inputs are read."""
import unittest

from ap.engine import backends
from ap.engine.toolplugins import esbmc_k

TOOL = esbmc_k.BACKEND


class Text(unittest.TestCase):
    def test_a_function_that_calls_itself_is_found(self):
        self.assertTrue(esbmc_k.recursive("int f(int n) { return n <= 0 ? 0 : f(n - 1); }"))
        self.assertTrue(esbmc_k.recursive("int g(int);\nint f(int n) { return g(n); }\nint g(int n) { if (n) { return f(n - 1); } return 0; }"))
        self.assertFalse(esbmc_k.recursive("int g(int n) { return n; }\nint f(int n) { return g(g(n)); } // f(n)"))

    def test_what_blocks_a_proof(self):
        self.assertEqual(esbmc_k.blockers("int f(int a, int b) { return (a / b) >> b; }"), [])
        for text in ("int t[3]; int f(int a) { return t[a]; }", "int f(int a) { static int n; return n++; }", "int g(int);\nint f(int a) { return g(a); }",
                     "int f(int a) { return (int)(a * 0.5); }", "int f(int a) { return a ? f(a - 1) : 0; }",
                     "struct p { int a; int b; }; int f(int a) { struct p x; x.a = a; return x.b; }"):
            self.assertTrue(esbmc_k.blockers(text), text)


@unittest.skipUnless(TOOL.detect(), "ESBMC is not installed")
class Runs(unittest.TestCase):
    def ask(self, text, ens, req=()):
        return TOOL.check(text, "c", "f", {"requires": list(req), "ensures": [ens]}, {"timeout": 20}) or {"status": None}

    def test_loops_without_a_bound(self):
        got = self.ask("int f(int a) { int i = 0; while (i < a) i++; return i; }", "result >= a")
        self.assertEqual(got["status"], "tool_proved", got)

    def test_failures_and_their_inputs(self):
        got = self.ask("int f(int a) { return -a; }", "1 == 1")
        self.assertEqual((got["status"], got["failures"][0]["inputs"]), ("potential_counterexample", {"a": -2 ** 31}))
        for text, req in (("int f(int a, int b) { return a / b; }", []), ("int f(int a, int b) { return a / b; }", ["b != 0"]), ("int f(int a, int b) { return a % b; }", ["b != 0"]),
                          ("int f(int a, int b) { return a >> b; }", ["b >= 0"])):
            self.assertEqual(self.ask(text, "1 == 1", req)["status"], "potential_counterexample", text)

    def test_variables_without_a_value(self):
        for text in ("int f(int a) { int x; return x - x; }", "int f(int a) { unsigned char r; if (a) r = 0; return r * 0; }",
                     "int f(int a) { int x, i = 0; while (i < a) { x = 0; i++; } return x * 0; }", "int f(int a) { goto l; int z = 0; l: return z * 0; }"):
            self.assertNotEqual(self.ask(text, "result == 0")["status"], "tool_proved", text)
        got = self.ask("int f(int a) { int x, i = 0; while (i < a) { x = 0; i++; } if (a > 0) return x * 0; return 0; }", "result == 0")
        self.assertEqual(got["status"], "tool_proved", got)

    def test_a_late_failure_is_never_a_proof(self):
        late = "int f(int a) { int i = 0; for (;;) { if (i == 700) return 1; i++; } }"
        self.assertNotEqual(self.ask(late, "result == 0")["status"], "tool_proved")

    def test_nothing_is_proved_about_a_call_that_never_happens_or_never_returns(self):
        self.assertEqual(self.ask("int f(int a) { while (1); return 0; }", "result == 1")["status"], "inconclusive")
        self.assertEqual(self.ask("int f(int a) { return 0; }", "result == 1", ["a > 0", "a < 0"])["status"], "inconclusive")
        self.assertEqual(self.ask("int f(int a) { if (a <= 0) return 0; return f(a - 1); }", "result == 0")["status"], "inconclusive")


if __name__ == "__main__":
    unittest.main()
