"""SAW as a deductive tool for C: every path of the bitcode followed to its end, no loop bound. A proof
also says that every call returns; a loop the input drives without a limit is inconclusive."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ap.engine import backends, project  # noqa: E402
from ap.engine.toolplugins import saw  # noqa: E402

TOOL = saw.BACKEND
FOUND = TOOL.detect()
INT_MAX, INT_MIN = 2 ** 31 - 1, -2 ** 31

# up to 2 to the power 12 paths: traced execution leaves this one open
PROVED = """
// requires: n >= 0 and n <= 12
// ensures: result >= 0 and result <= n
int bits(int n, int k) {
    int x = 0;
    while (n > 0) { if (k % 2 == 1) x++; k = k / 2; n--; }
    return x;
}
"""
WRONG = PROVED.replace("result <= n", "result < 12")


def check(source):
    with tempfile.TemporaryDirectory() as d:
        Path(d, "unit_saw.c").write_text(source, encoding="utf-8")
        report = project.check_file(d, "unit_saw.c", fresh=True, backend="saw")
    return {f["name"]: f for f in report["functions"]}


def ask(text, func="f", **spec):
    return TOOL.check(text + "\n", "c", func, spec, {})


@unittest.skipUnless(FOUND, "SAW with a clang it can read is not installed")
class SawTool(unittest.TestCase):
    def status(self, want, text, **spec):
        r = ask(text, **spec)
        self.assertEqual(r["status"], want, r)
        return r

    def test_registered_as_a_deductive_tool(self):
        self.assertIs(next(b for b in backends.REGISTRY if b.name == "saw"), TOOL)
        self.assertEqual((TOOL.method, TOOL.executes_code), (backends.DEDUCTIVE, False))

    def test_proof_through_the_project(self):
        f = check(PROVED)["bits"]
        self.assertEqual(f["status"], "tool_proved", f.get("reason"))
        self.assertEqual(f["backend"]["tool"], "saw")
        self.assertTrue(f["backend"]["terminates"])

    def test_wrong_function_fails_on_the_real_function(self):
        f = check(WRONG)["bits"]
        self.assertEqual(f["status"], "counterexample_confirmed", f.get("reason"))
        item = f["backend"]["failures"][0]
        n, k, x = item["inputs"]["n"], item["inputs"]["k"], 0
        self.assertEqual(n, 12)
        while n > 0:
            x, k, n = x + (k > 0 and k % 2 == 1), int(k / 2), n - 1
        self.assertGreaterEqual(x, 12)

    def test_runtime_checks(self):
        for text, spec, good in (
                ("int f(int x) { return x + 1; }", {}, lambda i: i["x"] == INT_MAX),
                ("int f(int x) { return -x; }", {}, lambda i: i["x"] == INT_MIN),
                ("int f(int x, int y) { return x / y; }", {"requires": ["y != 0"]}, lambda i: i == {"x": INT_MIN, "y": -1}),
                ("int f(int x, int y) { return x % y; }", {}, lambda i: i["y"] == 0 or i == {"x": INT_MIN, "y": -1}),
                ("unsigned f(unsigned x, int s) { return x >> s; }", {}, lambda i: not 0 <= i["s"] < 32),
                ("int f(int x) { return x << 3; }", {}, lambda i: not 0 <= i["x"] < 2 ** 28),
                ("int f(int i) { int v[3] = {1, 2, 3}; return v[i]; }", {}, lambda i: not 0 <= i["i"] < 3),
                ("int f(int i) { int v; if (i > 0) v = 1; return v; }", {}, lambda i: i["i"] <= 0)):
            r = self.status("potential_counterexample", text, ensures=["True"], **spec)
            self.assertTrue(good(r["failures"][0]["inputs"]), (text, r))
            self.assertEqual(r["failures"][0]["line"], 1)

    def test_clause_values_are_mathematical(self):
        same = "unsigned long long f(unsigned long long a) { return a; }"
        r = self.status("potential_counterexample", same, ensures=["result + 1 <= 18446744073709551615"])
        self.assertEqual(r["failures"][0]["inputs"], {"a": 2 ** 64 - 1})
        self.status("tool_proved", same, ensures=["result + 1 > a"])
        self.status("potential_counterexample", "unsigned f(unsigned a) { return a + 1u; }", ensures=["result > a"])
        self.status("potential_counterexample", "short f(int a) { return a; }", ensures=["result == a"])
        r = self.status("potential_counterexample", "int f(_Bool a, short b) { return a ? b : 0; }", ensures=["result != -32768"])
        self.assertEqual(r["failures"][0]["inputs"], {"a": True, "b": -32768})
        # a term that may need more than 128 bits, and a divisor that may be zero: not stated, so not asked
        self.assertIsNone(ask(same, ensures=["result * result >= 0"]))
        self.assertIsNone(ask(same, ensures=["result // a == 1"]))
        self.assertIsNone(ask("int f(int *p) { return 0; }", ensures=["result == 0"]))

    def test_contradictory_requires_and_impossible_result(self):
        same = "int f(int n) { return n; }"
        r = self.status("inconclusive", same, requires=["n > 5", "n < 3"], ensures=["result == 7"])
        self.assertIn("no input", r["reason"])
        self.status("potential_counterexample", same, requires=["n > 5"], ensures=["1 == 0"])

    def test_loop_without_a_limit_is_not_a_proof(self):
        before, saw.SECONDS = saw.SECONDS, 8
        try:
            r = self.status("inconclusive", "int f(int n) { int i = 0; while (i < n) i++; return i; }",
                            requires=["n >= 0"], ensures=["result == n"])
            self.assertIn("did not finish", r["reason"])
            self.status("inconclusive", "int f(int n) { while (n == 77) {} return n; }", ensures=["result == n"])
        finally:
            saw.SECONDS = before

    def test_what_is_not_modelled_is_not_a_proof(self):
        for text, spec in (
                ("int c = 0;\nint f(int n) { return c; }", {"ensures": ["result == 0"]}),
                ("int f(int n) { static int c; return c++; }", {"ensures": ["result == 0"]}),
                ("int g(int);\nint f(int n) { return g(n) - g(n); }", {"ensures": ["result == 0"]}),
                ("int f(int n) { int *p; { int x = n; p = &x; } return *p; }", {"ensures": ["result == n"]}),
                ("int f(int n) { double d = n; return d == n; }", {"ensures": ["result == 1"]}),
                ("int f(int n) { volatile int v = n; return v; }", {"ensures": ["result == n"]}),
                ("int f(int n) { int i = n & 7; i = i++ + 1; return i; }", {"ensures": ["result == result"]}),
                ("#include <stdlib.h>\nint f(int n) { return abs(n); }", {"requires": ["n > -5"], "ensures": ["result >= 0"]})):
            self.status("inconclusive", text, **spec)

    def test_names_with_another_meaning(self):
        for text in ("#define int long long\nint f(int n) { return n + 1; }",
                     "#if 0\nint f(int n) { return n + 1; }\n#else\nint f(int n) { return 0; }\n#endif",
                     "#define __int128 int\nint f(int n) { return n; }",
                     "int anyproof_fdiv(int a, int b) { return 0; }\nint f(int n) { return n; }"):
            r = ask(text, ensures=["result == n + 1"])
            self.assertNotEqual((r or {}).get("status"), "tool_proved", text)
        r = ask("int abs(int n) { return -7; }\nint f(int n) { return abs(n); }", ensures=["result >= 0"])
        self.assertNotEqual(r["status"], "tool_proved")


if __name__ == "__main__":
    unittest.main()
