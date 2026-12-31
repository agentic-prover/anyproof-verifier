"""VerCors as a chosen deductive method for Java and C: a proof only when VerCors verifies the contract with
the arithmetic of the language checked, and cannot verify `ensures false` for the same function. A
refused proof is never called a counterexample.

VerCors needs 5 to 30 seconds for a function, so few are proved here; the refusals need no tool. The functions are
ones traced execution leaves open: private methods in Java, a forward goto in C."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ap.engine import project  # noqa: E402
from ap.engine.toolplugins import vercors  # noqa: E402

TOOL = vercors.BACKEND
FOUND = TOOL.detect()
POSITIVE = ("tool_proved", "bounded_proof", "bounded_no_violation")

C_GOOD = """
// ensures: result >= 7
int least(int x) {
    if (x > 7) goto end;
    return 7;
end:
    return x;
}
"""

# -7 / 2 is -3 in C; in the contract -7 // 2 is -4. VerCors itself proves this one: it believes the annotation.
C_FLOOR = """
// ensures: result == x // 2
int half(int x) {
    //@ assume false;
    if (x > 7) goto end;
    return x / 2;
end:
    return x / 2;
}
"""

JAVA = """
public class Probe {
    // requires: x >= 0
    // ensures: result == x
    private static int count(int x) {
        int i = 0;
        // invariant: 0 <= i && i <= x
        while (i < x) { i++; }
        return i;
    }
}
"""

# without the adapter's checked arithmetic VerCors proves (short) x == x
JAVA_CAST = """
public class Probe {
    // ensures: result == x
    private static int narrow(int x) { return (short) x; }
}
"""

JAVA_EVER = """
public class Probe {
    // ensures: result == 1
    private static int ever(int x) { while (true) { } }
}
"""


def run(text, name):
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / name).write_text(text, encoding="utf-8")
        return project.check_file(d, name, fresh=True, backend="vercors")["functions"][0]


class Refused(unittest.TestCase):
    """What cannot be stated for VerCors is not asked; no tool is started."""

    def refused(self, lang, text, func="f", **spec):
        self.assertIsNone(TOOL.check(text, lang, func, spec or {"ensures": ["result == 1"]}, {}), text)

    def test_c(self):
        for body in ("return x << 1;", "return x & 1;", "int y; return y;", "int *p = &x; return *p;", "return g(x);",
                     "again: if (x > 3) goto again; return 1;", "exit(0);", "int y = 1; return y++ + y;", "return 7 % x;", "return x % 0;",
                     "return x % -1;", "x %= x; return 1;"):
            self.refused("c", "int k;\nint f(int x) { %s }\n" % body)
        self.refused("c", "double f(double x) { return x; }\n")
        for macro in ("int long", "x y", "f g"):
            self.refused("c", "#define %s\nint f(int x) { return 1; }\n" % macro)
        self.refused("c", "int f(int x) { return x; }\n", ensures=["sorted(result)"])

    def test_java(self):
        for body in ("return k;", "return Math.abs(x);", "return x >> 1;", "return other(x);", "String s = null; return 1;",
                     "System.exit(0); return 1;"):
            self.refused("java", "class A {\n    static int k = 1;\n    static int f(int x) { %s }\n"
                                 "    static int other(int x) { return 1; }\n}\n" % body)
        self.refused("java", "class A {\n    static double f(double x) { return x; }\n}\n")


@unittest.skipUnless(FOUND, "VerCors is not installed")
class Vercors(unittest.TestCase):
    def proved(self, f):
        self.assertEqual(f["status"], "tool_proved", f.get("reason"))
        self.assertIn("vercors", f["backend"]["tool"].lower())

    def open(self, f):
        self.assertNotIn(f["status"], POSITIVE, f.get("reason"))

    def test_c_proved(self):
        self.proved(run(C_GOOD, "t.c"))

    def test_c_division_is_not_floor_and_the_annotation_is_not_believed(self):
        self.open(run(C_FLOOR, "t.c"))

    def test_c_negation_of_the_smallest_int(self):
        """Until 0.9.15 a proof: VerCors itself does not ask whether -x fits, only whether 0 - x does."""
        for body, spec, ok in (("return (long long)(-x);", ["result == -x"], False), ("return 2 * - -x;", ["result == 2 * x"], True)):
            r = TOOL.check("long long f(int x) { %s }\n" % body, "c", "f", {"ensures": spec, "requires": ["x > 0", "x < 9"] if ok else []}, {})
            (self.assertEqual if ok else self.assertNotEqual)(r["status"], "tool_proved", r)

    def test_c_global(self):
        r = TOOL.check("int k = 1;\nint f(int x) { return k; }\n", "c", "f", {"ensures": ["result == 1"]}, {})
        self.assertEqual(r["status"], "inconclusive")

    def test_java_loop_proved(self):
        self.proved(run(JAVA, "Probe.java"))

    def test_java_narrowing(self):
        self.open(run(JAVA_CAST, "Probe.java"))

    def test_java_that_never_returns(self):
        self.open(run(JAVA_EVER, "Probe.java"))


if __name__ == "__main__":
    unittest.main()
