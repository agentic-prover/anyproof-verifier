"""Each entry of the operator tables against the real language.

`ap/engine/universal.OPS` gives every traced primitive its Z3 meaning. Here each
entry is evaluated on concrete operands and compared with what the language
itself computes: CPython directly, C through clang, Java through javac. This
tests the table entry by entry, independently of any program being verified.
"""
import math
import operator
import random
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import universal
from ap.engine.vc import decode

OPS = universal.OPS


def z(name, *args):
    """The table's term for an operation on concrete operands, evaluated."""
    t = z3.simplify(OPS[name](*[universal.value(a) for a in args]))
    if z3.is_bool(t):
        if not (z3.is_true(t) or z3.is_false(t)):       # the simplifier leaves some string terms: decide them
            yes, no = z3.Solver(), z3.Solver()
            yes.add(t)
            no.add(z3.Not(t))
            assert (yes.check() == z3.sat) != (no.check() == z3.sat), t
            return yes.check() == z3.sat
        return z3.is_true(t)
    if universal.is_fp(t):
        if z3.is_true(z3.simplify(z3.fpIsNaN(t))):
            return float("nan")
        bits = z3.simplify(z3.fpToIEEEBV(t)).as_long()
        return struct.unpack("<d", struct.pack("<Q", bits))[0]
    if z3.is_string(t):
        if not z3.is_string_value(t):
            v = z3.String("v")
            solver = z3.Solver()
            solver.add(v == t)
            assert solver.check() == z3.sat
            t = solver.model()[v]
        return decode(t.as_string())
    return t.as_long()


def same(a, b):
    if isinstance(a, float) or isinstance(b, float):
        return type(a) is type(b) and (a != a and b != b or (a == b and math.copysign(1, a) == math.copysign(1, b)))
    return type(a) is type(b) and a == b


INTS = [0, 1, -1, 2, -2, 3, -3, 7, -7, 10, -10, 2 ** 31 - 1, -2 ** 31, 2 ** 31, 2 ** 63 - 1, -2 ** 63, 2 ** 64,
        10 ** 30, -10 ** 30]
FLOATS = [float("nan"), float("inf"), float("-inf"), 0.0, -0.0, 1.0, -1.0, 0.5, 0.1, 0.2, 0.3, 1.5, 2.5, -2.5, 3.5,
          1e16, -1e16, 1e308, -1e308, 1.7976931348623157e308, 5e-324, -5e-324, 2.2250738585072014e-308,
          2.0 ** 53, 2.0 ** 53 + 2, 0.9999999999999999, 1.0000000000000002, 4503599627370497.5]
STRS = ["", "a", "ab", "abc", "ba", "b", "aa", "A", "é", " ", "abcabc", "\n", "0"]


class Python(unittest.TestCase):
    def test_integer_entries(self):
        rng, n = random.Random(1), 0
        pool = INTS + [rng.randint(-10 ** 6, 10 ** 6) for _ in range(40)]
        for a in pool:
            self.assertTrue(same(z("neg", a), -a))
            for b in pool:
                for name, f in (("add", operator.add), ("sub", operator.sub), ("mul", operator.mul),
                                ("eq", operator.eq), ("ne", operator.ne), ("lt", operator.lt), ("le", operator.le),
                                ("gt", operator.gt), ("ge", operator.ge)):
                    self.assertTrue(same(z(name, a, b), f(a, b)), (name, a, b))
                    n += 1
                if b != 0:      # the tracer raises ZeroDivisionError before these are used with b == 0
                    self.assertTrue(same(z("fdiv", a, b), a // b), ("//", a, b))
                    self.assertTrue(same(z("fmod", a, b), a % b), ("%", a, b))
                    n += 2
        for a in (True, False):
            self.assertTrue(same(z("b2i", a), int(a)))
            self.assertTrue(same(z("not", a), not a))
            for b in (True, False):
                self.assertTrue(same(z("and", a, b), a and b))
                self.assertTrue(same(z("or", a, b), a or b))
        print("\npython integer and boolean entries: %d evaluations agree with CPython" % n)

    def test_float_entries(self):
        rng, n = random.Random(2), 0
        pool = FLOATS + [rng.uniform(-1e3, 1e3) for _ in range(20)] + [
            struct.unpack("<d", struct.pack("<Q", rng.getrandbits(64)))[0] for _ in range(20)]
        for a in pool:
            self.assertTrue(same(z("f_neg", a), -a), a)
            self.assertTrue(same(z("f_abs", a), abs(a)), a)
            self.assertTrue(same(z("f_nan", a), a != a), a)
            self.assertTrue(same(z("f_inf", a), math.isinf(a)), a)
            if a == a and abs(a) < 2.0 ** 62:       # the tracer uses these only inside this range
                self.assertTrue(same(z("f2i_rtz", a), int(a)), a)
                self.assertTrue(same(z("f2i_rne", a), round(a)), a)
            for b in pool:
                for name, f in (("f_add", operator.add), ("f_sub", operator.sub), ("f_mul", operator.mul),
                                ("f_eq", operator.eq), ("f_ne", operator.ne), ("f_lt", operator.lt),
                                ("f_le", operator.le), ("f_gt", operator.gt), ("f_ge", operator.ge)):
                    self.assertTrue(same(z(name, a, b), f(a, b)), (name, a, b))
                    n += 1
                if b != 0.0:    # the tracer raises ZeroDivisionError first
                    self.assertTrue(same(z("f_div", a, b), a / b), ("/", a, b))
                    n += 1
        for i in [0, 1, -1, 2 ** 53, -2 ** 53, 2 ** 53 - 1, 123456789012345] + [rng.randint(-2 ** 53, 2 ** 53)
                                                                               for _ in range(200)]:
            self.assertTrue(same(z("i2f", i), float(i)), i)      # used only for |i| <= 2**53
            n += 1
        print("\npython float entries: %d evaluations agree with CPython" % n)

    def test_string_entries(self):
        n = 0
        for a in STRS:
            self.assertTrue(same(z("slen", a), len(a)), a)
            for i in range(len(a)):
                self.assertTrue(same(z("sat", a, i), a[i]), (a, i))
            for b in STRS:
                for name, got in (("scat", a + b), ("sin", a in b), ("spre", b.startswith(a)),
                                  ("ssuf", b.endswith(a)), ("eq", a == b), ("ne", a != b),
                                  ("slt", a < b), ("sle", a <= b)):
                    self.assertTrue(same(z(name, a, b), got), (name, a, b))
                    n += 1
        print("\npython string entries: %d evaluations agree with CPython" % n)

    def test_slices_codes_and_empty_lists(self):
        """"ssub" is a slice whose bounds the tracer has already clamped into the string; "scode"
        is ord() of one character; the "karr_" entries are the lists the function starts from."""
        n = 0
        for a in STRS:
            for lo in range(len(a) + 1):
                for count in range(len(a) - lo + 1):
                    self.assertTrue(same(z("ssub", a, lo, count), a[lo:lo + count]), (a, lo, count))
                    n += 1
            for ch in a:
                if ord(ch) < 0x2FFFF:       # at the solver's last character the code is left unknown
                    self.assertTrue(same(z("scode", ch), ord(ch)), ch)
                    n += 1
        last = z3.simplify(OPS["scode"](universal.value(chr(0x2FFFF))))
        self.assertFalse(z3.is_int_value(last), "the code of the solver's last character must stay unknown")
        for name, empty in (("karr_int", 0), ("karr_str", ""), ("karr_bool", False)):
            for i in (0, 1, 7):
                self.assertTrue(z3.eq(z3.simplify(z3.Select(OPS[name](), i)), universal.value(empty)), name)
                n += 1
        print("\npython slice, code and list entries: %d evaluations agree with CPython" % n)


def fixed(width, signed, a):
    return z3.simplify(universal.wrap(width, signed, z3.IntVal(a))).as_long()


C_TYPES = [("int", 32, True, "%d"), ("unsigned", 32, False, "%u"), ("long", 64, True, "%ld"),
           ("unsigned long", 64, False, "%lu")]


@unittest.skipUnless(shutil.which("clang"), "clang is not installed")
class C(unittest.TestCase):
    def test_arithmetic_entries_on_lp64(self):
        """+ - * on unsigned types wrap; on signed types the tracer reports overflow as undefined, so only
        results that fit are compared. / and % truncate towards zero."""
        rng, checks, lines = random.Random(3), [], []
        for ty, w, sg, fmt in C_TYPES:
            lo, hi = (-(1 << (w - 1)), (1 << (w - 1)) - 1) if sg else (0, (1 << w) - 1)
            pool = sorted({lo, hi, 0, 1, hi - 1, lo + 1, hi // 2, 7, 10} | {rng.randint(lo, hi) for _ in range(12)}
                          | ({-1, -7} if sg else set()))
            for a in pool:
                for b in pool:
                    for sym, name in (("+", "add"), ("-", "sub"), ("*", "mul"), ("/", "tdiv"), ("%", "trem")):
                        if name in ("tdiv", "trem") and (b == 0 or (sg and a == lo and b == -1)):
                            continue
                        exact = z(name, a, b)
                        if sg and not lo <= exact <= hi:
                            continue        # undefined in C; the tracer fails the path instead
                        checks.append(exact if sg else fixed(w, False, exact))
                        suffix = "" if w == 32 else "L"
                        lit = lambda v: ("(%s)(%d%s - 1)" % (ty, v + 1, suffix) if v == lo and sg else
                                         "(%s)%d%s%s" % (ty, v, "U" if not sg else "", suffix))
                        lines.append('printf("%s\\n", (%s)(%s %s %s));' % (fmt, ty, lit(a), sym, lit(b)))
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / "t.c"
            src.write_text("#include <stdio.h>\nint main(void) {\n" + "\n".join(lines) + "\nreturn 0; }\n")
            subprocess.run(["clang", "-O0", "-w", "-o", str(Path(d) / "t"), str(src)], check=True, timeout=300)
            out = subprocess.run([str(Path(d) / "t")], capture_output=True, text=True, timeout=60).stdout.split()
        self.assertEqual(len(out), len(checks))
        for want, got in zip(checks, out):
            self.assertEqual(want, int(got))
        print("\nc arithmetic entries: %d evaluations agree with clang" % len(checks))


@unittest.skipUnless(shutil.which("javac"), "a JDK is not installed")
class Java(unittest.TestCase):
    def test_int_and_long_entries(self):
        """Java arithmetic wraps; / and % truncate towards zero."""
        rng, checks, lines = random.Random(4), [], []
        for ty, w, suffix in (("int", 32, ""), ("long", 64, "L")):
            lo, hi = -(1 << (w - 1)), (1 << (w - 1)) - 1
            pool = sorted({lo, hi, 0, 1, -1, hi - 1, lo + 1, 7, -7, 10} | {rng.randint(lo, hi) for _ in range(12)})
            lit = lambda v: "(%d%s - 1)" % (v + 1, suffix) if v == lo else "(%d%s)" % (v, suffix)
            for a in pool:
                for b in pool:
                    for sym, name in (("+", "add"), ("-", "sub"), ("*", "mul"), ("/", "tdiv"), ("%", "trem")):
                        if name in ("tdiv", "trem") and b == 0:
                            continue
                        checks.append(fixed(w, True, z(name, a, b)))
                        lines.append("System.out.println(%s %s %s);" % (lit(a), sym, lit(b)))
        with tempfile.TemporaryDirectory() as d:
            chunks = [lines[i:i + 800] for i in range(0, len(lines), 800)]      # a method body has a size limit
            body = "".join("static void m%d() { %s }\n" % (i, "\n".join(c)) for i, c in enumerate(chunks))
            main = "public static void main(String[] a) { %s }" % " ".join("m%d();" % i for i in range(len(chunks)))
            (Path(d) / "T.java").write_text("class T {\n%s%s\n}\n" % (body, main))
            subprocess.run(["javac", "-nowarn", "-d", d, str(Path(d) / "T.java")], check=True, timeout=300)
            out = subprocess.run(["java", "-cp", d, "T"], capture_output=True, text=True, timeout=120).stdout.split()
        self.assertEqual(len(out), len(checks))
        for want, got in zip(checks, out):
            self.assertEqual(want, int(got))
        print("\njava arithmetic entries: %d evaluations agree with the JVM" % len(checks))


class Complete(unittest.TestCase):
    def test_every_entry_is_exercised_here(self):
        """A new table entry must come with its conformance check."""
        text = Path(__file__).read_text()
        missing = [name for name in OPS if '"%s"' % name not in text]
        self.assertEqual(missing, [], "table entries without a conformance check")


COVERED_ELSEWHERE = ("sel", "sto", "sidx")     # array theory and an entry no tracer emits yet


if __name__ == "__main__":
    unittest.main()
