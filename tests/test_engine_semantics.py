"""Differential tests of the AIR lowering against the real languages.

Random expression functions are lowered and run in the reference interpreter,
then compiled and run with CPython, clang and javac. Any disagreement on an
input where the model predicts a normal result is a translation defect. This
is evidence for the lowering, not a proof of it. Rust has no local compiler
here, so its lowering is not covered by this file.
"""
import random
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import ir
from ap.engine.api import lower_module

C_TYPES = [("int", 32, True), ("unsigned", 32, False), ("long", 64, True), ("unsigned long", 64, False),
           ("short", 16, True), ("unsigned char", 8, False), ("signed char", 8, True), ("unsigned short", 16, False)]
J_TYPES = [("int", 32, True), ("long", 64, True), ("short", 16, True), ("byte", 8, True), ("char", 16, False)]


def bounds(w, signed):
    return (-(1 << (w - 1)), (1 << (w - 1)) - 1) if signed else (0, (1 << w) - 1)


def samples(rng, w, signed):
    lo, hi = bounds(w, signed)
    pool = [lo, hi, 0, 1, hi - 1, lo + 1, 2, 3, 7, 31, 32, 33, 63, 64, 100] + ([-1, -2, -7] if signed else [])
    return [v for v in pool if lo <= v <= hi] + [rng.randint(lo, hi) for _ in range(4)]


def gen(rng, names, depth, java):
    """A random C-family integer expression over ``names``."""
    if depth == 0 or rng.random() < 0.2:
        if rng.random() < 0.7:
            return rng.choice(names)
        return str(rng.choice([0, 1, 2, 3, 5, 7, 8, 31, 32, 100, 255, 65535]))
    k = rng.random()
    a, b = gen(rng, names, depth - 1, java), gen(rng, names, depth - 1, java)
    if k < 0.45:
        return "(%s %s %s)" % (a, rng.choice(["+", "-", "*", "/", "%", "&", "|", "^"]), b)
    if k < 0.55:
        return "(%s %s %s)" % (a, rng.choice(["<<", ">>"] + ([">>>"] if java else [])), b)
    if k < 0.72:
        c = "(%s %s %s)" % (a, rng.choice(["<", "<=", ">", ">=", "==", "!="]), b)
        if rng.random() < 0.4:
            c = "(%s %s (%s %s %s))" % (c, rng.choice(["&&", "||"]), gen(rng, names, depth - 1, java),
                                        rng.choice(["<", "!=", ">="]), gen(rng, names, depth - 1, java))
        return "(%s ? %s : %s)" % (c, gen(rng, names, depth - 1, java), gen(rng, names, depth - 1, java))
    if k < 0.82:
        return "(%s%s)" % (rng.choice(["-", "~"]), a)
    types = J_TYPES if java else C_TYPES
    return "((%s)%s)" % (rng.choice(types)[0], a)


def model_run(module, name, args):
    try:
        return ("ok", ir.run(module, name, list(args), ir.new_heap()))
    except ir.Trap as t:
        return ("trap", t.kind)


class CDifferential(unittest.TestCase):
    @unittest.skipUnless(shutil.which("clang"), "clang is required")
    def test_expressions_match_clang(self):
        rng = random.Random(20261226)
        funcs, calls = [], []
        for k in range(220):
            ptys = [rng.choice(C_TYPES) for _ in range(3)]
            rty = rng.choice(C_TYPES[:4])
            body = gen(rng, ["a", "b", "c"], 3, False)
            funcs.append("%s f%d(%s a, %s b, %s c) { return %s; }" % (rty[0], k, ptys[0][0], ptys[1][0], ptys[2][0], body))
            calls.append((k, ptys, rty))
        text = "\n".join(funcs)
        module, unsupported, _ = lower_module(text, "c")
        self.assertEqual(unsupported, {})
        main, expect, traps = [], [], 0
        for k, ptys, rty in calls:
            for _ in range(14):
                args = [rng.choice(samples(rng, w, s)) for _, w, s in ptys]
                kind, val = model_run(module, "f%d" % k, args)
                if kind == "trap":
                    self.assertTrue(val.startswith("ub:"), val)
                    traps += 1
                    continue
                lit = ", ".join("(%s)%d%s" % (t, v, "ULL" if v > 2 ** 63 - 1 else "LL") if v != -2 ** 63
                                else "(%s)(-9223372036854775807LL - 1)" % t for (t, _, _), v in zip(ptys, args))
                fmt = "%lld" if rty[2] else "%llu"
                cast = "long long" if rty[2] else "unsigned long long"
                main.append('printf("%s\\n", (%s)f%d(%s));' % (fmt, cast, k, lit))
                expect.append(val)
        self.assertGreater(len(expect), 800)
        self.assertGreater(traps, 50)
        with tempfile.TemporaryDirectory() as d:
            src = Path(d, "t.c")
            src.write_text("#include <stdio.h>\n" + text + "\nint main(void) {\n" + "\n".join(main) + "\nreturn 0; }\n")
            subprocess.run(["clang", "-O0", "-w", "-fsanitize=undefined", "-fno-sanitize-recover=undefined",
                            "-o", str(Path(d, "t")), str(src)], check=True)
            out = subprocess.run([str(Path(d, "t"))], capture_output=True, text=True)
            self.assertEqual(out.returncode, 0, out.stderr[:800])
        got = [int(x) for x in out.stdout.split()]
        bad = [(m, e, g) for m, e, g in zip(main, expect, got) if e != g]
        self.assertEqual(bad[:5], [])
        self.assertEqual(len(got), len(expect))


class JavaDifferential(unittest.TestCase):
    @unittest.skipUnless(shutil.which("javac") and shutil.which("java"), "a JDK is required")
    def test_expressions_match_jvm(self):
        rng = random.Random(77)
        funcs, calls = [], []
        for k in range(200):
            ptys = [rng.choice(J_TYPES) for _ in range(3)]
            rty = rng.choice(J_TYPES[:2])
            body = gen(rng, ["a", "b", "c"], 3, True)
            funcs.append("static %s f%d(%s a, %s b, %s c) { return (%s)(%s); }" % (rty[0], k, ptys[0][0], ptys[1][0], ptys[2][0], rty[0], body))
            calls.append((k, ptys))
        text = "class T {\n" + "\n".join(funcs) + "\n}\n"
        module, unsupported, _ = lower_module(text, "java")
        self.assertEqual(unsupported, {})
        main, expect = [], []
        for k, ptys in calls:
            for _ in range(12):
                args = [rng.choice(samples(rng, w, s)) for _, w, s in ptys]
                kind, val = model_run(module, "f%d" % k, args)
                lit = ", ".join("(%s)%dL" % (t, v) if v != -2 ** 63 else "Long.MIN_VALUE" for (t, _, _), v in zip(ptys, args))
                main.append("try { System.out.println((long)f%d(%s)); } catch (ArithmeticException e) { System.out.println(\"AE\"); }" % (k, lit))
                expect.append(str(val) if kind == "ok" else "AE")
                if kind == "trap":
                    self.assertEqual(val, "throw:ArithmeticException")
        with tempfile.TemporaryDirectory() as d:
            chunks = [main[i:i + 150] for i in range(0, len(main), 150)]
            parts = "\n".join("static void m%d() {\n%s\n}" % (i, "\n".join(c)) for i, c in enumerate(chunks))
            run = "\n".join("m%d();" % i for i in range(len(chunks)))
            Path(d, "T.java").write_text("class T {\n" + "\n".join(funcs) + "\n" + parts +
                                         "\npublic static void main(String[] x) {\n" + run + "\n}\n}\n")
            subprocess.run(["javac", "-nowarn", "T.java"], cwd=d, check=True, capture_output=True)
            out = subprocess.run(["java", "-cp", d, "T"], capture_output=True, text=True)
            self.assertEqual(out.returncode, 0, out.stderr[:800])
        got = out.stdout.split()
        bad = [(m, e, g) for m, e, g in zip(main, expect, got) if e != g]
        self.assertEqual(bad[:5], [])
        self.assertEqual(len(got), len(expect))
        self.assertIn("AE", expect)


class PythonDifferential(unittest.TestCase):
    def test_expressions_match_cpython(self):
        rng = random.Random(5)

        def g(depth):
            if depth == 0 or rng.random() < 0.2:
                return rng.choice(["a", "b", "c", "0", "1", "2", "7", "-3"])
            k = rng.random()
            if k < 0.6:
                return "(%s %s %s)" % (g(depth - 1), rng.choice(["+", "-", "*", "//", "%"]), g(depth - 1))
            if k < 0.85:
                return "(%s if %s %s %s else %s)" % (g(depth - 1), g(depth - 1), rng.choice(["<", "<=", "==", "!=", ">"]),
                                                     g(depth - 1), g(depth - 1))
            if k < 0.93:
                return "(-%s)" % g(depth - 1)
            return "(%s %s %d)" % (g(depth - 1), rng.choice(["<<", ">>"]), rng.randint(0, 5))
        text = "\n".join("def f%d(a: int, b: int, c: int) -> int:\n    return %s\n" % (k, g(3)) for k in range(200))
        module, unsupported, _ = lower_module(text, "python")
        self.assertEqual(unsupported, {})
        ns = {}
        exec(text, ns)
        checked = 0
        for k in range(200):
            for _ in range(15):
                args = [rng.choice([0, 1, -1, 2, -2, 3, 5, -7, 10 ** 20, -10 ** 20, rng.randint(-50, 50)]) for _ in range(3)]
                kind, val = model_run(module, "f%d" % k, args)
                try:
                    real = ("ok", ns["f%d" % k](*args))
                except ZeroDivisionError:
                    real = ("trap", "raise:ZeroDivisionError")
                self.assertEqual((kind, val), real, (k, args))
                checked += 1
        self.assertEqual(checked, 3000)

    def test_statements_match_cpython(self):
        text = '''
def walk(a: list[int], n: int) -> int:
    s = 0
    for i in range(n, -len(a) - 1, -1):
        if a[i] < 0:
            continue
        s += a[i] // (i if i != 0 else 1)
        if s > 1000:
            break
    j = 0
    while j < len(a):
        a[j], a[-1 - j] = a[-1 - j], a[j]
        j += 2
    for x in a:
        s = s * 3 + x
    return s

def late(n: int) -> int:
    if n > 0:
        y = n
    return y
'''
        module, unsupported, _ = lower_module(text, "python")
        self.assertEqual(unsupported, {})
        ns = {}
        exec(text, ns)
        rng = random.Random(9)
        for _ in range(600):
            a = [rng.randint(-20, 400) for _ in range(rng.randint(0, 6))]
            n = rng.randint(-8, 8)
            heap = ir.new_heap()
            heap["len"][1], heap["el"][1], heap["next"] = len(a), list(a), 2
            real_a = list(a)
            try:
                real = ("ok", ns["walk"](real_a, n))
            except (IndexError, ZeroDivisionError) as e:
                real = ("trap", "raise:" + type(e).__name__)
            try:
                got = ("ok", ir.run(module, "walk", [1, n], heap))
            except ir.Trap as t:
                got = ("trap", t.kind)
            self.assertEqual(got, real, (a, n))
            self.assertEqual(heap["el"][1], real_a)
        self.assertEqual(model_run(module, "late", [3]), ("ok", 3))
        self.assertEqual(model_run(module, "late", [0]), ("trap", "raise:UnboundLocalError"))


if __name__ == "__main__":
    unittest.main()
