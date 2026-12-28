"""A translated clause must mean what the clause means.

Random clauses over fixed-width parameters are evaluated three ways: by the
engine's own clause semantics, by the Rust translation compiled with rustc
(overflow checks on, so an i128 overflow would abort), and for ACSL by asking
Frama-C/WP to prove ground instances. Evidence, not a proof.
"""
import os
import random
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import backends, ir, spec, translate

TYPES = [("i8", ir.bv(8, True), "signed char"), ("u8", ir.bv(8, False), "unsigned char"),
         ("i32", ir.bv(32, True), "int"), ("u32", ir.bv(32, False), "unsigned int"),
         ("i64", ir.bv(64, True), "long long"), ("u64", ir.bv(64, False), "unsigned long long")]
NAMES = ["a", "b", "c", "result"]


def term(rng, d):
    if d == 0 or rng.random() < 0.25:
        return rng.choice(NAMES) if rng.random() < 0.7 else str(rng.choice([0, 1, 2, 3, 7, 10, 255, 1 << 31, 1 << 62]))
    k = rng.random()
    a, b = term(rng, d - 1), term(rng, d - 1)
    if k < 0.45:
        return "(%s %s %s)" % (a, rng.choice("+-*"), b)
    if k < 0.65:
        return "(%s %s %s)" % (a, rng.choice(["//", "%"]), rng.choice(["2", "3", "7", "-3", "-1", "10", "256"]))
    if k < 0.75:
        return "-%s" % a
    if k < 0.9:
        return "%s(%s, %s)" % (rng.choice(["min", "max"]), a, b)
    if k < 0.95:
        return "abs(%s)" % a
    return "(%s if %s else %s)" % (a, cond(rng, d - 1), b)


def cond(rng, d):
    if d == 0 or rng.random() < 0.5:
        a, b = term(rng, max(d - 1, 0)), term(rng, max(d - 1, 0))
        if rng.random() < 0.15:
            return "%s <= %s < %s" % (a, b, term(rng, 0))
        return "%s %s %s" % (a, rng.choice(["==", "!=", "<", "<=", ">", ">="]), b)
    k = rng.random()
    if k < 0.3:
        return "(%s and %s)" % (cond(rng, d - 1), cond(rng, d - 1))
    if k < 0.6:
        return "(%s or %s)" % (cond(rng, d - 1), cond(rng, d - 1))
    if k < 0.75:
        return "not (%s)" % cond(rng, d - 1)
    if k < 0.9:
        return "implies(%s, %s)" % (cond(rng, d - 1), cond(rng, d - 1))
    return "(%s) ==> (%s)" % (cond(rng, d - 1), cond(rng, d - 1))


def cases(n, seed):
    rng = random.Random(seed)
    out = []
    while len(out) < n:
        rust, ty, cty = rng.choice(TYPES)
        text = cond(rng, 3)
        fn = ir.Function("f", "rust", [(x, ty) for x in "abc"], ty, {}, {}, "b0")
        try:
            e = spec.parse(text, fn)
        except spec.SpecError:
            continue
        pool = [ty.lo, ty.hi, 0, 1, 2, 3, 7, ty.hi - 1, ty.lo + 1] + ([-1, -3] if ty.signed else [])
        inputs = [[rng.choice(pool + [rng.randint(ty.lo, ty.hi)]) for _ in range(4)] for _ in range(4)]
        out.append((text, e, rust, ty, cty, inputs))
    return out


def truth(e, vals):
    env = dict(zip(["a", "b", "c", "$result"], vals))
    return bool(ir.ev(e, env, ir.new_heap(), (dict(env), ir.new_heap())))


class Meaning(unittest.TestCase):
    @unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
    def test_rust_translation_agrees_with_the_clause_semantics(self):
        body, expected, refused = [translate.Rust.HELPERS], [], 0
        for k, (text, e, rust, ty, cty, inputs) in enumerate(cases(400, 5)):
            for cls, tag in ((translate.Rust, "w"), (translate.Rust64, "n")):
                try:
                    t = cls(dict((x, ty) for x in "abc"), ty).clause(text)
                except translate.Untranslatable:
                    refused += tag == "w"
                    continue
                body.append("fn c%s%d(a: %s, b: %s, c: %s, result: %s) -> bool { %s }"
                            % (tag, k, rust, rust, rust, rust, t))
                for vals in inputs:
                    expected.append((tag + str(k), text, vals, truth(e, vals)))
        lines = []
        table = {k: rust for k, (_, _, rust, _, _, _) in enumerate(cases(400, 5))}
        for k, text, vals, _ in expected:
            lines.append('    println!("{}", c%s(%s));' % (k, ", ".join("(%d%s)" % (v, table[int(k[1:])]) for v in vals)))
        with tempfile.TemporaryDirectory() as d:
            src = Path(d, "t.rs")
            src.write_text("#![allow(warnings, arithmetic_overflow, unconditional_panic)]\n" + "\n".join(body) +
                           "\nfn main() {\n" + "\n".join(lines) + "\n}\n")
            b = subprocess.run(["rustc", "-C", "overflow-checks=on", "-A", "warnings", "-o", str(Path(d, "t")),
                                str(src)], capture_output=True, text=True, timeout=600)
            self.assertEqual(b.returncode, 0, b.stderr[:3000])
            r = subprocess.run([str(Path(d, "t"))], capture_output=True, text=True, timeout=120)
        self.assertEqual(r.returncode, 0, r.stderr[:800])          # an overflow in i128 would abort here
        got = r.stdout.split()
        self.assertEqual(len(got), len(expected))
        for (k, text, vals, want), have in zip(expected, got):
            self.assertEqual(have, "true" if want else "false", "%s with %s" % (text, vals))
        print("\nrust clause translation: %d evaluations agree, %d clauses refused" % (len(expected), refused))
        self.assertGreater(len(expected), 900)

    @unittest.skipUnless(shutil.which("clang"), "clang is not installed")
    def test_c_translation_agrees_with_the_clause_semantics(self):
        body, lines, expected, refused = [translate.C.HELPERS], [], [], 0
        for k, (text, e, rust, ty, cty, inputs) in enumerate(cases(400, 11)):
            try:
                t = translate.C(dict((x, ty) for x in "abc"), ty).clause(text)
            except translate.Untranslatable:
                refused += 1
                continue
            ct = translate.C.ctype(ty)
            body.append("static int c%d(%s a, %s b, %s c, %s result) { return %s; }" % (k, ct, ct, ct, ct, t))
            for vals in inputs:
                lit = ", ".join("(%s)(%d%s)" % (ct, v, "ULL" if v > 0 else "LL") if v != ty.lo or not ty.signed
                                else "(%s)(%dLL - 1)" % (ct, v + 1) for v in vals)
                lines.append('    printf("%%d\\n", c%d(%s));' % (k, lit))
                expected.append((text, vals, truth(e, vals)))
        with tempfile.TemporaryDirectory() as d:
            src = Path(d, "t.c")
            src.write_text("#include <stdio.h>\n" + "\n".join(body) + "\nint main(void) {\n" + "\n".join(lines) +
                           "\n    return 0;\n}\n")
            b = subprocess.run(["clang", "-w", "-O0", "-fsanitize=signed-integer-overflow,integer-divide-by-zero",
                                "-fno-sanitize-recover=all", "-o", str(Path(d, "t")), str(src)],
                               capture_output=True, text=True, timeout=600)
            self.assertEqual(b.returncode, 0, b.stderr[:3000])
            r = subprocess.run([str(Path(d, "t"))], capture_output=True, text=True, timeout=120)
        self.assertEqual(r.returncode, 0, r.stderr[:800])          # an overflow in __int128 would abort here
        got = r.stdout.split()
        self.assertEqual(len(got), len(expected))
        for (text, vals, want), have in zip(expected, got):
            self.assertEqual(have, "1" if want else "0", "%s with %s" % (text, vals))
        print("\nc clause translation: %d evaluations agree, %d clauses refused" % (len(expected), refused))
        self.assertGreater(len(expected), 500)

    @unittest.skipUnless(shutil.which("javac") and shutil.which("java"), "a JDK is not installed")
    def test_java_translation_agrees_with_the_clause_semantics(self):
        body, calls, expected, refused = [translate.Java.HELPERS], [], [], 0
        for k, (text, e, rust, ty, cty, inputs) in enumerate(cases(900, 12)):
            try:
                t = translate.Java(dict((x, ty) for x in "abc"), ty).clause(text)
            except translate.Untranslatable:
                refused += 1
                continue
            jt = translate.Java.jtype(ty)
            body.append("    static boolean c%d(%s a, %s b, %s c, %s result) { return %s; }" % (k, jt, jt, jt, jt, t))
            rows = []
            for vals in inputs:
                rows.append("        System.out.println(c%d(%s));" % (k, ", ".join(
                    "(%s)(%dL)" % (jt, v) if v != -2 ** 63 else "Long.MIN_VALUE" for v in vals)))
                expected.append((text, vals, truth(e, vals)))
            body.append("    static void r%d() {\n%s\n    }" % (k, "\n".join(rows)))
            calls.append("        r%d();" % k)
        with tempfile.TemporaryDirectory() as d:
            Path(d, "T.java").write_text("class T {\n" + "\n".join(body) + "\n    public static void main(String[] x) {\n"
                                         + "\n".join(calls) + "\n    }\n}\n")
            b = subprocess.run(["javac", "-nowarn", "-d", d, str(Path(d, "T.java"))], capture_output=True, text=True,
                               timeout=600)
            self.assertEqual(b.returncode, 0, b.stderr[:3000])
            r = subprocess.run(["java", "-cp", d, "T"], capture_output=True, text=True, timeout=120)
        self.assertEqual(r.returncode, 0, r.stderr[:800])
        got = r.stdout.split()
        self.assertEqual(len(got), len(expected))
        for (text, vals, want), have in zip(expected, got):
            self.assertEqual(have, "true" if want else "false", "%s with %s" % (text, vals))
        print("\njava clause translation: %d evaluations agree, %d clauses refused" % (len(expected), refused))
        self.assertGreater(len(expected), 300)

    @unittest.skipUnless(backends.find_tool("frama-c"), "frama-c is not installed")
    def test_acsl_translation_agrees_on_ground_instances(self):
        lemmas, count = [], 0
        for k, (text, e, rust, ty, cty, inputs) in enumerate(cases(120, 9)):
            try:
                t = translate.Acsl(dict((x, ty) for x in "abc"), ty).clause(text)
            except translate.Untranslatable:
                continue
            for j, vals in enumerate(inputs[:2]):
                inst = t.replace(r"\result", "(%d)" % vals[3])
                for name, v in zip("abc", vals):
                    inst = __import__("re").sub(r"\b%s\b" % name, "(%d)" % v, inst)
                lemmas.append("/*@ lemma g%d_%d: %s(%s); */" % (k, j, "" if truth(e, vals) else "!", inst))
                count += 1
        exe = backends.find_tool("frama-c")
        with tempfile.TemporaryDirectory() as d:
            Path(d, "l.c").write_text("\n".join(lemmas) + "\nint main(void) { return 0; }\n")
            env = dict(os.environ, PATH=os.path.dirname(exe) + os.pathsep + os.environ.get("PATH", ""))
            r = subprocess.run([exe, "-wp", "-wp-prover", "alt-ergo", "-wp-timeout", "5", "-wp-cache", "none",
                                str(Path(d, "l.c"))], capture_output=True, text=True, timeout=900, env=env, cwd=d)
        m = __import__("re").search(r"Proved goals:\s+(\d+)\s*/\s*(\d+)", r.stdout)
        self.assertTrue(m, r.stdout[-1500:])
        self.assertEqual(m.group(1), m.group(2), r.stdout[-2500:])
        self.assertGreaterEqual(int(m.group(2)), count)
        print("\nacsl clause translation: %d ground instances proved" % count)
        self.assertGreater(count, 150)

    def test_refusals(self):
        i32, i64 = ir.bv(32, True), ir.bv(64, True)
        for target in (translate.Rust, translate.Acsl):
            t = target({"a": i64, "b": i64}, i64)
            for bad in ["a // b == 1", "a % 0 == 0", "len(a) > 0", "forall(i, 0, a, i >= 0)", "a * a * a > 0",
                        "old(result) == a", "x > 0"]:
                with self.assertRaises(translate.Untranslatable, msg=bad):
                    t.clause(bad)
            with self.assertRaises(translate.Untranslatable):
                target({"xs": ir.ref(i32)}, i32)
            with self.assertRaises(translate.Untranslatable):
                translate.contract({"requires": ["a > 0"], "raises": {"x": "a < 0"}}, {"a": i32}, i32, target)
            self.assertTrue(target({"a": i32}, i32).clause("a * a >= 0 and result == a // 2"))


KANI = """// requires: a < 100
// ensures: result == a * a
fn square(a: u16) -> u16 { a.pow(2) }

// ensures: result == a * a
fn square_bad(a: u16) -> u16 { a.wrapping_pow(2) }

// requires: a > 5 and a < 3
// ensures: result == 0
fn never(a: u8) -> u8 { a.count_ones() as u8 }

// ensures: forall(i, 0, a, i >= 0)
fn untranslatable(a: u8) -> u8 { a.count_ones() as u8 }
"""

WP = """struct pair { int lo; int hi; };

// requires: 0 <= x <= 1000
// ensures: result == 3 * x + 1
int affine(int x) { struct pair p = { x, 2 * x }; return p.lo + p.hi + 1; }

// requires: 0 <= x <= 1000
// ensures: result == 3 * x
int affine_wrong(int x) { struct pair p = { x, 2 * x }; return p.lo + p.hi + 1; }
"""


class Routed(unittest.TestCase):
    """Contract-bearing functions the engine cannot analyse, decided by a tool."""

    def check(self, name, text):
        from ap.engine import project
        with tempfile.TemporaryDirectory() as d:
            Path(d, name).write_text(text)
            return {f["name"]: f for f in project.check_file(d, name, backend="cross")["functions"]}

    @unittest.skipUnless(backends.find_tool("kani"), "kani is not installed")
    def test_kani_checks_the_written_contract(self):
        got = self.check("k.rs", KANI)
        self.assertEqual(got["square"]["status"], "tool_proved")
        self.assertIn("contract", got["square"]["backend"]["claim"])
        self.assertEqual(got["square_bad"]["status"], "potential_counterexample")
        self.assertIn("result == a * a", str(got["square_bad"]["backend"]["failures"]))
        self.assertEqual(got["never"]["status"], "vacuous")
        self.assertEqual(got["untranslatable"]["status"], "unsupported")
        self.assertNotIn("backend", got["untranslatable"])

    @unittest.skipUnless(backends.find_tool("frama-c"), "frama-c is not installed")
    def test_frama_c_checks_the_written_contract(self):
        got = self.check("w.c", WP)
        self.assertEqual(got["affine"]["status"], "tool_proved")
        self.assertIn("requires", got["affine"]["backend"]["translated_contract"])
        if shutil.which("cbmc"):
            # WP leaves the false clause open; CBMC then finds an input that breaks it, and traced
            # execution, where a compiler is present, runs the real function on such an input.
            self.assertIn(got["affine_wrong"]["status"], ("potential_counterexample", "counterexample_confirmed"))
            self.assertIn("result == 3 * x", str(got["affine_wrong"]["backend"]["failures"]))
        else:
            self.assertEqual(got["affine_wrong"]["status"], "unsupported")
            self.assertIn("typed_affine_wrong_ensures", got["affine_wrong"]["backend"]["open_goals"])


if __name__ == "__main__":
    unittest.main()
