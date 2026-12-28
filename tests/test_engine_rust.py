"""Differential test of the Rust lowering against rustc.

Random integer functions are lowered and run in the reference interpreter,
then compiled by rustc with overflow checks and run on the same inputs. A
disagreement on value or on panicking is a translation defect. Evidence for
the lowering, not a proof of it.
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

TYPES = [("i32", 32, True), ("i64", 64, True), ("u32", 32, False), ("u8", 8, False), ("i8", 8, True), ("u64", 64, False)]


def gen(rng, depth, ty):
    if depth == 0 or rng.random() < 0.2:
        if rng.random() < 0.7:
            return rng.choice("abc")
        return "%d%s" % (rng.choice([0, 1, 2, 3, 5, 7, 31, 32, 100]), ty)
    k = rng.random()
    a, b = gen(rng, depth - 1, ty), gen(rng, depth - 1, ty)
    if k < 0.5:
        return "(%s %s %s)" % (a, rng.choice(["+", "-", "*", "/", "%", "&", "|", "^"]), b)
    if k < 0.58:
        return "(%s %s %s)" % (a, rng.choice(["<<", ">>"]), b)
    if k < 0.78:
        return "(if %s %s %s { %s } else { %s })" % (a, rng.choice(["<", "<=", ">", ">=", "==", "!="]), b,
                                                     gen(rng, depth - 1, ty), gen(rng, depth - 1, ty))
    if k < 0.86:
        return "%s.wrapping_%s(%s)" % (a if a[0] in "abc(" else "(" + a + ")", rng.choice(["add", "sub", "mul"]), b)
    other = rng.choice([t for t in TYPES if t[0] != ty])[0]
    return "((%s as %s) as %s)" % (a, other, ty)


def samples(rng, w, signed):
    lo, hi = (-(1 << (w - 1)), (1 << (w - 1)) - 1) if signed else (0, (1 << w) - 1)
    pool = [lo, hi, 0, 1, 2, 3, 7, 31, 32, 33, 63, 64, 100, hi - 1, lo + 1] + ([-1, -2, -7] if signed else [])
    return [v for v in pool if lo <= v <= hi] + [rng.randint(lo, hi) for _ in range(4)]


@unittest.skipUnless(shutil.which("rustc"), "rustc is not installed")
class RustDifferential(unittest.TestCase):
    def test_expressions_match_rustc(self):
        rng = random.Random(77)
        funcs, sigs = [], []
        for k in range(220):
            ty, w, signed = rng.choice(TYPES)
            funcs.append("fn f%d(a: %s, b: %s, c: %s) -> %s { %s }" % (k, ty, ty, ty, ty, gen(rng, 3, ty)))
            sigs.append((ty, w, signed))
        text = "\n".join(funcs) + "\n"
        module, unsupported, _ = lower_module(text, "rust")
        usable = [k for k in range(220) if "f%d" % k in module]
        self.assertGreaterEqual(len(usable), 120, sorted(set(v[0] for v in unsupported.values()))[:8])
        calls, lines = [], []
        for k in usable:
            ty, w, signed = sigs[k]
            vals = samples(rng, w, signed)
            for _ in range(6):
                args = [rng.choice(vals) for _ in range(3)]
                calls.append((k, args))
                lines.append('    show(std::panic::catch_unwind(|| f%d(%s) as i128));' % (
                    k, ", ".join("%d%s" % (v, ty) if v >= 0 else "(%d%s)" % (v, ty) for v in args)))
        main = ("fn show(r: std::thread::Result<i128>) { match r { Ok(v) => println!(\"{}\", v), "
                "Err(_) => println!(\"panic\") } }\n"
                "fn main() {\n    std::panic::set_hook(Box::new(|_| {}));\n" + "\n".join(lines) + "\n}\n")
        with tempfile.TemporaryDirectory() as d:
            src = Path(d, "t.rs")
            src.write_text("#![allow(warnings, arithmetic_overflow, unconditional_panic)]\n" + "\n".join(funcs[k] for k in usable) + "\n" + main)
            build = subprocess.run(["rustc", "-C", "overflow-checks=on", "-C", "debug-assertions=on", "-A", "warnings",
                                    "-o", str(Path(d, "t")), str(src)], capture_output=True, text=True, timeout=600)
            if build.returncode != 0:
                # rustc rejects some programs outright (for example a constant overflow it can see).
                bad = {int(x) for x in __import__("re").findall(r"fn f(\d+)\(", build.stderr)}
                self.assertTrue(bad, build.stderr[:2000])
                usable2 = [k for k in usable if k not in bad]
                keep = [(i, c) for i, c in enumerate(calls) if c[0] in usable2]
                src.write_text("#![allow(warnings)]\n" + "\n".join(funcs[k] for k in usable2) + "\n" +
                               main.replace("\n".join(lines), "\n".join(lines[i] for i, _ in keep)))
                calls = [c for _, c in keep]
                build = subprocess.run(["rustc", "-C", "overflow-checks=on", "-C", "debug-assertions=on",
                                        "-A", "warnings", "-o", str(Path(d, "t")), str(src)],
                                       capture_output=True, text=True, timeout=600)
                self.assertEqual(build.returncode, 0, build.stderr[:3000])
            out = subprocess.run([str(Path(d, "t"))], capture_output=True, text=True, timeout=120).stdout.split()
        self.assertEqual(len(out), len(calls))
        agree = panics = 0
        for (k, args), real in zip(calls, out):
            try:
                got = str(ir.run(module, "f%d" % k, list(args), ir.new_heap()))
            except ir.Trap as t:
                self.assertTrue(t.kind.startswith("panic:"), t.kind)
                got = "panic"
            self.assertEqual(got, real, "%s\nargs=%s" % (funcs[k], args))
            agree += 1
            panics += real == "panic"
        print("\nrust differential: %d calls over %d functions agree with rustc (%d panics)"
              % (agree, len({k for k, _ in calls}), panics))
        self.assertGreater(panics, 50)


if __name__ == "__main__":
    unittest.main()
