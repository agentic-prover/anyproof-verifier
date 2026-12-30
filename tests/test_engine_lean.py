"""The Lean chain: the Lean definition of AIR must agree with the reference
interpreter, and a theorem is accepted only for a contract that holds.

Evidence for the export and the Lean semantics, not a proof of either.
"""
import random
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import api, ir, lean, project

LEAN = lean.find_lean()
OPS = ["+", "-", "*", "/", "%"]


def term(rng, d, names):
    if d == 0 or rng.random() < 0.3:
        return rng.choice(names) if rng.random() < 0.7 else str(rng.choice([0, 1, 2, 3, 7, -1, 100, 2147483647]))
    return "(%s %s %s)" % (term(rng, d - 1, names), rng.choice(OPS), term(rng, d - 1, names))


def cond(rng, names):
    c = "%s %s %s" % (term(rng, 1, names), rng.choice(["<", "<=", "==", "!=", ">", ">="]), term(rng, 1, names))
    return c if rng.random() < 0.7 else "(%s) %s (%s)" % (c, rng.choice(["&&", "||"]), cond(rng, names))


def function(rng, k):
    ty = rng.choice(["int", "unsigned int", "long long", "short"])
    names = ["a", "b", "c"]
    body = ["%s r = %s;" % (ty, term(rng, 2, names))]
    for _ in range(rng.randint(0, 3)):
        body.append("if (%s) { r = %s; } else { %s }" % (
            cond(rng, names + ["r"]), term(rng, 2, names + ["r"]),
            "return %s;" % term(rng, 1, names + ["r"]) if rng.random() < 0.3 else "r = %s;" % term(rng, 1, names + ["r"])))
    return "%s f%d(%s a, %s b, %s c) { %s return r; }" % (ty, k, ty, ty, ty, " ".join(body))


@unittest.skipUnless(LEAN, "Lean is not installed")
class Semantics(unittest.TestCase):
    def test_lean_semantics_agree_with_the_reference_interpreter(self):
        rng = random.Random(41)
        text = "\n".join(function(rng, k) for k in range(120))
        module, unsupported, order = api.lower_module(text, "c")
        parts, expected = [Path(lean.IR_FILE).read_text(), "open AnyProof\n"], []
        for name in order:
            fn = module.get(name)
            if fn is None:
                continue
            try:
                rows = lean.program(fn, name)[0]
            except lean.Outside:
                continue
            parts.append("\n".join(rows) + "\n")
            ty = fn.params[0][1]
            pool = [ty.lo, ty.hi, 0, 1, -1 if ty.signed else 2, 2, 3, 7, ty.hi - 1]
            for _ in range(8):
                args = [rng.choice(pool + [rng.randint(ty.lo, ty.hi)]) for _ in fn.params]
                try:
                    want = ("ret", ir.run(module, name, list(args), ir.new_heap()))
                except ir.Trap as t:
                    want = ("trap", t.kind)
                parts.append(lean.concrete_run(fn, name, args) + "\n")
                expected.append((name, args, want))
        with tempfile.TemporaryDirectory() as d:
            Path(d, "S.lean").write_text("".join(parts))
            r = subprocess.run([LEAN, str(Path(d, "S.lean"))], capture_output=True, text=True, timeout=600)
        self.assertNotIn("error", r.stdout + r.stderr, (r.stdout + r.stderr)[:2000])
        got = re.findall(r"AnyProof\.Outcome\.(ret \(some \(AnyProof\.Val\.int \(?(-?\d+)\)?\)\)|trap \"([^\"]*)\" \d+|\w+)",
                         r.stdout)
        self.assertEqual(len(got), len(expected))
        traps = 0
        for (name, args, want), (whole, value, kind) in zip(expected, got):
            have = ("ret", int(value)) if value else ("trap", kind) if whole.startswith("trap") else ("other", whole)
            self.assertEqual(have, want, "%s%s" % (name, args))
            traps += want[0] == "trap"
        print("\nlean semantics: %d runs agree with the reference interpreter (%d traps)" % (len(expected), traps))
        self.assertGreater(len(expected), 500)
        self.assertGreater(traps, 50)


CASES = '''
int mx(int a, int b) { if (a > b) return a; return b; }
// requires: 0 <= a and a <= b
// ensures: a <= result and result <= b
int mid_ok(int a, int b) { return a + (b - a) / 2; }
// requires: 0 <= a and a <= b
// ensures: a <= result and result <= b
int mid(int a, int b) { return (a + b) / 2; }
// ensures: result >= 0
int absx(int x) { if (x < 0) return -x; return x; }
// requires: x > -2147483648
// ensures: result >= 0 and (result == x or result == -x)
int abs_ok(int x) { if (x < 0) return -x; return x; }
// requires: x > -2147483648
// ensures: result > 0
int abs_strict(int x) { if (x < 0) return -x; return x; }
// requires: lo <= hi
// ensures: lo <= result and result <= hi
int clamp(int x, int lo, int hi) { int r = x; if (r < lo) r = lo; if (r > hi) r = hi; return r; }
// ensures: lo <= result and result <= hi
int clamp_bad(int x, int lo, int hi) { int r = x; if (r < lo) r = lo; if (r > hi) r = hi; return r; }
// ensures: result == (a and not b)
_Bool andn(_Bool a, _Bool b) { return a && !b; }
// ensures: result == (a or not b)
_Bool andn_bad(_Bool a, _Bool b) { return a && !b; }
unsigned int inc(unsigned int x) { return x + 1u; }
int inc_bad(int x) { return x + 1; }
int tri(int n) { int s = 0; for (int i = 1; i <= n; i++) s += i; return s; }
'''
TRUE = {"mx", "mid_ok", "abs_ok", "clamp", "andn", "inc"}
FALSE = {"mid", "absx", "abs_strict", "clamp_bad", "andn_bad", "inc_bad"}


@unittest.skipUnless(LEAN, "Lean is not installed")
class Coverage(unittest.TestCase):
    def test_the_path_coverage_theorem_is_kernel_checked(self):
        """lean/AnyProof/Paths.lean: closed exploration plus a faithful tracer gives the contract."""
        import subprocess
        path = Path(__file__).resolve().parents[1] / "lean" / "AnyProof" / "Paths.lean"
        r = subprocess.run([LEAN, str(path)], capture_output=True, text=True, timeout=300)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertNotIn("sorry", r.stdout + r.stderr)
        self.assertNotIn("sorry", path.read_text())
        axioms = re.findall(r"'AnyProof\.Paths\.(\w+)' depends on axioms: \[([^\]]*)\]", r.stdout)
        self.assertEqual([n for n, _ in axioms], ["sound", "sound_outcomes", "sound_cut", "sound_every", "sound_cut_entry"])
        for name, used in axioms:
            self.assertEqual({x.strip() for x in used.split(",")}, {"propext", "Classical.choice", "Quot.sound"}, name)


@unittest.skipUnless(LEAN, "Lean is not installed")
class Recheck(unittest.TestCase):
    def test_only_true_contracts_are_kernel_checked(self):
        specs = project.source_specs(CASES, "c")
        engine = {f["name"]: f["status"] for f in api.verify_source(CASES, "c", specs)["functions"]}
        got = lean.recheck(CASES, "c", specs)
        for name in TRUE:
            self.assertEqual(engine[name], "model_proved", name)
            self.assertEqual(got[name]["lean"], "kernel_checked", name)
            self.assertLessEqual(set(got[name]["axioms"]), lean.ALLOWED_AXIOMS)
        for name in FALSE:
            self.assertEqual(engine[name], "counterexample_confirmed", name)
            self.assertEqual(got[name]["lean"], "not_rechecked", name)
        self.assertIn("a loop", got["tri"]["reason"])

    def test_python_functions_are_rechecked_too(self):
        text = ("# requires: lo <= hi\n# ensures: lo <= result and result <= hi\n"
                "def clamp(x: int, lo: int, hi: int) -> int:\n    if x < lo:\n        return lo\n"
                "    if x > hi:\n        return hi\n    return x\n\n"
                "# ensures: result > x and result > y\n"
                "def big(x: int, y: int) -> int:\n    return x if x > y else y\n")
        got = lean.recheck(text, "python", project.source_specs(text, "python"))
        self.assertEqual(got["clamp"]["lean"], "kernel_checked")
        self.assertEqual(got["big"]["lean"], "not_rechecked")

    def test_a_proof_script_cannot_smuggle_an_axiom(self):
        self.assertNotIn("sorryAx", lean.ALLOWED_AXIOMS)
        self.assertNotIn("sorry", lean.SCRIPT)


if __name__ == "__main__":
    unittest.main()
