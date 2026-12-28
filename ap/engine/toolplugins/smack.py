"""SMACK: a bounded search for a violation of a C function's contract, with integers as bit-vectors.

SMACK compiles the file with clang 14, translates the LLVM code to Boogie and gives it to Corral, which looks for an
error with Z3. The harness states the written contract over unconstrained inputs (scalar parameters only: short, int,
long and their unsigned forms, and bool): an input that does not meet a requires clause returns at once, and each
ensures clause guards its own failing assertion.

Bounded, always. Corral follows a loop or a recursion up to a limit (`--unroll`) and drops the paths that need
more; its only positive answer is "SMACK found no errors with unroll bound N". That is what is reported, also for
a function without a loop. SMACK's `--modular` mode proves annotated programs, but it needs its own annotations and
is not used.

Encoding. The default, `unbounded-integer`, ignores wrap-around: with it 2.11.0 finds nothing wrong with
`result > x` for `x + 1u`. The adapter always uses `--integer-encoding bit-vector`, and detect() runs that very
program: when SMACK does not find the error, the tool counts as not installed.

A second run, with a failing assertion right after the call, must find an error: some input meets the requires
clauses and returns within the bound.

SMACK checks the assertions and signed overflow. What it does not check here (division by zero, INT_MIN / -1, shift
amounts, memory) or assumes (code outside the file has no effect it can see, a global has its first value) turns a clean
result into `inconclusive`; the list is the one of the CPAchecker adapter. The input values of a reported
error are handed back, and AnyProof runs the real function on them.
"""
import glob
import os
import re
import subprocess
import tempfile

from .. import backends, procs, translate
from . import cpachecker, saw

SECONDS = 40        # SMACK's own time limit for one run
UNROLL = 8
OPTIONS = ["--entry-points", "anyproof_harness", "--integer-encoding", "bit-vector", "--verifier", "corral",
           "--solver", "z3", "--time-limit", str(SECONDS)]
RESERVED = re.compile(r"\b(\w*SMACK\w*|corral\w*|boogie\w*|contract|invariant|requires|ensures|assume|assert)\b", re.I)
SMOKE = ("extern unsigned int __VERIFIER_nondet_uint(void);\nextern void __VERIFIER_assert(int);\n"
         "int anyproof_harness(void) {\n    unsigned int x = __VERIFIER_nondet_uint();\n"
         "    if (%s) __VERIFIER_assert(0);\n    return 0;\n}\n")


class Wide(translate.C):
    """Clauses in __int128. Floor division is written out for its literal divisor: solvers handle that far better."""
    HELPERS = ""

    def fdiv(self, a, d):
        n = self.integer(d)
        return "(%s / %s - (%s %% %s %s 0))" % (a, n, a, n, "<" if d > 0 else ">")

    def fmod(self, a, d): return "(%s - %s * %s)" % (a, self.integer(d), self.fdiv(a, d))


class Long(Wide):
    """The same in long long, for clauses whose every term fits."""
    limit = 62

    def integer(self, v): return "(%dLL)" % v
    def intvar(self, n): return "((long long)%s)" % n


def contract(spec, f):
    """As translate.contract, each clause in the narrower of the two that holds it."""
    out = []
    for clauses in (spec.get("requires", []), spec.get("ensures", [])):
        rows = []
        for c in clauses:
            try:
                rows.append(Long(dict(f["params"]), f["ret"]).clause(c))
            except translate.Untranslatable:
                rows.append(Wide(dict(f["params"]), f["ret"]).clause(c))
        out.append(rows)
    return out


def harness(text, func, spec):
    """(the file with a harness, the same with a failing assertion after the call, function, requires, ensures)"""
    from .. import api
    f = next((x for x in api.parse_source(text, "c") if x["name"] == func), None)
    if f is None or set(spec) - {"requires", "ensures"}:
        raise translate.Untranslatable("function not found, or not a plain contract")
    if any(t is None for _, t in f["params"]) or f["ret"] is None:
        raise translate.Untranslatable("a parameter or result that is not an integer or a bool")
    code = cpachecker.plain(text)
    if (cpachecker.RESERVED.search(code) or RESERVED.search(code) or saw.RESERVED.search(code) or func == "main"
            or saw.CONDITIONAL.search(code)):
        raise translate.Untranslatable("a name the harness or the tool uses itself, or a conditional directive")
    top, _ = cpachecker.outer(code)
    if any(saw.LIBRARY.match(n) for n in re.findall(r"\b([A-Za-z_]\w*)\s*\([^;{}]*\)\s*\{\}", top)):
        raise translate.Untranslatable("the file defines a function of the C library, for which the tool has a model")
    req, ens = contract(spec, f)
    head = ["extern %s __VERIFIER_nondet_%s(void);" % (c, n) for c, n in sorted(cpachecker.NONDET.items())]
    head += ["extern void __VERIFIER_assert(int);"]
    head += ["void ap_fail_%d(void) { __VERIFIER_assert(0); }" % k for k in range(len(ens))]
    names = [n for n, _ in f["params"]]
    rows = ["void ap_run(%s) {" % (", ".join("%s ap_in_%s" % (translate.C.ctype(t), n) for n, t in f["params"]) or "void")]
    rows += ["    %s %s = ap_in_%s;" % (translate.C.ctype(t), n, n) for n, t in f["params"]]
    rows += ["    if (!%s) return;" % c for c in req]
    call = "%s(%s);" % (func, ", ".join(names))
    rows.append("    " + (call if f["ret"].kind == "void" else "%s result = %s" % (translate.C.ctype(f["ret"]), call)))
    drive = ["int anyproof_harness(void) {"]
    for n, t in f["params"]:
        if t.kind == "bool":
            drive.append("    _Bool ap_v_%s = __VERIFIER_nondet_int() != 0;" % n)
        else:
            c = translate.C.ctype(t)
            drive.append("    %s ap_v_%s = __VERIFIER_nondet_%s();" % (c, n, cpachecker.NONDET[c]))
    drive += ["    ap_run(%s);" % ", ".join("ap_v_" + n for n in names), "    return 0;", "}"]
    pre = text + "\n" + "\n".join(head) + "\n" + "\n".join(rows) + "\n"
    checks = "".join("    if (!%s) ap_fail_%d();\n" % (c, k) for k, c in enumerate(ens))
    end = "}\n" + "\n".join(drive) + "\n"
    return pre + checks + end, pre + "    __VERIFIER_assert(0);\n" + end, f, req, ens


class Smack(backends.Backend):
    name, langs, method, adapter = "smack", ("c",), backends.BOUNDED, True
    trust = ("clang 14, SMACK's translation of LLVM code to Boogie with integers as bit-vectors, Corral and Z3; loops and "
             "recursion followed up to a stated limit, so absence of a violation is not a proof; the contract as "
             "translated to C by AnyProof")
    install = ("release v2.11.0 of github.com/smackers/smack, built from source with LLVM 14's release binaries into "
               "$ANYPROOF_TOOLS/smack/install, with Corral, Z3 and the Python modules yaml, psutil and toml beside it "
               "(about 3 minutes with two cores)")

    def home(self):
        for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]):
            if os.path.isfile(os.path.join(base, "smack", "install", "bin", "smack")):
                return os.path.join(base, "smack")
        return None

    def run(self, d, name, program, more=()):
        """("clean" | "error" | "none", output)"""
        home = self.home()
        with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
            fh.write(program)
        env = dict(os.environ, TMPDIR=d, DOTNET_CLI_TELEMETRY_OPTOUT="1", PYTHONPATH=os.path.join(home, "py"))
        env["PATH"] = os.pathsep.join([os.path.join(home, x) for x in ("install/bin", "llvm/bin", "corral")] +
                                      glob.glob(os.path.join(home, "z3", "*", "bin")) + [env.get("PATH", "")])
        cmd = [os.path.join(home, "install", "bin", "smack")] + OPTIONS + list(more) + [name]
        try:
            r = procs.run(cmd, SECONDS + 30, cwd=d, env=env)
        except subprocess.TimeoutExpired:
            return "none", "SMACK timed out."
        out = r.stdout + r.stderr
        last = ([x.strip() for x in out.split("\n") if x.strip()] or [""])[-1]
        if r.returncode == 0 and re.fullmatch(r"SMACK found no errors with unroll bound \d+\.", last):
            return "clean", out
        if r.returncode in (1, 5) and re.fullmatch(r"SMACK found an error(: integer overflow)?\.", last):
            return "error", out
        return "none", out

    def detect(self):
        if not hasattr(self, "_version"):
            self._version = None
            if self.home():
                try:
                    with tempfile.TemporaryDirectory() as d:
                        # wrap-around is found, and what is true for wrapping arithmetic is not reported
                        if (self.run(d, "a.c", SMOKE % "!(x + 1u > x)", ["--unroll", "1"])[0] == "error"
                                and self.run(d, "b.c", SMOKE % "x == 4294967295u && x + 1u != 0u", ["--unroll", "1"])[0] == "clean"):
                            r = procs.call([os.path.join(self.home(), "install", "bin", "smack"), "--version"], text=True, timeout=30,
                                               capture_output=True, env=dict(os.environ, PYTHONPATH=os.path.join(self.home(), "py")))
                            m = re.search(r"SMACK version ([\w.]+)", r.stdout)
                            self._version = m and "SMACK %s, bit-vector encoding, Corral" % m.group(1)
                except (OSError, subprocess.TimeoutExpired):
                    pass
        return self._version

    @staticmethod
    def inputs(out, f):
        """The arguments with which the harness ran the function, from SMACK's error trace, or None."""
        res = {}
        for n, t in f["params"]:
            m = (re.search(r"\bap_run:arg:ap_in_%s = (-?\d+)" % n, out)
                 or t.kind == "bool" and re.search(r"\bap_v_%s = (-?\d+)" % n, out))
            if not m:
                return None
            v = int(m.group(1))
            if t.kind == "bool":
                res[n] = bool(v % 2)
            else:
                v %= 2 ** t.width           # the bit pattern, printed as an unsigned number
                res[n] = v - 2 ** t.width if t.signed and v >= 2 ** (t.width - 1) else v
        return res

    def failure(self, out, text, f, spec, scope):
        k, line = re.findall(r"CALL ap_fail_(\d+)\b", out), None
        if "integer overflow" in out.strip().split("\n")[-1]:
            what = "signed integer overflow"
            rows = [int(x) for x in re.findall(r"^unit\.c\((\d+),\d+\): ", out, re.M)]
            line = rows[-1] if rows and 0 < rows[-1] <= len(text.split("\n")) else None
        else:
            what = "ensures clause violated: " + spec["ensures"][int(k[-1])] if k else "an ensures clause violated"
        return {"status": "potential_counterexample", "what": what, "line": line, "inputs": self.inputs(out, f),
                "reason": "reported by SMACK for %s; not replayed by AnyProof" % scope}

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        if spec.get("raises") or not (spec.get("requires") or spec.get("ensures")):
            return None
        try:
            program, reach, f, req, ens = harness(text, func, spec)
        except (translate.Untranslatable, KeyError, SyntaxError, ValueError, AttributeError, TypeError):
            return None          # never check a different claim from the one written
        unroll = int((options or {}).get("unwind", UNROLL))
        more = ["--unroll", str(unroll)]
        scope = "inputs that meet the requires clauses" if req else "unconstrained inputs"
        with tempfile.TemporaryDirectory() as d:
            try:
                got, out = self.run(d, "unit.c", program, ["--check", "assertions", "integer-overflow"] + more)
                if got == "error":
                    return {"status": "potential_counterexample", "failures": [self.failure(out, text, f, spec, scope)]}
                if got == "none":
                    rows = [x.strip() for x in out.split("\n") if x.strip()]
                    said = [x for x in rows if "error" in x.lower() or "timed out" in x] or rows[-1:] or ["no output"]
                    return {"status": "inconclusive", "reason": "SMACK gave no verdict: %s" % said[0][:200]}
                odd = [x.strip() for x in out.split("\n") if "warning" in x.lower() and "found loop" not in x]
                if odd:
                    return {"status": "inconclusive", "reason": "SMACK found nothing, but it approximated the program: %s" % odd[0][:200]}
                got = self.run(d, "reach.c", reach, more)[0]
            except OSError as e:
                return {"status": "inconclusive", "reason": "SMACK could not run: %s" % e}
        if got != "error":
            return {"status": "inconclusive", "reason": "SMACK found no violation, but also no input that meets the requires "
                                                        "clauses and returns within %d loop iterations" % unroll}
        why = cpachecker.blockers(text)
        if why:
            return {"status": "inconclusive", "reason": ("SMACK found no violation of the contract and no signed overflow for "
                    "%s with loops followed %d times, but it does not check or see everything in this file: it has %s"
                    % (scope, unroll, "; ".join(why).replace("CPAchecker", "SMACK")))[:600]}
        return {"status": "bounded_no_violation", "bound": unroll, "within": "loops and recursion up to %d rounds" % unroll, "translated_contract": {"requires": req, "ensures": ens},
                "reason": "SMACK found no violation of the contract, translated to C, and no signed overflow for %s, with loops "
                          "and recursion followed %d times; this is not a proof" % (scope, unroll)}


BACKEND = Smack()
