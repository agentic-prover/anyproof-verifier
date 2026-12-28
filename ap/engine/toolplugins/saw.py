"""SAW (the Software Analysis Workbench, Galois): a proof of a C function by complete symbolic execution
of its LLVM bitcode, with integers as bit-vectors.

The file is compiled, unoptimised, by a clang whose bitcode SAW reads, together with one goal function
per ensures clause. A goal takes the function's parameters (scalars only: short, int, long and their
unsigned forms, and bool), returns 1 when a requires clause does not hold, else calls the real function
and returns whether the clause holds. SAW is asked to prove, with llvm_verify, that each goal returns 1
for all arguments. A last goal returns 0 after the call: SAW has to refute it, which shows that some
input meets the requires clauses and returns.

Why a success is a proof and not a bounded result: llvm_verify has no unwinding bound. It follows a
loop or a recursion until its solver shows that no input goes round again, so it finishes only when
every path of every input has been followed to its end; that also shows that every call returns. A loop
whose number of iterations has no small limit is never finished: SAW is stopped after a time limit and
the result is inconclusive. No assumption, override or loop invariant is ever given to SAW.

What is checked on the way. Clang's sanitizers are compiled in as traps, and reaching a trap fails the
goal: signed overflow, shift amounts and signed shifts that lose bits, division by zero and
INT_MIN / -1, array indices, bool values, __builtin_unreachable. SAW itself checks every memory access
and reads of uninitialised memory. A variable that can change between calls has no value in SAW, so a
function that reads one fails to verify; it is not taken at its initial value.

A clean result is still only `inconclusive` when the compiled program has something this translation or
SAW's model does not settle: floating point, volatile, atomics, assembly, code that is not in the file
(SAW has models of some library functions: its malloc never fails), pointers (the lifetime of a block's
variables and aliasing rules are not checked), structs and unions, arrays of arrays, and expressions whose
order of evaluation clang warns about.
"""
import os
import re
import shutil
import subprocess
import tempfile

from .. import procs, backends, translate
from . import cpachecker, ultimate

SECONDS = 60        # wall-clock limit for the SAW run of one function
NEWEST = 20         # the newest LLVM whose bitcode SAW 1.6 and Crux 0.12 document that they read

SANITIZE = "signed-integer-overflow,shift,integer-divide-by-zero,bounds,vla-bound,bool,unreachable,builtin"
FLAGS = ["-O0", "-Xclang", "-disable-O0-optnone", "-g", "-w", "-std=gnu11", "-fno-builtin", "-ffp-contract=off",
         "-fsanitize=" + SANITIZE, "-fsanitize-trap=all"]
RESERVED = re.compile(r"\b(result|ap_\w*|anyproof_\w*|crucible_\w*|__VERIFIER_\w*|__int128|__typeof__|__builtin_types_compatible_p"
                      r"|_Static_assert|main)\b")
KEYWORDS = ("auto break case char const continue default do double else enum extern float for goto if inline int long "
            "register restrict return short signed sizeof static struct switch typedef union unsigned void volatile "
            "while _Bool").split()
CONDITIONAL = re.compile(r"^[ \t]*(#|%:|\?\?=)[ \t]*(if|ifdef|ifndef|elif|else|pragma|line|include_next|import)\b|\b_Pragma\b"
                         r"|\b__attribute(__)?\b|\[\[|\b_Generic\b", re.M)
# functions the C library defines: SAW and Crux replace some of these by models of their own, also when
# the file defines them itself
LIBRARY = re.compile(r"^(mem\w+|str\w+|wcs\w+|is[a-z]+|to(upper|lower)|ato\w+|\w*printf\w*|\w*scanf|put\w*|get\w*|f?read|f?write"
                     r"|open|close|(m|c|re|aligned_)alloc|posix_memalign|free|abs|labs|llabs|l?l?div|abort|exit|_\w+|bcmp|bcopy|bzero"
                     r"|htons|htonl|ntohs|ntohl|sqrtf?|expf?|exp2f?|exp10f?|logf?|log2f?|log10f?|powf?|sinf?|cosf?|tanf?|asinf?|acosf?|atanf?"
                     r"|sinhf?|coshf?|tanhf?|asinhf?|acoshf?|atanhf?|atan2f?|hypotf?|expm1f?|log1pf?|cbrtf?|ceilf?|floorf?|fabsf?|fmaf?"
                     r"|roundf?|truncf?|rintf?|nearbyintf?|copysignf?|signal|raise|time|clock|rand|srand|sleep|assert)$")
MISSING = re.compile(r"Failed to load function handle|No implementation or override|[Uu]nsupported|[Uu]nimplemented|[Nn]ot supported")
INTRINSICS = re.compile(r"llvm\.(dbg\.\w+|[su](add|sub|mul)\.with\.overflow\.i(16|32|64|128)|ubsantrap|trap|memset\.\S+|memcpy\.\S+)$")


def clang():
    """A clang whose bitcode SAW and Crux read (LLVM 14 to 20), not Apple's, or None."""
    names = ["clang-%d" % v for v in range(NEWEST, 13, -1)]
    cands = [backends.find_tool(n) for n in names]
    cands += [os.path.join(p % v, "bin", "clang") for v in range(NEWEST, 13, -1) for p in (
        "/opt/homebrew/opt/llvm@%d", "/usr/local/opt/llvm@%d", "/usr/lib/llvm-%d")]
    for c in cands + [shutil.which("clang")]:
        if not c or not os.path.isfile(c):
            continue
        try:
            out = procs.call([c, "--version"], capture_output=True, text=True, timeout=20).stdout
        except (OSError, subprocess.TimeoutExpired):
            continue
        m = re.search(r"clang version (\d+)\.", out)
        if m and 14 <= int(m.group(1)) <= NEWEST and "Apple clang" not in out:
            return c
    return None


def program(text, func, spec):
    """(the file followed by a clean slate for the harness, function, requires, ensures), or Untranslatable."""
    from .. import api
    if RESERVED.search(ultimate._blank(text)) or CONDITIONAL.search(ultimate._blank(text).replace("\\\n", "")):
        raise translate.Untranslatable("a name the harness uses itself, or conditional compilation or attributes")
    found = [x for x in api.parse_source(text, "c") if x["name"] == func]
    if len(found) != 1:
        raise translate.Untranslatable("function not found")
    f = found[0]
    if any(t is None for _, t in f["params"]) or f["ret"] is None:
        raise translate.Untranslatable("a parameter or result that is not an integer or a bool")
    names = [n for n, _ in f["params"]]
    if func in names or len(set(names)) != len(names) or LIBRARY.match(func):
        raise translate.Untranslatable("a name the harness uses itself")
    req, ens = translate.contract(spec, dict(f["params"]), f["ret"], translate.C)     # also refuses other types
    void = f["ret"].kind == "void"
    # the harness is written without the file's macros, and the compiler confirms the types read by name
    rows = [text] + ["#undef %s" % w for w in KEYWORDS + [func] + names] + [
        # the harness's own 128-bit terms cannot overflow (translate.py bounds them); SAW checks that too
        '#line 1 "harness.c"', '#pragma clang attribute push(__attribute__((no_sanitize("undefined"))), apply_to = function)',
        translate.C.HELPERS]
    rows.append('_Static_assert(__builtin_types_compatible_p(__typeof__(%s), %s(%s)), "types");' % (
        func, "void" if void else translate.C.ctype(f["ret"]),
        ", ".join(translate.C.ctype(t) for _, t in f["params"]) or "void"))
    return "\n".join(rows) + "\n", f, req, ens


def call(f, func):
    """The call of the real function, as a C statement."""
    s = "%s(%s);" % (func, ", ".join(n for n, _ in f["params"]))
    return s if f["ret"].kind == "void" else "%s result = %s" % (translate.C.ctype(f["ret"]), s)


def goals(f, func, req, ens):
    """(C text, names): one goal per ensures clause (one for the runtime checks alone when there is
    none), then the goal that must be refuted."""
    head = ", ".join("int ap_in_%s" % n if t.kind == "bool" else "%s %s" % (translate.C.ctype(t), n)
                     for n, t in f["params"]) or "void"
    start = ["    _Bool %s = ap_in_%s != 0;" % (n, n) for n, t in f["params"] if t.kind == "bool"]
    start += ["    if (!%s) return 1;" % c for c in req] + ["    " + call(f, func)]
    out, names = [], []
    for name, last in [("ap_goal_%d" % k, "%s ? 1 : 0" % c) for k, c in enumerate(ens or ["1"])] + [("ap_reach", "0")]:
        out.append("int %s(%s) {\n%s\n    return %s;\n}" % (name, head, "\n".join(start), last))
        names.append(name)
    return "\n".join(out) + "\n#pragma clang attribute pop\n", names


def build(cc, d, text):
    """Compiles to unit.bc in d. (the program as text IR, None) or (None, why not)."""
    with open(os.path.join(d, "unit.c"), "w", encoding="utf-8") as fh:
        fh.write(text)
    for cmd in ([cc] + FLAGS + ["-S", "-emit-llvm", "unit.c", "-o", "unit.ll"],
                [cc, "-O0", "-w", "-c", "-emit-llvm", "-x", "ir", "unit.ll", "-o", "unit.bc"]):
        r = procs.call(cmd, capture_output=True, text=True, timeout=60, cwd=d)
        if r.returncode != 0:
            err = [x for x in r.stderr.split("\n") if "error" in x]
            return None, "clang could not compile this file with its harness: %s" % (err[0][:140] if err else "")
    with open(os.path.join(d, "unit.ll"), encoding="utf-8", errors="replace") as fh:
        return fh.read(), None


def expanded(cc, d, text):
    """The file after preprocessing, without the lines of system headers, or None."""
    r = procs.call([cc, "-E", "-x", "c", "-"], input=text, capture_output=True, text=True, timeout=60, cwd=d)
    if r.returncode != 0:
        return None
    rows, mine = [], True
    for row in r.stdout.split("\n"):
        m = re.match(r'#\s*(?:line\s+)?\d+\s+"([^"]*)"((?:\s\d)*)', row)
        if m:           # flag 3 marks a system header
            mine = "3" not in m.group(2).split()
        elif mine:
            rows.append(row)
    return "\n".join(rows)


def blockers(cc, d, text, ir):
    """Reasons why a clean result on this program says too little about the real function."""
    why = []
    code = "\n".join(x for x in ir.split("\n") if not re.match(r"^(!|source_filename|attributes |target )", x))
    outside = sorted(n for n in re.findall(r"^declare [^@\n]*@\"?([\w.$]+)", code, re.M) if not INTRINSICS.match(n))
    if outside:
        why.append("a call of code that is not in the file (%s)" % ", ".join(outside[:4]))
    own = sorted(n for n in re.findall(r"^define [^@\n]*@\"?([\w.$]+)", code, re.M) if LIBRARY.match(n))
    if own:
        why.append("a definition of a C library function (%s), which the tool may replace by its own model" % ", ".join(own[:4]))
    if re.search(r"\b(float|double|half|x86_fp80|fp128)\b", code):
        why.append("floating point")
    if re.search(r"\b(volatile|atomic|atomicrmw|cmpxchg|fence|asm)\b", code):
        why.append("volatile, atomic or assembly code")
    try:
        code = expanded(cc, d, text)
        order = procs.call([cc, "-fsyntax-only", "-Wno-everything", "-Werror=unsequenced", "unit.c"],
                               capture_output=True, text=True, timeout=60, cwd=d)
    except subprocess.TimeoutExpired:
        return why + ["source that could not be preprocessed in time"]
    if code is None:
        return why + ["source that could not be preprocessed"]
    plain = ultimate._blank(code)
    if any("pointer" in w for w in cpachecker.blockers(plain.replace("[", "(").replace("]", ")"))) or '"' in code:
        why.append("a pointer or a string (the lifetime of a block's variables and aliasing rules are not checked)")
    if re.search(r"\b(struct|union)\b", plain) or re.search(r"\]\s*\[", plain):
        why.append("a struct, a union or an array of arrays (an index past an inner array is not always seen)")
    if order.returncode != 0:
        why.append("an expression whose value depends on the order of evaluation")
    return why


def signed(value, t):
    if t.kind == "bool":
        return value != 0
    value %= 2 ** t.width
    return value - 2 ** t.width if t.signed and value >= 2 ** (t.width - 1) else value


class Saw(backends.Backend):
    name, langs, method, adapter = "saw", ("c",), backends.DEDUCTIVE, True
    sees_unset = True       # a read of memory without a value is an error in SAW
    trust = ("clang's translation of the file to unoptimised LLVM bitcode for this machine and its sanitizer checks, "
             "SAW's symbolic execution of that bitcode (every path followed to its end, no loop bound, integers as "
             "bit-vectors) and the Z3 that comes with SAW; another compiler or optimisation level is covered only as "
             "far as the C standard defines the result; the stack is assumed large enough; the contract as "
             "translated to C by AnyProof")
    install = ("official release saw-1.6 from github.com/GaloisInc/saw-script/releases (the archive with solvers), and a "
               "clang from LLVM 14 to 20, linked as clang-20 when the system's clang is newer")

    def tool(self):
        return backends.find_tool("saw")

    def detect(self):
        if not hasattr(self, "_version"):
            self._version = None
            exe, self._clang = self.tool(), clang()
            if exe and self._clang and os.path.isfile(os.path.join(os.path.dirname(os.path.realpath(exe)), "z3")):
                v = re.search(r"\d+\.\d+(\.\d+)?", backends._version([exe, "--version"]) or "")
                # wrap-around must be refuted and a true claim proved before anything is believed
                text = "int same(int x) { return x; }\nunsigned bump(unsigned x) { return x + 1u; }\n"
                good = self.check(text, "c", "same", {"ensures": ["result == x"]}, {}, smoke=True)
                bad = self.check(text, "c", "bump", {"ensures": ["result > x"]}, {}, smoke=True)
                if v and good and bad and good["status"] == "tool_proved" and bad["status"] == "potential_counterexample":
                    self._version = "SAW %s with its own Z3, bitcode from %s" % (v.group(0), backends._version([self._clang, "--version"]))
        return self._version

    def script(self, f, names):
        rows = ['m <- llvm_load_module "unit.bc";', "let spec = do {"]
        for i, (n, t) in enumerate(f["params"]):
            rows.append('  p%d <- llvm_fresh_var "in_%s" (llvm_int %d);' % (i, n, 32 if t.kind == "bool" else t.width))
        rows.append("  llvm_execute_func [%s];" % ", ".join("llvm_term p%d" % i for i in range(len(f["params"]))))
        rows += ["  llvm_return (llvm_term {{ 1 : [32] }});", "};"]
        for n in names:
            rows += ['print "AP start %s";' % n, 'llvm_verify m "%s" [] true spec z3;' % n, 'print "AP proved %s";' % n]
        return "\n".join(rows) + "\n"

    def launch(self, d, script, seconds):
        """SAW on one script: (output, timed out). The solvers are the release's own."""
        with open(os.path.join(d, "unit.saw"), "w", encoding="utf-8") as fh:
            fh.write(script)
        env = {k: v for k, v in os.environ.items() if k not in ("SAW_IMPORT_PATH", "SAW_JDK_JAR", "CRYPTOLPATH")}
        env["PATH"] = os.path.dirname(os.path.realpath(self.tool())) + os.pathsep + env.get("PATH", "")
        with open(os.path.join(d, "log"), "w+", encoding="utf-8", errors="replace") as log:
            p = procs.Popen([self.tool(), "unit.saw"], stdout=log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                                 cwd=d, env=env, start_new_session=True)
            late = False
            try:
                p.wait(timeout=seconds)
            except subprocess.TimeoutExpired:
                late = True
            finally:
                end_group(p)
            log.seek(0)
            return log.read(), late, p.returncode

    def check(self, text, lang, func, spec, options, smoke=False):
        spec = spec or {}
        if spec.get("raises"):
            return None
        try:
            unit, f, req, ens = program(text, func, spec)
        except (translate.Untranslatable, KeyError, SyntaxError, ValueError, AttributeError, TypeError):
            return None          # never check a different claim from the one written
        cc = getattr(self, "_clang", None) or clang()
        if not cc:
            return {"status": "inconclusive", "reason": "SAW needs a clang from LLVM 14 to %d" % NEWEST}
        body, names = goals(f, func, req, ens)
        with tempfile.TemporaryDirectory() as d:
            try:
                ir, err = build(cc, d, unit + body)
                if ir is None:
                    return {"status": "inconclusive", "reason": err}
                why = blockers(cc, d, text, ir)
                out, late, code = self.launch(d, self.script(f, names), SECONDS)
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "clang timed out"}
            except OSError as e:
                return {"status": "inconclusive", "reason": "SAW could not run: %s" % e}
        return self.judge(out, late, code, names, f, spec, req, ens, why, len(text.split("\n")))

    def judge(self, out, late, code, names, f, spec, req, ens, why, last):
        started = re.findall(r"^AP start (\w+)$", out, re.M)
        proved = re.findall(r"^AP proved (\w+)$", out, re.M)
        parts = re.split(r"^AP start \w+$", out, flags=re.M)
        tail = parts[-1] if started else out
        scope = "inputs that meet the requires clauses" if req else "all inputs"
        if late:
            return {"status": "inconclusive", "reason": "SAW did not finish within %d seconds: it follows every path to "
                    "its end, and a loop without a small limit on its iterations never ends" % SECONDS}
        model = re.search(r"^-+Counterexample-+\n(.*?)^-+$", tail, re.M | re.S)
        failed = started[-1] if started and len(proved) < len(started) else None
        if failed and failed != "ap_reach" and model and not MISSING.search(tail):
            seen = {n: int(v) for n, v in re.findall(r"^\s*in_(\w+): (-?\d+)\s*$", model.group(1), re.M)}
            inputs = {n: signed(seen.get(n, 0), t) for n, t in f["params"]}   # absent: any value does
            m = re.search(r"^Subgoal failed: \w+ (.*?)(?=^Goal size|\Z)", tail, re.M | re.S)
            said = m.group(1) if m else ""
            at = re.search(r"unit\.c:(\d+):\d+", said)
            line = int(at.group(1)) if at and int(at.group(1)) <= last else None
            if re.search(r"[Ll]iteral equality postcondition", said):
                k = int(failed.rsplit("_", 1)[1])
                what, line = "ensures clause violated: " + spec["ensures"][k] if ens else "the function's checks", None
            else:
                text = " ".join(said.split())
                what = ("a runtime check failed (signed overflow, a bad shift, division by zero or an array index)"
                        if "trap" in text.lower() else "a runtime check of SAW failed: " + text[:160])
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "what": what, "line": line, "inputs": inputs,
                "reason": "reported by SAW for %s; not replayed by AnyProof" % scope}]}
        if failed != "ap_reach" or proved != names[:-1] or code == 0:
            if proved == names and code == 0:
                return {"status": "inconclusive", "reason": "SAW found no input that meets the requires clauses and returns"}
            err = [x.strip() for x in tail.split("\n") if x.strip() and not re.match(
                r"\s*(Stack trace|\(builtin\)|unit\.saw|Verifying|Simulating|Checking|Loading)", x)]
            return {"status": "inconclusive", "reason": "SAW could not follow this function: %s" % " ".join(err)[:240]}
        if not model or not re.search(r"[Ll]iteral equality postcondition", tail):
            return {"status": "inconclusive", "reason": "SAW could not show that some input meets the requires clauses and "
                                                        "returns"}
        if why:
            return {"status": "inconclusive", "reason": "SAW followed every path and found no violation for %s, but that is "
                    "not a proof of this function: the file has %s" % (scope, "; ".join(why))[:700]}
        return {"status": "tool_proved", "terminates": True, "translated_contract": {"requires": req, "ensures": ens},
                "reason": "SAW followed every path of the function's bitcode to its end for %s, with no bound on loops and "
                          "integers as bit-vectors, and proved %s, no signed overflow, bad shift, division by zero or "
                          "index out of range, and that every such call returns; some such input exists"
                          % (scope, "every ensures clause as translated to C" if ens else "the runtime checks")}


def end_group(p):
    """Ends the process group started for one run (SAW and its solver); nothing else is in it."""
    import signal
    try:
        os.killpg(p.pid, signal.SIGKILL)
    except (OSError, ProcessLookupError):
        pass
    p.wait()


BACKEND = Saw()
