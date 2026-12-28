"""KLEE: symbolic execution of the LLVM bitcode of a C function.

The harness states the written contract over symbolic inputs (scalar parameters only: short, int,
long and their unsigned forms, and bool), compiled by the clang of the LLVM version KLEE was built
with. A requires clause that does not hold ends the path silently; each ensures clause is its own
check, so the violated clause is known. Signed overflow and bad shifts are compiled in as checks
(-fsanitize=signed-integer-overflow,shift) whose handlers the harness defines, because this KLEE
build does not know them; division by zero, bad shifts and memory errors are KLEE's own checks.

The class is BOUNDED. When KLEE finishes every path with no error, no time-out, no concretised
value and no state dropped, that covers every input that meets the requires clauses for the bitcode
as compiled here, with globals at their initial values; it is still reported as
bounded_no_violation, never as a proof. A run that was cut short is inconclusive.

Nothing outside the function is run: KLEE interprets the bitcode and is started with
--external-calls=none, so a call to code that is not in the file ends that path with an error,
which is reported as inconclusive (KLEE itself still lets printf, fprintf, puts and getpid through).
"""
import glob
import os
import re
import shutil
import subprocess
import tempfile

from .. import procs, backends, translate

SECONDS = 20        # KLEE's own time limit (--max-time) for one function

# error files of KLEE that say the function itself failed on some input (by file suffix)
FAILS = {"overflow": "integer overflow or bad shift", "div": "division by zero", "ptr": "memory error",
         "abort": "abort was called", "assert": "an assertion failed", "free": "invalid free",
         "readonly": "write to read-only memory", "bad_vector_access": "vector accessed out of bounds"}

HANDLERS = "".join(
    'void __ubsan_handle_%s(void *ap_d%s) { klee_report_error("unit.c", 0, "%s", "overflow.err"); }\n' % (
        name, "".join(", void *ap_%d" % i for i in range(extra)), what)
    for name, extra, what in (
        ("add_overflow", 2, "signed integer overflow in an addition"),
        ("sub_overflow", 2, "signed integer overflow in a subtraction"),
        ("mul_overflow", 2, "signed integer overflow in a multiplication"),
        ("negate_overflow", 1, "signed integer overflow in a negation"),
        ("divrem_overflow", 2, "signed integer overflow in a division or remainder"),
        ("shift_out_of_bounds", 2, "shift by a negative or too large amount, or of a negative value")))

RESERVED = re.compile(r"^(result|main|ap_\w*|anyproof_\w*|klee_\w*|__\w*)$")


class Klee(backends.Backend):
    name, langs, method, adapter = "klee", ("c",), backends.BOUNDED, True
    trust = ("KLEE's interpretation of LLVM bitcode and its solver (STP); the bitcode is the function compiled "
             "without optimisation by the clang of KLEE's LLVM version for this machine, so another compiler, "
             "target or optimisation level is not covered; globals start at their initial values; the contract "
             "as translated to C by AnyProof")
    install = "brew install klee, or the container from klee-se.org"

    def tool(self):
        return backends.find_tool("klee")

    def detect(self):
        exe = self.tool()
        if not exe or not self.clang() or not self.include() or not backends.find_tool("ktest-tool"):
            return None
        return backends._version([exe, "--version"])

    def llvm(self):
        """The major LLVM version KLEE was built with."""
        if not hasattr(self, "_llvm"):
            self._llvm = None
            try:
                out = procs.call([self.tool(), "--version"], capture_output=True, text=True, timeout=20).stdout
                m = re.search(r"LLVM version (\d+)\.", out)
                self._llvm = m and int(m.group(1))
            except (OSError, TypeError, subprocess.TimeoutExpired):
                pass
        return self._llvm

    def clang(self):
        """A clang of the same major LLVM version as KLEE: its bitcode is what KLEE reads."""
        if hasattr(self, "_clang"):
            return self._clang
        self._clang, major = None, self.llvm() if self.tool() else None
        if not major:
            return None
        cands = [shutil.which("clang-%d" % major)] + [os.path.join(p, "bin", "clang") for p in (
            "/opt/homebrew/opt/llvm@%d" % major, "/usr/local/opt/llvm@%d" % major, "/usr/lib/llvm-%d" % major)]
        cands.append(shutil.which("clang"))
        for c in cands:
            if not c or not os.path.isfile(c):
                continue
            try:
                out = procs.call([c, "--version"], capture_output=True, text=True, timeout=20).stdout
            except (OSError, subprocess.TimeoutExpired):
                continue
            m = re.search(r"clang version (\d+)\.", out)
            if m and int(m.group(1)) == major and "Apple clang" not in out:
                self._clang = c
                break
        return self._clang

    def include(self):
        """The folder that holds klee/klee.h."""
        exe = self.tool()
        if not exe:
            return None
        for base in (os.path.dirname(os.path.dirname(os.path.realpath(exe))), os.path.dirname(os.path.dirname(exe)),
                     "/opt/homebrew", "/usr/local", "/usr"):
            if os.path.isfile(os.path.join(base, "include", "klee", "klee.h")):
                return os.path.join(base, "include")
        return None

    def harness(self, text, func, spec):
        """(program, function, requires, ensures): a main that states the written contract exactly,
        or Untranslatable."""
        from .. import api
        f = next((x for x in api.parse_source(text, "c") if x["name"] == func), None)
        if f is None:
            raise translate.Untranslatable("function not found")
        if any(t is None for _, t in f["params"]) or f["ret"] is None:
            raise translate.Untranslatable("a parameter or result that is not an integer or a bool")
        names = [n for n, _ in f["params"]]
        if any(RESERVED.match(n) or n == func for n in names) or RESERVED.match(func):
            raise translate.Untranslatable("a name the harness uses itself")
        req, ens = translate.contract(spec, dict(f["params"]), f["ret"], translate.C)   # also refuses other types
        rows = ["int main(void) {"]
        for n, t in f["params"]:
            if t.kind == "bool":
                rows.append('    unsigned char ap_in_%s; klee_make_symbolic(&ap_in_%s, 1, "%s"); '
                            "if (ap_in_%s > 1) klee_silent_exit(0); _Bool %s = ap_in_%s;" % (n, n, n, n, n, n))
            else:
                rows.append('    %s %s; klee_make_symbolic(&%s, sizeof %s, "%s");' % (translate.C.ctype(t), n, n, n, n))
        # an input outside a requires clause ends its path silently: the same as an assumption, and
        # unlike klee_assume it is not an error when a branch inside the clause already decided it
        rows += ["    if (!%s) klee_silent_exit(0);" % c for c in req]
        call = "%s(%s);" % (func, ", ".join(names))
        rows.append("    " + (call if f["ret"].kind == "void" else "%s result = %s" % (translate.C.ctype(f["ret"]), call)))
        rows += ['    if (!%s) klee_report_error("unit.c", 0, "anyproof ensures %d", "ensures%d.err");' % (c, k, k)
                 for k, c in enumerate(ens)]
        rows += ["    return 0;", "}"]
        program = ('#define main anyproof_user_main\n#line 1 "unit.c"\n' + text + "\n#undef main\n"
                   "#include <klee/klee.h>\n" + HANDLERS + translate.C.HELPERS + "\n".join(rows) + "\n")
        return program, f, req, ens

    def command(self, out):
        return [self.tool(), "--output-dir=" + out, "--max-time=%ds" % SECONDS, "--external-calls=none",
                "--check-div-zero", "--check-overshift", "--only-output-states-covering-new",
                "--exit-on-error-type=Abort", "--exit-on-error-type=Assert", "--exit-on-error-type=Free",
                "--exit-on-error-type=Overflow", "--exit-on-error-type=Ptr", "--exit-on-error-type=ReadOnly",
                "--exit-on-error-type=ReportError", "--exit-on-error-type=BadVectorAccess"]

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        if spec.get("raises"):
            return None
        try:
            program, f, req, ens = self.harness(text, func, spec)
        except (translate.Untranslatable, KeyError, SyntaxError, ValueError, AttributeError, TypeError):
            return None          # never check a different claim from the one written
        clang, inc = self.clang(), self.include()
        if not clang or not inc:
            return {"status": "inconclusive", "reason": "KLEE needs the clang of its own LLVM version and klee/klee.h"}
        last = len(text.split("\n"))
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "unit.c"), "w", encoding="utf-8") as fh:
                fh.write(program)
            try:
                c = procs.call([clang, "-I", inc, "-emit-llvm", "-c", "-g", "-O0", "-Xclang", "-disable-O0-optnone",
                                    "-fsanitize=signed-integer-overflow,shift", "-w", "unit.c", "-o", "unit.bc"],
                                   capture_output=True, text=True, timeout=60, cwd=d)
                if c.returncode != 0:
                    err = [x for x in c.stderr.split("\n") if "error" in x]
                    return {"status": "inconclusive",
                            "reason": "clang could not compile this file for KLEE: %s" % (err[0][:140] if err else "")}
                out = os.path.join(d, "out")
                r = procs.call(self.command(out) + ["unit.bc"], capture_output=True, text=True,
                                   timeout=SECONDS + 30, cwd=d)
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "KLEE timed out"}
            except OSError as e:
                return {"status": "inconclusive", "reason": "KLEE could not run: %s" % e}
            log = r.stdout + r.stderr
            for extra in ("warnings.txt", "messages.txt"):
                try:
                    with open(os.path.join(out, extra), encoding="utf-8", errors="replace") as fh:
                        log += "\n" + fh.read()
                except OSError:
                    pass
            errors = []
            for path in sorted(glob.glob(os.path.join(out, "*.err"))):
                base, kind = os.path.basename(path)[:-4].split(".", 1)
                with open(path, encoding="utf-8", errors="replace") as fh:
                    body = fh.read()
                errors.append((kind, body, self.inputs(os.path.join(out, base + ".ktest"), f)))
            early = glob.glob(os.path.join(out, "*.early"))
        scope = "inputs that meet the requires clauses" if req else "unconstrained inputs"
        failures, other = [], []
        for kind, body, inputs in errors:
            first = (re.search(r"^Error: (.*)$", body, re.M) or [None, kind])[1].strip()
            k = re.match(r"ensures(\d+)$", kind)
            if k:
                what, line = "ensures clause violated: " + spec["ensures"][int(k.group(1))], None
            elif kind in FAILS:
                what, line = first, None
                for fn_, ln in re.findall(r"^\s*#\d+ in (\w+)\s*\(.*\) at unit\.c:(\d+)", body, re.M):
                    if not fn_.startswith("__ubsan_handle_") and fn_ != "main" and int(ln) <= last:
                        line = int(ln)
                        break
            else:
                other.append(first)
                continue
            failures.append({"status": "potential_counterexample", "what": what, "line": line, "inputs": inputs,
                             "reason": "reported by KLEE for %s; not replayed by AnyProof" % scope})
        if failures:
            return {"status": "potential_counterexample", "failures": failures[:12]}
        if other:
            return {"status": "inconclusive", "reason": "KLEE could not follow a path of this function: %s"
                    % "; ".join(sorted(set(other)))[:200]}
        done = re.search(r"KLEE: done: completed paths = (\d+)", log)
        if r.returncode != 0 or not done:
            tail = [x for x in log.split("\n") if "ERROR" in x or "error" in x]
            return {"status": "inconclusive", "reason": "KLEE did not finish (exit %d): %s"
                    % (r.returncode, tail[0][:140] if tail else "")}
        paths = int(done.group(1))
        partial = [why for pat, why in (
            (r"HaltTimer invoked|halting execution", "its time limit of %d seconds was reached" % SECONDS),
            (r"concretiz", "a symbolic value was replaced by one concrete value (floating point, or an "
                           "address or size that depends on the input)"),
            (r"memory cap|skipping fork|max-forks|max-depth", "states were dropped at a resource limit"),
            (r"timed out|timeout|solver failure|Solver failure|failed external call|unable to|unsupported",
             "a solver query or an operation failed"),
            (r"calling external", "code outside the file was called")) if re.search(pat, log)]
        if early and not partial:
            partial.append("some paths were ended early")
        if partial:
            return {"status": "inconclusive", "reason": "KLEE found no violation on the %d paths it completed, but "
                    "the exploration was partial: %s" % (paths, "; ".join(partial))}
        if paths == 0:
            return {"status": "inconclusive", "reason": "KLEE found no input that meets the requires clauses and "
                                                        "returns"}
        bound = "every path of the unoptimised bitcode (%d completed), %s, within %d seconds" % (paths, scope, SECONDS)
        return {"status": "bounded_no_violation", "bound": bound, "paths": paths,
                "within": "every path of the compiled code, with variables outside functions at their first values",
                "translated_contract": {"requires": req, "ensures": ens},
                "reason": "KLEE explored every path of the function's bitcode for %s (%d paths completed, none cut "
                          "short) and found no violation of the contract as translated to C, no signed overflow, "
                          "bad shift, division by zero or memory error. It covers the bitcode clang %s produced "
                          "without optimisation for this machine, with globals at their initial values; this is "
                          "not a proof" % (scope, paths, self.llvm())}

    def inputs(self, ktest, f):
        """The parameter values of one KLEE test, read with ktest-tool, or None."""
        tool = backends.find_tool("ktest-tool")
        if not tool or not os.path.isfile(ktest):
            return None
        try:
            out = procs.call([tool, ktest], capture_output=True, text=True, timeout=30).stdout
        except (OSError, subprocess.TimeoutExpired):
            return None
        names = dict(re.findall(r"^object (\d+): name: '(\w+)'", out, re.M))
        data = dict(re.findall(r"^object (\d+): hex : 0x([0-9a-fA-F]*)", out, re.M))
        seen = {names[k]: bytes.fromhex(data[k]) for k in names if k in data}
        res = {}
        for n, t in f["params"]:
            raw = seen.get(n)
            if raw is None:
                return None
            if t.kind == "bool":
                if len(raw) != 1 or raw[0] > 1:
                    return None
                res[n] = bool(raw[0])
            else:
                if len(raw) * 8 != t.width:
                    return None
                res[n] = int.from_bytes(raw, "little", signed=bool(t.signed))    # the targets KLEE has here are little-endian
        return res


BACKEND = Klee()
