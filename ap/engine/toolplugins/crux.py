"""Crux (crux-llvm, Galois): bounded symbolic execution of the LLVM bitcode of a C function.

The program is the one the SAW plug-in builds: the file compiled unoptimised, with clang's sanitizer
checks as traps, followed by a harness. The harness makes every parameter symbolic (scalars only:
short, int, long and their unsigned forms, and bool), returns when a requires clause does not hold,
calls the real function and asserts each ensures clause. A second entry point asserts something false
after the call; Crux has to refute it, which shows that some input meets the requires clauses and
returns within the bound.

SAW, from the same authors, has no loop bound and therefore gives proofs, but it never finishes on a loop
whose number of iterations the input decides. This plug-in is the bounded companion: every loop and
recursion is followed for a fixed number of iterations, so it also answers there. It is BOUNDED: even
when no path reached the bound the result is bounded_no_violation, never a proof.

A function that mentions a global or static variable that can change between calls is not checked
(Crux starts from the initial values). What makes a clean result of SAW inconclusive does so
here (saw.blockers): floating point, volatile, code outside the file, pointers, structs and so on.
"""
import os
import re
import subprocess
import tempfile

from .. import procs, backends, translate
from . import saw, ultimate

BOUNDS = (64, 8)    # iterations of a loop, calls of a recursion; the second is tried when time runs out
SECONDS = 20        # Crux's own limit for following the paths
GOAL = 10           # and for each question to the solver

DECLARE = "".join("%s crucible_int%d_t(const char *);\n" % (c, w) for c, w in (("short", 16), ("int", 32), ("long", 64)))
DECLARE += "void crucible_assert(unsigned char, const char *, int);\n"


def entries(f, func, req, ens):
    """The two entry points: the contract, and the one whose assertion must fail."""
    start = []
    for n, t in f["params"]:
        width, c = (32, "_Bool") if t.kind == "bool" else (t.width, translate.C.ctype(t))
        start.append('    %s %s = crucible_int%d_t("in_%s")%s;' % (c, n, width, n, " != 0" if t.kind == "bool" else ""))
    start += ["    if (!%s) return 0;" % c for c in req] + ["    " + saw.call(f, func)]
    checks = ['    crucible_assert(%s, "ap_ensures", %d);' % (c, k + 1) for k, c in enumerate(ens)]
    out = ""
    for name, last in (("ap_main", checks), ("ap_reach", ['    crucible_assert(0, "ap_reached", 1);'])):
        out += "int %s(void) {\n%s\n    return 0;\n}\n" % (name, "\n".join(start + last))
    return DECLARE + out + "#pragma clang attribute pop\n"


class Crux(backends.Backend):
    name, langs, method, adapter = "crux", ("c",), backends.BOUNDED, True
    trust = ("clang's translation of the file to unoptimised LLVM bitcode for this machine and its sanitizer checks, "
             "Crux's symbolic execution of that bitcode with loops and recursion followed for a fixed number of "
             "iterations, and Z3; the contract as translated to C by AnyProof")
    install = ("official release crux-llvm-0.12 from github.com/GaloisInc/crucible/releases, a clang from LLVM 14 to 20 "
               "(linked as clang-20 when the system's clang is newer), and z3")

    def tool(self):
        return backends.find_tool("crux-llvm")

    def solver(self):
        """The Z3 of the SAW release when it is there (the version Galois tests with), else any z3."""
        exe = backends.find_tool("saw")
        z3 = exe and os.path.join(os.path.dirname(os.path.realpath(exe)), "z3")
        return z3 if z3 and os.path.isfile(z3) else backends.find_tool("z3")

    def detect(self):
        if not hasattr(self, "_version"):
            self._version = None
            exe, self._clang = self.tool(), saw.clang()
            if exe and self._clang and self.solver():
                v = re.search(r"crux-llvm version: ([\d.]+)", backends._version([exe, "--version"]) or "")
                good = self.check("int same(int x) { return x; }\n", "c", "same", {"ensures": ["result == x"]}, {})
                bad = self.check("unsigned bump(unsigned x) { return x + 1u; }\n", "c", "bump", {"ensures": ["result > x"]}, {})
                if v and good and bad and good["status"] == "bounded_no_violation" and bad["status"] == "potential_counterexample":
                    self._version = "crux-llvm %s, bitcode from %s" % (v.group(1), backends._version([self._clang, "--version"]))
        return self._version

    def launch(self, d, entry, bound):
        """One run: (counts of the goals or None, output)."""
        with open(os.path.join(d, "crux.cfg"), "w", encoding="utf-8") as fh:
            fh.write("print-symbolic-vars: yes\n")
        env = {k: v for k, v in os.environ.items() if k not in ("CLANG", "CLANG_OPTS", "LLVM_LINK", "BLDDIR")}
        env["PATH"] = os.path.dirname(self.solver()) + os.pathsep + env.get("PATH", "")
        cmd = [self.tool(), "--config=crux.cfg", "--no-compile", "--no-execs", "--skip-report", "--no-colors", "--path-sat",
               "--solver=z3", "--iteration-bound=%d" % bound, "--recursion-bound=%d" % bound, "--timeout=%d" % SECONDS,
               "--goal-timeout=%d" % GOAL, "--entry-point=" + entry, "unit.bc"]
        with open(os.path.join(d, "log"), "w+", encoding="utf-8", errors="replace") as log:
            p = procs.Popen(cmd, stdout=log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, cwd=d, env=env,
                                 start_new_session=True)
            try:
                p.wait(timeout=SECONDS + 40)
            except subprocess.TimeoutExpired:
                pass
            finally:
                late = p.poll() is None
                saw.end_group(p)
            log.seek(0)
            out = re.sub(r"^\[Crux\] ?", "", log.read(), flags=re.M)
        counts = {k: int(v) for k, v in re.findall(r"^\s+(Total|Proved|Disproved|Incomplete|Unknown): (\d+)$", out, re.M)}
        said = re.search(r"^Overall status: (\w+)", out, re.M)
        if not counts and re.search(r"^All goals discharged through internal simplification\.$", out, re.M):
            counts = dict.fromkeys(("Total", "Proved", "Disproved", "Incomplete", "Unknown"), 0)
        if late or not said or len(counts) != 5 or re.search(r"timed out|timeout", out, re.I):
            return None, out
        return counts, out

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        if spec.get("raises"):
            return None
        try:
            unit, f, req, ens = saw.program(text, func, spec)
        except (translate.Untranslatable, KeyError, SyntaxError, ValueError, AttributeError, TypeError):
            return None          # never check a different claim from the one written
        cc = getattr(self, "_clang", None) or saw.clang()
        if not cc or not self.solver():
            return {"status": "inconclusive", "reason": "Crux needs a clang from LLVM 14 to %d and z3" % saw.NEWEST}
        last = len(text.split("\n"))
        scope = "inputs that meet the requires clauses" if req else "all inputs"
        with tempfile.TemporaryDirectory() as d:
            try:
                code = saw.expanded(cc, d, text)
                state = code and ultimate.state(re.sub(r"<<|>>", "+", ultimate._blank(code)), func)[0]
                if code is None or state:
                    return {"status": "inconclusive", "reason": "not checked with Crux: %s" % (state or "clang could not preprocess it")}
                ir, err = saw.build(cc, d, unit + entries(f, func, req, ens))
                if ir is None:
                    return {"status": "inconclusive", "reason": err}
                ir = re.sub(r"^declare [^@\n]*@crucible_\w+\(.*$", "", ir, flags=re.M)       # the harness's own
                why = saw.blockers(cc, d, text, ir)
                for bound in BOUNDS:
                    counts, out = self.launch(d, "ap_main", bound)
                    if counts:
                        break
                bad = self.failures(out, f, spec, scope, bound, last)
                if bad:
                    return {"status": "potential_counterexample", "failures": bad[:12]}
                if not counts:
                    return {"status": "inconclusive", "reason": "Crux did not finish within %d seconds, also with loops "
                            "followed for %d iterations only" % (SECONDS, BOUNDS[-1])}
                if counts["Disproved"] or counts["Unknown"]:
                    return {"status": "inconclusive", "reason": "Crux did not decide every check (%d of %d open)"
                            % (counts["Disproved"] + counts["Unknown"], counts["Total"])}
                seen, vac = self.launch(d, "ap_reach", bound)
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "clang timed out"}
            except OSError as e:
                return {"status": "inconclusive", "reason": "Crux could not run: %s" % e}
        if not seen or not re.search(r"^\s+ap_reached:1:0: error", vac, re.M):
            return {"status": "inconclusive", "reason": "Crux found no input that meets the requires clauses and returns "
                                                        "within %d iterations of a loop" % bound}
        if why:
            return {"status": "inconclusive", "reason": "Crux found no violation for %s, but the file has %s"
                    % (scope, "; ".join(why))[:700]}
        cut = ("some path was cut off there" if counts["Incomplete"] else "no path reached that limit")
        return {"status": "bounded_no_violation", "bound": bound, "complete": not counts["Incomplete"], "within": backends.within(bound - 1),
                "translated_contract": {"requires": req, "ensures": ens},
                "reason": "Crux found no violation of the contract as translated to C, no signed overflow, bad shift, "
                          "division by zero or memory error for %s, with each loop and recursion followed for at most %d "
                          "iterations (%s); this is not a proof"
                          % (scope, bound, cut)}

    def failures(self, out, f, spec, scope, bound, last):
        """One entry per counterexample in Crux's output."""
        res = []
        for part in re.split(r"^Found counterexample for verification goal$", out, flags=re.M)[1:]:
            head, _, values = part.partition("Symbolic variables:")
            if saw.MISSING.search(head):
                continue            # the tool stopped here: nothing is known about the function
            seen = {n: int(v, 0) for n, v in re.findall(r"^\s+in_(\w+) = (-?(?:0x[0-9a-fA-F]+|\d+)) at ", values, re.M)}
            inputs = {n: saw.signed(seen.get(n, 0), t) for n, t in f["params"]}      # absent: any value does
            k, at = re.search(r"^\s+ap_ensures:(\d+):0: error", head, re.M), re.search(r"unit\.c:(\d+):\d+: error", head)
            line = int(at.group(1)) if at and int(at.group(1)) <= last else None
            text = " ".join(head.split("error: in ", 1)[-1].split())[:160]
            if k:
                what, line = "ensures clause violated: " + spec["ensures"][int(k.group(1)) - 1], None
            elif "trap" in text:
                what = "a runtime check failed (signed overflow, a bad shift, division by zero or an array index)"
            else:
                what = "a runtime check of Crux failed: " + text
            res.append({"status": "potential_counterexample", "what": what, "line": line, "inputs": inputs,
                        "reason": "reported by Crux for %s within %d iterations of a loop; not replayed by AnyProof"
                                  % (scope, bound)})
        return res


BACKEND = Crux()
