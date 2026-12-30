"""ESBMC's k-induction on a C function: a proof for every input and any number of loop rounds, bit-precise.

The adapter `esbmc` of backends.py unwinds loops of C++ eight times, which is bounded. This one runs `--k-induction`:

  1. contract, signed overflow, division, shifts   --k-induction must end with VERIFICATION SUCCESSFUL. ESBMC says that only
     when no run of k rounds fails and either no run is longer (forward condition) or every k rounds without a failure,
     begun in any state, are followed by another one (inductive step);
  2. not vacuous   an assertion placed after the call must be VIOLATED, so some input meets the requires clauses and returns.

What blocks a proof here (the function is still searched for a failure, a clean result is `inconclusive`): everything that blocks
one by CPAchecker, but for divisions and shifts, which ESBMC checks itself when it is asked to; and recursion, for which the
inductive step has no meaning (its rounds are those of loops); and structs, whose members it does not follow when it looks for reads of
variables without a value.

The program is the harness of the CPAchecker adapter, with the unknown inputs and the failing call as ESBMC names them. A proof
is one of partial correctness: for every input that meets the requires clauses and on which the function returns.
"""
import concurrent.futures
import os
import re
import subprocess
import tempfile

from .. import backends, procs, state, translate
from . import cpachecker

SECONDS = 30
FLAGS = ["--64", "--overflow-check", "--ub-shift-check", "--max-k-step", "300"]
CHECKED = ("a division or remainder", "a shift (")       # ESBMC looks at these itself


def recursive(text):
    """True when a function of the file can reach itself. Read from names, so more is refused than need be, not less."""
    code, bodies, depth, start, head = cpachecker.plain(text), {}, 0, 0, 0
    for i, ch in enumerate(code):
        if ch == "{":
            if depth == 0:
                head, start = code[start:i], i
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                name = re.search(r"([A-Za-z_]\w*)\s*\([^()]*(?:\([^()]*\)[^()]*)*\)\s*$", head)
                if name:
                    bodies[name.group(1)] = set(re.findall(r"[A-Za-z_]\w*", code[start:i]))
                start = i + 1
    for name in bodies:
        seen, todo = set(), [name]
        while todo:
            for w in bodies[todo.pop()] & set(bodies):
                if w == name:
                    return True
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
    return False


def blockers(text):
    why = [w for w in cpachecker.blockers(text) if not w.startswith(CHECKED)]
    if re.search(r"\b(struct|union)\b", cpachecker.plain(text)):
        why.append("a struct or union (ESBMC does not see that a member is read before it has a value)")
    if recursive(text):
        why.append("a function that calls itself (the inductive step counts rounds of loops)")
    return why


def spoken(program):
    """The harness as ESBMC reads it: its `main` asserts what the other one reports by a call."""
    program = re.sub(r"void ap_fail_(\d+)\(void\) \{ reach_error\(\); \}", r'void ap_fail_\1(void) { __ESBMC_assert(0, "anyproof ensures \1"); }', program)
    program = program.replace("void reach_error(void) {}", 'void reach_error(void) { __ESBMC_assert(0, "anyproof reachable"); }')
    return program + "int main(void) { return anyproof_harness(); }\n"


class EsbmcK(backends.Backend):
    name, langs, method, adapter = "esbmc-k-induction", ("c",), backends.DEDUCTIVE, True
    trust = ("ESBMC's C frontend, its k-induction (base case, forward condition and inductive step over bit-vectors, no fixed "
             "bound on loops) and its SMT solver, for 64-bit machines; the contract as translated to C by AnyProof; a proof "
             "covers every input that meets the requires clauses and on which the function returns: termination is not proved")
    sees_unset = True       # --uninitialised-vars-check, compared on 16 programs with scalars, arrays, loops, switch and goto
    install = "release from github.com/esbmc/esbmc, unpacked under ~/.anyproof/tools/esbmc"

    def tool(self):
        return backends.find_tool("esbmc")

    def detect(self):
        exe = self.tool()
        v = exe and backends._version([exe, "--version"])
        return v and "%s, k-induction" % v

    def launch(self, d, tag, program, how, seconds, more=()):
        """(verdict, log); the verdict is SUCCESSFUL, FAILED or UNKNOWN."""
        path = os.path.join(d, tag + ".c")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(program)
        try:
            r = procs.call([self.tool(), path] + FLAGS + list(more) + [how, "--timeout", "%ds" % seconds],
                           capture_output=True, text=True, timeout=seconds + 15, cwd=d)
        except subprocess.TimeoutExpired:
            return "UNKNOWN", "timed out"
        except OSError as e:
            return "UNKNOWN", "ESBMC could not run: %s" % e
        log = r.stdout + r.stderr
        said = re.findall(r"^VERIFICATION (SUCCESSFUL|FAILED|UNKNOWN)\s*$", log, re.M)
        code = {"SUCCESSFUL": 0, "FAILED": 1}
        if len(said) != 1 or code.get(said[0], r.returncode) != r.returncode:
            return "UNKNOWN", log
        return said[0], log

    @staticmethod
    def inputs(log, f):
        """The parameter values of ESBMC's counterexample, or None. It prints each assignment with its bits."""
        out = {}
        for n, t in f["params"]:
            m = re.search(r"^\s*%s = [^\n]*?\(([01 ]+)\)\s*$" % re.escape(n), log, re.M)
            if not m:
                return None
            v = int(m.group(1).replace(" ", ""), 2)
            if t.kind == "bool":
                out[n] = bool(v)
            else:
                v %= 2 ** t.width
                out[n] = v - 2 ** t.width if t.signed and v >= 2 ** (t.width - 1) else v
        return out

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        if spec.get("raises") or not (spec.get("requires") or spec.get("ensures")) or "__ESBMC" in text:
            return None
        try:
            program, vacuity, f, req, ens = cpachecker.BACKEND.harness(text, func, spec)
        except (translate.Untranslatable, KeyError, SyntaxError, ValueError, AttributeError, TypeError):
            return None          # never check a different claim from the one written
        seconds = max(5, int((options or {}).get("timeout") or SECONDS))
        scope = "inputs that meet the requires clauses" if req else "unconstrained inputs"
        with tempfile.TemporaryDirectory() as d, concurrent.futures.ThreadPoolExecutor(2) as pool:
            main = pool.submit(self.launch, d, "unit", spoken(program), "--k-induction", seconds)
            back = pool.submit(self.launch, d, "vacuity", spoken(vacuity), "--falsification", seconds)
            (said, log), (vac, vlog) = main.result(), back.result()
        if said == "FAILED":
            part = log[log.find("Violated property"):]
            k = re.search(r"anyproof ensures (\d+)", part)
            line = re.search(r"file \S*unit\.c line (\d+)", part)
            line = int(line.group(1)) if line else 0
            if k:
                what, line = "ensures clause violated: " + spec["ensures"][int(k.group(1))], None
            elif 0 < line <= len(text.split("\n")):
                what = next((w for key, w in (("overflow", "arithmetic overflow"), ("division by zero", "division by zero"), ("shift", "undefined shift"), ("uninitialized", "a variable is read before it has a value"))
                             if key in part.lower()), "a run-time check failed")
            else:
                return {"status": "inconclusive", "reason": "ESBMC reports a failure outside the file's own lines"}
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "what": what, "line": line, "inputs": self.inputs(log, f),
                "reason": "reported by ESBMC for %s; not replayed by AnyProof" % scope}]}
        if said != "SUCCESSFUL":
            return {"status": "inconclusive", "reason": "ESBMC's k-induction gave no verdict within %d seconds" % seconds}
        if vac != "FAILED" or "anyproof reachable" not in vlog:
            return {"status": "inconclusive", "reason": "ESBMC did not find an input that meets the requires clauses and returns"}
        why = blockers(text)
        if why:
            return {"status": "inconclusive", "reason": ("ESBMC found no violation of the contract for %s, but that is not counted as a proof of this "
                                                         "function: the file has %s" % (scope, "; ".join(why)))[:600]}
        why = state.unset(text, lang, func)
        if why:             # asked apart: with this check on, the inductive step fails for most loops
            with tempfile.TemporaryDirectory() as d:
                if self.launch(d, "unset", spoken(program), "--k-induction", seconds, ["--uninitialised-vars-check"])[0] != "SUCCESSFUL":
                    return {"status": "inconclusive", "reason": "ESBMC found nothing wrong, but %s" % why}
        k = re.search(r"\(k = (\d+)\)", log)
        return {"status": "tool_proved", "translated_contract": {"requires": req, "ensures": ens},
                "reason": "ESBMC proved by k-induction%s, with integers as bit-vectors, that for %s the function meets the contract as translated to C "
                          "whenever it returns, with no signed overflow, division by zero or undefined shift, and that some such input returns. "
                          "Termination is not part of the proof" % (" (k = %s)" % k.group(1) if k else "", scope)}


BACKEND = EsbmcK()
