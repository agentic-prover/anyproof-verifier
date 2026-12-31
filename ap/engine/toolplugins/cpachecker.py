"""CPAchecker: predicate abstraction with refinement (CEGAR) on a C function, bit-precise.

The harness states the written contract over nondeterministic inputs (scalar parameters only: short,
int, long and their unsigned forms, and bool; a pointer or array parameter is refused). An input that
does not meet a requires clause returns at once; each ensures clause guards its own call of
reach_error(), so the violated clause is known. CPAchecker is run on that one program several times:

  1. reachability      G ! call(reach_error())   --predicateAnalysis            must be TRUE
  2. signed overflow   G ! overflow              --predicateAnalysis--overflow  must be TRUE
  3. not vacuous       reach_error() placed after the call must be REACHED (FALSE), so some input
                       meets the requires clauses and returns
  4. termination       F end, only when the file has a loop: a reported non-terminating run
                       withdraws the proof; its TRUE is not relied on (see below)

Why TRUE in runs 1 and 2 is a proof and not a bounded result: predicateAnalysis computes an abstract
reachability graph over predicates found by interpolation and stops only at a fixed point that covers
every reachable state, with no unwinding bound; a bounded configuration (bmc*) is not used. Program
integers are encoded as bit-vectors (cpa.predicate.encodeBitvectorAs=BITVECTOR, MathSAT5), so
wrap-around is modelled; the unbounded-integer encoding, the only one that works where the native
solvers are missing (macOS), ignores overflow and is never used: detect() runs a program whose
verdict depends on wrap-around and reports the tool as not installed when that fails.

What CPAchecker does not check, found by experiment with 4.3, and therefore blocks a proof here
(the function is still searched for counterexamples, a clean result is `inconclusive`):
division by zero and INT_MIN / -1 (any / or % whose divisor is not a positive literal), shift
amounts, memory safety (arrays, pointers), float-to-integer range, calls to functions that are not
defined in the file (CPAchecker assumes they are pure), file-scope and static variables (only their
initial values would be covered), macros other than plain numbers, headers other than limits.h,
stdint.h, stdbool.h and stddef.h.

A proof is one of partial correctness: for every input that meets the requires clauses and on which
the function returns. CPAchecker's termination analysis is consulted only to withdraw a proof: its
TRUE is not trusted, because 4.3 reports `short s = 0; while (s < n) s++;` as terminating although
it loops for ever for n > 32767 where the conversion to short wraps (gcc, clang).
"""
import concurrent.futures
import glob
import os
import re
import subprocess
import tempfile

from .. import procs, backends, translate

SECONDS = 20        # CPAchecker's own CPU-time limit (--timelimit) for one run

PIN = ["--option", "solver.solver=MATHSAT5", "--option", "cpa.predicate.encodeBitvectorAs=BITVECTOR",
       "--option", "cpa.predicate.encodeFloatAs=FLOAT"]

NONDET = {"short": "short", "unsigned short": "ushort", "int": "int", "unsigned int": "uint",
          "long long": "longlong", "unsigned long long": "ulonglong"}

RESERVED = re.compile(r"\b(result|reach_error|ap_\w*|anyproof_\w*|__VERIFIER_\w*)\b")

# a program that is safe only when unsigned arithmetic wraps: the unbounded-integer encoding says FALSE
SMOKE = ("extern unsigned int __VERIFIER_nondet_uint(void);\nvoid reach_error(void) {}\n"
         "int anyproof_harness(void) {\n    unsigned int u = __VERIFIER_nondet_uint();\n"
         "    if (u == 4294967295u && u + 1u != 0u) reach_error();\n    return 0;\n}\n")

PRP = {"reach": "CHECK( init(anyproof_harness()), LTL(G ! call(reach_error())) )\n",
       "overflow": "CHECK( init(anyproof_harness()), LTL(G ! overflow) )\n",
       "term": "CHECK( init(anyproof_harness()), LTL(F end) )\n"}

HEADERS = r"#\s*include\s*<(?:limits|stdint|stdbool|stddef)\.h>\s*"
NUMBER_MACRO = r"#\s*define\s+[A-Za-z_]\w*(?:\s+[\s()+\-~]*\d\w*[\s()]*)?\s*"
TYPE_WORDS = {"int", "long", "short", "char", "unsigned", "signed", "void", "_Bool", "bool", "float", "double",
              "const", "volatile", "static", "register", "extern", "restrict", "inline"}
NOT_CALLS = {"if", "while", "for", "switch", "return", "sizeof", "case", "do", "else"}


def plain(text):
    """The text without comments; a string literal becomes "" and a character literal 0."""
    def one(m):
        s = m.group(0)
        return " " if s[0] == "/" else '""' if s[0] == '"' else "0"
    return re.sub(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'', one, text, flags=re.S)


def outer(code):
    """The file-scope text: every brace block replaced by {}. Also whether `static` occurs inside one."""
    out, depth, inner = [], 0, []
    for ch in code:
        if ch == "{":
            if depth == 0:
                out.append("{}")
            depth += 1
        elif ch == "}":
            depth -= 1
        elif depth == 0:
            out.append(ch)
        else:
            inner.append(ch)
    return "".join(out), bool(re.search(r"\bstatic\b", "".join(inner)))


WIDE = re.compile(r"\blong\b|64|\b(?!u?int(?:8|16|32)_t\b)\w+_t\b|\b(?:typedef|auto|typeof|__typeof__)\b")
# a minus sign that is no subtraction and stands before no number: after an operator, a bracket that opens, a word of the language, or what may be a cast
NEGATION = re.compile(r"(?:(?:^|[^\w)\]\s.\-])\s*|\b(?:return|case|else|do)\b\s*|\(\s*[A-Za-z_][\w\s]*\)\s*|-\s+)-(?!-)(?!\s*\d)|-\s+-|--\s*-")


def blockers(text):
    """Reasons why a clean CPAchecker result on this file is not a proof of the real function."""
    code = plain(text)
    why = []
    if "\\\n" in code:
        why.append("a line continued with a backslash")
    lines = code.split("\n")
    directives = [x for x in lines if x.lstrip().startswith("#")]
    if any(not re.fullmatch(HEADERS, x.strip()) and not re.fullmatch(NUMBER_MACRO, x.strip()) for x in directives):
        why.append("a preprocessor directive other than a macro for a plain number or the headers limits.h, "
                   "stdint.h, stdbool.h, stddef.h")
    code = "\n".join(x for x in lines if not x.lstrip().startswith("#"))
    if re.search(r"[/%](?!=?\s*[1-9]\d*(?![\w.]))", code):
        why.append("a division or remainder whose divisor is not a positive literal (CPAchecker checks neither "
                   "division by zero nor INT_MIN / -1)")
    if WIDE.search(code) and NEGATION.search(code):
        why.append("the negation of a value that may have 64 bits (CPAchecker does not check that it fits)")
    if re.search(r"<<|>>", code):
        why.append("a shift (CPAchecker does not check the shift amount)")
    if re.search(r"\b(float|double)\b|\d\.\d|\b\d+\.|(?<![\w.])\.\d", code):
        why.append("floating point (the range of a conversion to an integer is not checked)")
    if re.search(r"\bsizeof\b(?!\s*\(\s*(?:unsigned\s+|signed\s+)?(?:char|short|int|long|long\s+long)\s*\))", code):
        why.append("sizeof of something other than an integer type (CPAchecker takes a character constant for a char)")
    if any(re.search(r"\\[x0-7uU]|[^\x00-\x7f]", c) and c != "'\\0'" or len(re.sub(r"\\.", "x", c)) != 3
           for c in re.findall(r"/\*.*?\*/|//[^\n]*|\"(?:\\.|[^\"\\\n])*\"|('(?:\\.|[^'\\\n])*')", text, re.S) if c):
        why.append("a character constant given by its number, or of several characters (CPAchecker takes '\\x80' for 128)")
    if '"' in code:
        why.append("a string literal (memory safety is not checked)")
    if re.search(r"\b(volatile|asm|__asm__|__asm|_Atomic)\b", code):
        why.append("volatile, atomic or assembly code")
    top, static_inside = outer(code)
    types = set(TYPE_WORDS) | set(re.findall(r"\btypedef\b[^;]*?\b(\w+)\s*;", top))
    pointer = bool(re.search(r"\[|->", code))
    for m in re.finditer(r"\*(?!=)|\*=|&&|&=|&", code):
        if m.group(0) in ("*=", "&&", "&="):
            continue
        before = code[:m.start()].rstrip()
        word = re.search(r"([A-Za-z_]\w*)$", before)
        if not before or not re.search(r"[\w)\]]$", before):
            pointer = True          # a unary * or &
        elif m.group(0) == "*" and word and (
                word.group(1) in types or word.group(1).endswith("_t") or word.group(1) in NOT_CALLS
                or re.search(r"\b(struct|union|enum)\s+$", before[:word.start()])):
            pointer = True          # a pointer declaration, or * after return, case, sizeof
    if pointer:
        why.append("an array or a pointer (memory safety is not checked by this adapter)")
    defined = set(re.findall(r"\b([A-Za-z_]\w*)\s*\([^;{}]*\)\s*\{\}", top))
    called = {n for n in re.findall(r"\b([A-Za-z_]\w*)\s*\(", code) if n not in NOT_CALLS and n not in types}
    missing = sorted(called - defined)
    if missing:
        why.append("a call of code that is not defined in the file (%s); CPAchecker assumes such a function is "
                   "pure" % ", ".join(missing[:4]))
    rest = re.sub(r"[^;{}]*\)\s*\{\}", ";", top)
    for s in (x.strip() for x in rest.split(";")):
        if (not s or s.startswith("typedef") or ("(" in s and "=" not in s) or re.search(r"\bconst\b", s)
                or re.fullmatch(r"(struct|union|enum)\s*\w*\s*(\{\})?", s)):
            continue
        why.append("a file-scope variable (only its initial value would be covered)")
        break
    if static_inside:
        why.append("a static local variable (only its initial value would be covered)")
    return why


class CpaChecker(backends.Backend):
    name, langs, method, adapter = "cpachecker", ("c",), backends.DEDUCTIVE, True
    trust = ("CPAchecker's C frontend, its predicate analysis (predicate abstraction with interpolation-based "
             "refinement, run to a fixed point, no unwinding bound) and MathSAT5, with program integers encoded "
             "as bit-vectors for 64-bit x86 Linux (LP64; conversions to a narrower signed type wrap as in gcc "
             "and clang); the contract as translated to C by AnyProof; a proof covers every input that meets "
             "the requires clauses and on which the function returns: termination is not proved")
    install = ("official release CPAchecker-4.3-unix.zip from cpachecker.sosy-lab.org, unpacked under "
               "$ANYPROOF_TOOLS/cpachecker, Java 17 or later; the bit-precise solvers exist for Linux x86-64 only")

    def tool(self):
        return backends.find_tool("cpachecker")

    def env(self):
        env = dict(os.environ)
        home = env.get("JAVA_HOME")
        if home and os.path.isdir(os.path.join(home, "bin")):
            env["PATH"] = os.path.join(home, "bin") + os.pathsep + env.get("PATH", "")
        return env

    def launch(self, d, tag, program, prp, config, seconds):
        """One run of CPAchecker: (verdict, log, output folder). The verdict is TRUE, FALSE, UNKNOWN
        or ERROR; it is TRUE or FALSE only if the bit-precise solver was the one used."""
        src, spec, out = os.path.join(d, tag + ".c"), os.path.join(d, tag + ".prp"), os.path.join(d, "out-" + tag)
        with open(src, "w", encoding="utf-8") as fh:
            fh.write(program)
        with open(spec, "w", encoding="utf-8") as fh:
            fh.write(PRP[prp])
        cmd = [self.tool()] + (["--" + config] if config else []) + [
            "--64", "--spec", spec, "--timelimit", "%ds" % seconds, "--output-path", out] + PIN
        if re.search(r"^\s*#", program, re.M):
            cmd.append("--preprocess")
        try:
            r = procs.call(cmd + [src], capture_output=True, text=True, timeout=seconds + 40, cwd=d,
                               env=self.env())
        except subprocess.TimeoutExpired:
            return "UNKNOWN", "CPAchecker timed out", out
        except OSError as e:
            return "ERROR", "CPAchecker could not run: %s" % e, out
        log = r.stdout + r.stderr
        m = re.search(r"^Verification result: (TRUE|FALSE|UNKNOWN)", log, re.M)
        if not m:
            return "ERROR", log, out
        if m.group(1) != "UNKNOWN" and "MathSAT5" not in log:
            return "ERROR", "CPAchecker did not use its bit-precise solver", out
        return m.group(1), log, out

    def detect(self):
        if not self.tool():
            return None
        if not hasattr(self, "_version"):
            self._version = None
            with tempfile.TemporaryDirectory() as d:
                verdict, log, _ = self.launch(d, "smoke", SMOKE, "reach", "predicateAnalysis", 30)
            v = re.search(r"^CPAchecker (\S+)", log, re.M)
            s = re.search(r"MathSAT5 version (\S+)", log)
            if verdict == "TRUE" and v and s:      # wrap-around is modelled: the bit-precise encoding works
                self._version = "CPAchecker %s, predicateAnalysis, bit-vectors with MathSAT5 %s" % (v.group(1), s.group(1))
        return self._version

    def harness(self, text, func, spec):
        """(program, vacuity program, function, requires, ensures), or Untranslatable."""
        from .. import api
        f = next((x for x in api.parse_source(text, "c") if x["name"] == func), None)
        if f is None:
            raise translate.Untranslatable("function not found")
        if any(t is None for _, t in f["params"]) or f["ret"] is None:
            raise translate.Untranslatable("a parameter or result that is not an integer or a bool")
        names = [n for n, _ in f["params"]]
        if RESERVED.search(plain(text)) or func == "main":
            raise translate.Untranslatable("a name the harness uses itself")
        req, ens = translate.contract(spec, dict(f["params"]), f["ret"], translate.C)   # also refuses other types
        head = ["extern %s __VERIFIER_nondet_%s(void);" % (c, n) for c, n in sorted(NONDET.items())]
        head.append("void reach_error(void) {}")
        head += ["void ap_fail_%d(void) { reach_error(); }" % k for k in range(len(ens))]
        rows = ["int anyproof_harness(void) {"]
        for n, t in f["params"]:
            if t.kind == "bool":
                rows.append("    _Bool %s = __VERIFIER_nondet_int() != 0;" % n)
            else:
                c = translate.C.ctype(t)
                rows.append("    %s %s = __VERIFIER_nondet_%s();" % (c, n, NONDET[c]))
        rows += ["    if (!%s) return 0;" % c for c in req]
        call = "%s(%s);" % (func, ", ".join(names))
        rows.append("    " + (call if f["ret"].kind == "void" else "%s result = %s" % (translate.C.ctype(f["ret"]), call)))
        pre = text + "\n" + translate.C.HELPERS + "\n".join(head) + "\n" + "\n".join(rows) + "\n"
        checks = "".join("    if (!%s) ap_fail_%d();\n" % (c, k) for k, c in enumerate(ens))
        return pre + checks + "    return 0;\n}\n", pre + "    reach_error();\n    return 0;\n}\n", f, req, ens

    @staticmethod
    def inputs(out, f):
        """The parameter values of CPAchecker's counterexample, or None."""
        files = sorted(glob.glob(os.path.join(out, "Counterexample.*.assignment.txt")))
        if not files:
            return None
        seen = {}
        with open(files[0], encoding="utf-8", errors="replace") as fh:
            for name, k, value in re.findall(r"^anyproof_harness::(\w+)@(\d+): (-?\d+)\s*$", fh.read(), re.M):
                if name not in seen or int(k) < seen[name][0]:
                    seen[name] = (int(k), int(value))
        res = {}
        for n, t in f["params"]:
            v = seen.get(n, (0, 0))[1]       # absent from the model: its value does not matter on this path
            if t.kind == "bool":
                res[n] = bool(v)
            else:
                v %= 2 ** t.width            # the model's value is the bit pattern
                res[n] = v - 2 ** t.width if t.signed and v >= 2 ** (t.width - 1) else v
        return res

    @staticmethod
    def problem(log):
        """The line of a log that says why a run gave no verdict."""
        rows = [x.strip() for x in log.split("\n") if re.search(
            r"^Error|error:|SEVERE|WARNING|timed out|ecursion|nsupported|could not", x)]
        return (rows[0] if rows else "no verdict")[:160]

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        if spec.get("raises") or not (spec.get("requires") or spec.get("ensures")):
            return None
        try:
            program, vacuity, f, req, ens = self.harness(text, func, spec)
        except (translate.Untranslatable, KeyError, SyntaxError, ValueError, AttributeError, TypeError):
            return None          # never check a different claim from the one written
        last = len(text.split("\n"))
        loops = bool(re.search(r"\b(while|for|do|goto)\b", plain(text)))
        scope = "inputs that meet the requires clauses" if req else "unconstrained inputs"
        with tempfile.TemporaryDirectory() as d:
            with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
                jobs = [pool.submit(self.launch, d, "reach", program, "reach", "predicateAnalysis", SECONDS),
                        pool.submit(self.launch, d, "overflow", program, "overflow", "predicateAnalysis--overflow", SECONDS),
                        pool.submit(self.launch, d, "vacuity", vacuity, "reach", "predicateAnalysis", SECONDS)]
                (reach, rlog, rout), (over, olog, oout), (vac, vlog, _) = [j.result() for j in jobs]
            failures = []
            if reach == "FALSE":
                try:
                    path = [x for x in sorted(glob.glob(os.path.join(rout, "Counterexample.*.txt")))
                            if re.search(r"Counterexample\.\d+\.txt$", x)][0]
                    with open(path, encoding="utf-8", errors="replace") as fh:
                        k = re.search(r"-\{ap_fail_(\d+)\(\)\}->", fh.read())
                except (IndexError, OSError):
                    k = None
                what = "ensures clause violated: " + spec["ensures"][int(k.group(1))] if k else "an ensures clause violated"
                failures.append({"status": "potential_counterexample", "what": what, "line": None,
                                 "inputs": self.inputs(rout, f),
                                 "reason": "reported by CPAchecker for %s; not replayed by AnyProof" % scope})
            if over == "FALSE":
                m = re.search(r"integer overflow in line (\d+)", olog)
                if not m or int(m.group(1)) > last:
                    over, olog = "UNKNOWN", "error: CPAchecker reports an overflow outside the file's own lines"
                else:
                    failures.append({"status": "potential_counterexample", "what": "signed integer overflow",
                                     "line": int(m.group(1)), "inputs": self.inputs(oout, f),
                                     "reason": "reported by CPAchecker for %s; not replayed by AnyProof" % scope})
            if failures:
                return {"status": "potential_counterexample", "failures": failures}
            for verdict, log, what in ((reach, rlog, "the contract"), (over, olog, "signed overflow")):
                if verdict != "TRUE":
                    return {"status": "inconclusive", "reason": "CPAchecker gave no verdict on %s within %d "
                            "seconds of CPU time: %s" % (what, SECONDS, self.problem(log))}
            if vac != "FALSE":
                return {"status": "inconclusive", "reason": "CPAchecker found no input that meets the requires "
                        "clauses and returns" if vac == "TRUE" else "CPAchecker could not show that some input "
                        "meets the requires clauses and returns: %s" % self.problem(vlog)}
            why = blockers(text)
            if why:
                return {"status": "inconclusive", "reason": "CPAchecker found no violation of the contract and no "
                        "signed overflow for %s, but that is not a proof of this function: the file has %s"
                        % (scope, "; ".join(why))[:600]}
            term = "the file has no loop"
            if loops:
                tv, tlog, _ = self.launch(d, "term", program, "term", None, SECONDS)
                if tv == "FALSE":
                    return {"status": "inconclusive", "reason": "CPAchecker found no violation on any input on "
                            "which the function returns, but reports an input that meets the requires clauses "
                            "on which it does not return"}
                term = ("CPAchecker's termination analysis reports that it always returns (not relied on)"
                        if tv == "TRUE" else "CPAchecker did not decide whether it always returns")
        return {"status": "tool_proved", "translated_contract": {"requires": req, "ensures": ens},
                "termination": term,
                "reason": "CPAchecker proved, by predicate abstraction run to a fixed point with integers as "
                          "bit-vectors, that for %s the function meets the contract as translated to C whenever it "
                          "returns, with no signed overflow, and that some such input returns. Termination is not "
                          "part of the proof: %s" % (scope, term)}


BACKEND = CpaChecker()
