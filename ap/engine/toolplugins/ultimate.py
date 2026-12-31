"""Ultimate Automizer: an automatic proof of a C function against its written contract.

The harness states the contract exactly, for scalar parameters only (short, int, long and their
unsigned forms, and bool): every parameter is an unconstrained input (__VERIFIER_nondet_*), an
input outside a requires clause returns before the call, and each ensures clause that does not
hold calls reach_error(). Ultimate finds the loop invariants itself; none has to be written.

Up to three runs of the release's own wrapper, Ultimate.py, side by side on the same program:

  proof    property "G ! call(reach_error())", with signed overflow and division by zero switched
           on as checks in the same run;
  memory   property "G valid-deref" (every pointer dereference and array access), only when the
           file has an array, a pointer or an address;
  reached  the same harness with reach_error() placed after the call instead of the ensures
           checks: a violation here shows that some input meets the requires clauses and returns.

Integers. The wrapper starts with Ultimate's "Default" settings, which model C integers as
mathematical integers: unsigned arithmetic and conversions are reduced modulo the width, signed
arithmetic is not. That alone would prove `result > x` for `x + 1`. It is a proof of the real code
only because the same run also checks every signed operation for overflow: on an execution with no
signed overflow the mathematical result is the machine's result. When the Default run cannot decide
(a bitwise operation, which it over-approximates), the wrapper repeats the run with its bit-precise
"Bitvector" settings; a TRUE from either is accepted, and the reason says which one it was.

AnyProof asks again with the single clause `ensures: 1 == 0` after a proof under requires
clauses. The answer is the reached run's: an input that returns violates that clause, so it is
reported as a counterexample (from the earlier run of the same program when there is one); when no
input returns, the first answer was already inconclusive, never a proof.

tool_proved is returned only when the proof run and the memory run (when needed) both end with
Ultimate's own TRUE, no function outside the file is called, and the reached run does not show
that no input gets through. FALSE gives the input values of Ultimate's failure path, which
AnyProof runs on the real function. UNKNOWN, an error or a time-out is inconclusive.

Refused (None): a parameter or result that is not a scalar, a contract clause that cannot be
written in C exactly, and a function that (itself or through a function of the file it calls) has
a static local or mentions a global variable that is not const (the harness calls it once from the
initial state, so the proof would hold for the initial values only) or shifts by anything but a
literal below 32 (Ultimate does not check the amount of a shift of an unsigned value). Termination
is not proved: this is partial correctness.
"""
import concurrent.futures
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile

from .. import procs, backends, translate

SECONDS = 60        # wall-clock limit for the runs of one function (they run side by side)

REACH = "CHECK( init(anyproof_harness()), LTL(G ! call(reach_error())) )\n"
DEREF = "CHECK( init(anyproof_harness()), LTL(G valid-deref) )\n"

# The release's settings run trace abstraction inside a loop that measures CPU time by listing
# every process of the machine at each step, which takes minutes on a machine with many
# processes; this switches back to the plain trace-abstraction loop (the wrapper itself does so
# when it validates witnesses). It changes how the proof is searched, not what is checked.
PLAIN = ["--traceabstraction.use.sequential.cegar.loop.with.k-induction", "false"]
CHECKS = ["--cacsl2boogietranslator.check.absence.of.signed.integer.overflows", "CHECK",
          "--cacsl2boogietranslator.check.division.by.zero", "CHECK"]

# what Ultimate lists after a run in which everything it checked holds
GOOD = {"AllSpecificationsHoldResult", "PositiveResult", "InvariantResult", "ProcedureContractResult"}

NONDET = {("bool", 0, False): "bool", ("bv", 16, True): "short", ("bv", 16, False): "ushort",
          ("bv", 32, True): "int", ("bv", 32, False): "uint", ("bv", 64, True): "longlong",
          ("bv", 64, False): "ulonglong"}

RESERVED = re.compile(r"^(result|main|ap_\w*|anyproof_\w*|reach_error|__\w*)$")
OWN = re.compile(r"\b(reach_error|__VERIFIER_\w*|anyproof_\w*|ap_in_\w*|ap_ens)\b")
SHIFT = re.compile(r"(<<|>>)=?\s*(\(*\s*)(\w*)")


def _blank(text):
    """The source with comments, strings and character constants replaced by spaces."""
    def sub(m):
        return re.sub(r"[^\n]", " ", m.group(0))
    return re.sub(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'', sub, text, flags=re.S)


KEYWORDS = set("""auto break case char const continue default do double else enum extern float for goto if inline
int long register restrict return short signed sizeof static struct switch typedef union unsigned void volatile while
_Bool _Atomic _Thread_local __thread __extension__ __inline __restrict __attribute__""".split())


def state(code, func):
    """(reason, words). The reason says why a proof about one call from the initial state would not be
    a proof about the function, or is None; the words are every identifier used in the bodies looked at.
    Looked at: `func` and every function of the file it can reach by name. Refused: a static
    local (it keeps its value between calls), a global variable they mention that is not const (the
    harness calls the function once, with globals at their initial values), and a shift by anything
    but a literal below 32. `code` is the user's own source, already blanked."""
    code = "\n".join("" if line.lstrip().startswith("#") else line for line in code.split("\n"))
    depth, start, functions, variables = 0, 0, [], []
    for i, ch in enumerate(code):
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                return "braces that do not match", set()
            if depth == 0:
                item = code[start:i + 1]
                head = item[:item.index("{")]
                if head.rstrip().endswith(")") and "=" not in head:
                    m = re.search(r"([A-Za-z_]\w*)\s*\([^()]*\)\s*$", head)
                    functions.append((m.group(1) if m else None, item[item.index("{"):]))
                    start = i + 1
        elif ch == ";" and depth == 0:
            s = code[start:i].strip()
            start = i + 1
            if not s or re.match(r"typedef\b", s) or re.match(r"(struct|union|enum)\b[^{;=()]*(\{.*\})?$", s, re.S):
                continue                                    # a type, no variable
            head = re.split(r"[={]", s, maxsplit=1)[0]
            if "(" in s and "=" not in s and "{" not in s and "(*" not in re.sub(r"\s", "", s):
                continue                                    # a prototype
            if re.search(r"\bconst\b", head) and "*" not in head and "(" not in head:
                continue                                    # a constant
            variables.append(set(re.findall(r"[A-Za-z_]\w*", s)) - KEYWORDS)
    if code[start:].strip() or depth:
        return "source that is not understood", set()
    names = {n for n, _ in functions if n}
    reach, todo = set(), [func]
    while todo:
        n = todo.pop()
        if n in reach:
            continue
        reach.add(n)
        for name, body in functions:
            if name == n:
                todo += [w for w in set(re.findall(r"[A-Za-z_]\w*", body)) & names if w not in reach]
    reason, seen = None, set()
    for name, body in functions:
        if name is not None and name not in reach:
            continue
        words = set(re.findall(r"[A-Za-z_]\w*", body))
        seen |= words
        if re.search(r"\bstatic\b", body):
            reason = "a static local variable keeps its value between calls"
        elif shifts(body):
            reason = "a shift by an amount that is not a literal below 32"
        elif any(v & words for v in variables):
            reason = "a global variable that can change between calls"
    return reason, seen


def shifts(code):
    """True when a shift amount is anything but a literal from 0 to 31: every shifted value is at
    least 32 bits wide after promotion, so such a literal is always a defined amount (whether the
    result of a signed shift fits is part of Ultimate's overflow check). Ultimate does not check
    the amount of a shift of an unsigned value."""
    for m in SHIFT.finditer(code):
        amount, rest = m.group(3), code[m.end():].lstrip()[:1]
        if m.group(2).strip() or not amount.isdigit() or int(amount) > 31 or rest not in tuple(");,]}?:<>=!&|^") + ("",):
            return True         # also `1 << 2 + s`: what follows the literal must bind more loosely than the shift
    return False


# library functions whose effect on the function is only that it stops, or memory of its own
KNOWN = {"malloc", "calloc", "free", "abort", "exit", "assert", "__assert_fail", "__assert_rtn", "__builtin_expect"}
WHOLE = r"\s*\(\s*(?:unsigned\s+|signed\s+)?(?:char|short|int|long|long\s+long)(?:\s+int)?\s*\)"


def misread(own, source, words):
    """What the function uses that Ultimate was found to read differently from a compiler, or None. `own`: the user's own rows after
    the preprocessor, blanked. Ultimate puts the members of a struct side by side, so every size, distance and address that
    depends on padding is wrong; it takes `sizeof` of an array whose length is a variable from the variable's present value, the length of an
    array given by `[n] =` from the number of its values, and it has a version of qsort of its own that leaves the array as it was."""
    from .cpachecker import outer
    if re.search(r"\bsizeof\b(?!%s)|\b\w*(?:offsetof|[aA]lignof(?:__)?|_Alignas|typeof(?:__)?)\b" % WHOLE, own):
        return "the size or place of something other than an integer type"
    if re.search(r"[{,]\s*(?:\[[^\]]*\]\s*(?:\.\w+\s*|\[[^\]]*\]\s*)*|(?:\.\w+\s*)+(?:\[[^\]]*\]\s*)*)=(?!=)", own):
        return "first values given by place or name"
    if re.search(r"\b(?:struct|union)\b", own) and (words & {"malloc", "calloc"} or re.search(
            r"\b(?:void|char|int8_t|uint8_t|_Bool|bool)\b[^;,(){}]*\*|\([^();]*\*\s*\)", own)):
        return "the bytes of a struct or union"
    defined = set(re.findall(r"\b([A-Za-z_]\w*)\s*\([^;{}]*\)\s*\{\}", outer(own)[0]))
    called = (set(re.findall(r"\b([A-Za-z_]\w*)\s*\(", own)) - KEYWORDS | set(re.findall(r"\b([A-Za-z_]\w*)\s*\(", _blank(source))) - set(
        re.findall(r"\btypedef\b[^;]*?\b(\w+)\s*;", source))) & words
    left = sorted(called - defined - KNOWN - KEYWORDS)
    return "a function whose code it did not see (%s)" % ", ".join(left[:4]) if left else None


NUMBER = r"(?:0[xX][0-9a-fA-F]+|\d+)[uUlL]*"


def open_rest(code):
    """Is there a `%` or `%=` by something other than a positive literal? The smallest value of a type `% -1` is undefined in C, and Ultimate does not say so."""
    return any(not re.match(r"\s*(?=[^\W0]|0[xX]?0*[1-9a-fA-F])%s(?![\w.])" % NUMBER, code[m.end():]) for m in re.finditer(r"%=?", code))


def constant_dividend(code):
    """Can the left side of a `/` or `%` be a negative constant while its right side is no literal? Ultimate gets such a division wrong when it
    leaves no rest: `-6 / d` is not -2 for d = 3. It simplifies first, so `c * 0 - 6` counts as a constant too. True when in doubt."""
    named = set(re.findall(r"[A-Za-z_]\w*", " ".join(re.findall(r"\benum\b[^{};()]*\{([^}]*)\}", code))))
    for m in re.finditer(r"[/%](?!=)", code):
        if re.match(r"\s*(?:-\s*)?%s\b|\s*\(\s*(?:-\s*)?%s\s*\)" % (NUMBER, NUMBER), code[m.end():]):
            continue                                        # by a literal: read as a compiler does
        left = code[:m.start()].rstrip()
        word = re.search(r"[A-Za-z_]\w*$", left)
        if word and not re.search(r"(?<![\w.])[\d.]\w*$", left):
            if word[0] in named | KEYWORDS:
                return True
            continue                                        # a variable, perhaps times something
        if left.endswith("]"):
            continue                                        # an element
        number = re.search(r"(?<![\w.])%s$" % NUMBER, left)
        if number:
            before = left[:number.start()].rstrip()
            if re.search(r"[-~*/%)]$", before):             # a sign, a product or a cast in front of it
                return True
            continue                                        # a positive number
        if not left.endswith(")"):
            return True
        depth, i = 0, len(left)
        while i and (depth or i == len(left)):
            i -= 1
            depth += {")": 1, "(": -1}.get(left[i], 0)
        group = left[i + 1:-1]
        call = re.search(r"([A-Za-z_]\w*)\s*$", left[:i])
        if call and call[1] not in KEYWORDS:
            continue                                        # what a function returned
        names = [w for w in re.findall(r"(?<![\w.])[A-Za-z_]\w*", group) if w not in KEYWORDS]
        digits = re.findall(r"(?<![\w.])\d\w*", group)
        if not names or set(names) & named or re.search(r"[^\w\s()+*\-\[\].>]|(?<!-)>|\d\.|\.\d", group):
            return True
        if digits and (len(set(names)) != len(names) or any(re.fullmatch(r"0[xX]?0*[uUlL]*", x) for x in digits)):
            return True                                     # x - x - 6 or x * 0 - 6
    return False


class Ultimate(backends.Backend):
    name, langs, method, adapter = "ultimate", ("c",), backends.DEDUCTIVE, True
    trust = ("Ultimate Automizer's translation of C (LP64 data model) to Boogie, its trace-abstraction proof and "
             "its SMT solvers; machine integers are modelled as mathematical integers with every signed "
             "operation checked for overflow in the same run, or as bitvectors when it falls back to its "
             "bit-precise settings; the function is called once with the contract as translated to C by "
             "AnyProof; termination is not proved")
    install = ("UltimateAutomizer-linux.zip from github.com/ultimate-pa/ultimate/releases, unpacked, with "
               "Ultimate.py linked into the tools' bin folder (needs Java 21 and Python 3)")

    returned = {}       # program of a reached run that Ultimate answered FALSE -> the input it gave

    def tool(self):
        extra = [os.path.join(base, "ultimate", "UAutomizer-linux") for base in filter(None, [
            os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")])]
        return backends.find_tool("Ultimate.py", extra)

    def java(self):
        """A Java 21, the version this release's wrapper insists on."""
        if not hasattr(self, "_java"):
            found = None
            cands = [shutil.which("java")]
            for base in (os.environ.get("JAVA_HOME"), os.path.join(os.environ.get("ANYPROOF_TOOLS") or "", "jdk")):
                if base:
                    cands.append(os.path.join(base, "bin", "java"))
            for c in cands:
                if not c or not os.path.isfile(c):
                    continue
                try:
                    r = procs.call([c, "-version"], capture_output=True, text=True, timeout=30)
                except (OSError, subprocess.TimeoutExpired):
                    continue
                if re.search(r'version "21[."]', r.stdout + r.stderr):
                    found = c
                    break
            self._java = found          # set once it is known: functions are asked about side by side
        return self._java

    def detect(self):
        exe = self.tool()
        if not exe or not sys.platform.startswith("linux") or not self.java():
            return None         # the release carries Linux solver binaries
        v = backends._version([sys.executable, exe, "--version"])
        return v and "Ultimate Automizer %s" % v

    # ----------------------------------------------------------------- the program given to Ultimate

    @staticmethod
    def preprocess(text):
        """(source, origin): the source with its directives expanded by the system's C preprocessor,
        and for every line of it the line of `text` it came from (None for lines of a header).
        Ultimate's own parser does not find system headers."""
        if not re.search(r"^[ \t]*#", text, re.M):
            return text, list(range(1, len(text.split("\n")) + 1))
        cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
        if not cc:
            raise OSError("no C preprocessor (cc, gcc or clang) to expand the file's directives")
        r = procs.call([cc, "-E", "-x", "c", "-"], input=text, capture_output=True, text=True, timeout=60)
        if r.returncode != 0:
            err = [x for x in r.stderr.split("\n") if "error" in x]
            raise OSError("the C preprocessor failed: %s" % (err[0][:140] if err else ""))
        origin, mine, line = [], False, 0
        for row in r.stdout.split("\n"):
            m = re.match(r'#\s*(?:line\s+)?(\d+)\s+"([^"]*)"', row)
            if m:
                mine, line = m.group(2) == "<stdin>", int(m.group(1)) - 1
                origin.append(None)
                continue
            line += 1
            origin.append(line if mine else None)
        return r.stdout, origin

    def harness(self, text, func, spec):
        """(declarations, proof body, reached body, function, requires, ensures), or Untranslatable."""
        from .. import api
        f = next((x for x in api.parse_source(text, "c") if x["name"] == func), None)
        if f is None:
            raise translate.Untranslatable("function not found")
        if any(t is None for _, t in f["params"]) or f["ret"] is None:
            raise translate.Untranslatable("a parameter or result that is not an integer or a bool")
        names = [n for n, _ in f["params"]]
        if any(RESERVED.match(n) or n == func for n in names) or RESERVED.match(func) or len(set(names)) != len(names):
            raise translate.Untranslatable("a name the harness uses itself")
        req, ens = translate.contract(spec, dict(f["params"]), f["ret"], translate.C)   # also refuses other types
        decl = ["extern void reach_error(void);", "int ap_ens;"]
        start = ["int anyproof_harness(void) {"]
        for n, t in f["params"]:
            kind = NONDET[(t.kind, 0 if t.kind == "bool" else t.width, bool(t.kind != "bool" and t.signed))]
            ctype = translate.C.ctype(t)
            if "extern %s __VERIFIER_nondet_%s(void);" % (ctype, kind) not in decl:
                decl.append("extern %s __VERIFIER_nondet_%s(void);" % (ctype, kind))
            # the input is kept in a global of its own: Ultimate's failure path prints the globals
            decl.append("%s ap_in_%s;" % (ctype, n))
            start.append("    ap_in_%s = __VERIFIER_nondet_%s();" % (n, kind))
            start.append("    %s %s = ap_in_%s;" % (ctype, n, n))
        # an input outside a requires clause returns before the call: plain C, no assumption
        start += ["    if (!%s) return 0;" % c for c in req]
        call = "%s(%s);" % (func, ", ".join(names))
        start.append("    " + (call if f["ret"].kind == "void" else "%s result = %s" % (translate.C.ctype(f["ret"]), call)))
        proof = start + ["    if (!%s) { ap_ens = %d; reach_error(); }" % (c, k + 1) for k, c in enumerate(ens)]
        reached = start + ["    reach_error();"]
        return decl, proof + ["    return 0;", "}"], reached + ["    return 0;", "}"], f, req, ens

    # ----------------------------------------------------------------- one run of Ultimate.py

    def run(self, d, name, unit, prp, extra, seconds):
        """One run of the wrapper in its own folder. Returns verdict (TRUE, FALSE, or the wrapper's
        UNKNOWN/ERROR line, or TIMEOUT), the results Ultimate listed, and its failure path."""
        cwd = os.path.join(d, name)
        os.makedirs(os.path.join(cwd, "data"))
        os.makedirs(os.path.join(cwd, "witness"))
        with open(os.path.join(cwd, "property.prp"), "w", encoding="utf-8") as fh:
            fh.write(prp)
        # --data: Ultimate's own working files stay in this folder, not in the release's folder
        cmd = [sys.executable, self.tool(), "--spec", "property.prp", "--architecture", "64bit", "--file", unit,
               "--witness-dir", os.path.join(cwd, "witness"), "--data", os.path.join(cwd, "data")] + PLAIN + extra
        env = dict(os.environ, PATH=os.path.dirname(self.java()) + os.pathsep + os.environ.get("PATH", ""))
        out = {"name": name, "verdict": "TIMEOUT", "results": [], "path": "", "log": "", "bitprecise": False,
               "invariants": [], "undefined": [], "headers": False}
        try:
            p = procs.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                 stdin=subprocess.DEVNULL, start_new_session=True)
        except OSError as e:
            out["verdict"] = "ERROR: Ultimate could not run: %s" % e
            return out
        try:
            said = p.communicate(timeout=seconds)[0]
        except subprocess.TimeoutExpired:
            try:
                os.killpg(p.pid, signal.SIGKILL)        # the wrapper, its Java and the solvers it started
            except OSError:
                pass
            p.communicate()
            return out
        m = re.search(r"^Result:\s*\n(.*)$", said, re.M)
        out["verdict"] = m.group(1).strip() if m else "ERROR: no result (exit %d) %s" % (
            p.returncode, said.strip().split("\n")[-1][:120])
        out["bitprecise"] = "Retrying with bit-precise analysis" in said
        for key, fname in (("log", "Ultimate.log"), ("path", "UltimateCounterExample.errorpath")):
            try:
                with open(os.path.join(cwd, fname), encoding="utf-8", errors="replace") as fh:
                    out[key] = fh.read()
            except OSError:
                pass
        last = out["log"].split("### Bit-precise run ###")[-1]
        last = last[last.rfind("--- Results ---"):] if "--- Results ---" in last else ""
        out["results"] = [(kind, int(line) if line else None, what.strip()) for kind, line, what in re.findall(
            r"^\s+- (\w+Result)(?: \[Line: (\d+)\])?: (.*)$", last, re.M) if kind != "StatisticsResult"]
        out["invariants"] = [(k, int(line), inv.strip()) for k, line, inv in re.findall(
            r"^\s+- (InvariantResult) \[Line: (\d+)\]: Loop Invariant\s*\n\s*Derived loop invariant: (.*)$", last, re.M)]
        out["undefined"] = sorted(set(x.strip() for row in re.findall(
            r"functions are not defined or handled internally: (.*)$", out["log"], re.M) for x in row.split(",")))
        out["headers"] = "could not be resolved by CDT" in out["log"]
        return out

    @staticmethod
    def values(path, f):
        """(inputs, ensures number) from the last state of Ultimate's failure path, or (None, None)."""
        seen = {}
        for row in re.findall(r"^\s*VAL\s+\[(.*)\]\s*$", path, re.M):
            for name, value in re.findall(r"\b(ap_in_\w+|ap_ens)=(-?\d+)", row):
                seen[name] = int(value)
        res = {}
        for n, t in f["params"]:
            v = seen.get("ap_in_" + n)
            if v is None:
                return None, seen.get("ap_ens")
            if t.kind == "bool":
                if v not in (0, 1):
                    return None, seen.get("ap_ens")
                res[n] = bool(v)
            elif t.signed:
                if not -2 ** (t.width - 1) <= v < 2 ** (t.width - 1):
                    return None, seen.get("ap_ens")
                res[n] = v
            else:
                res[n] = v % 2 ** t.width       # an unsigned value is printed as any integer of its residue class
        return res, seen.get("ap_ens")

    # ----------------------------------------------------------------- the adapter

    def check(self, text, lang, func, spec, options):
        spec = dict(spec or {})
        if spec.get("raises"):
            return None
        try:
            decl, proof, reached, f, req, ens = self.harness(text, func, spec)
        except (translate.Untranslatable, KeyError, SyntaxError, ValueError, AttributeError, TypeError):
            return None          # never check a different claim from the one written
        try:
            source, origin = self.preprocess(text)
        except (OSError, subprocess.TimeoutExpired) as e:
            return {"status": "inconclusive", "reason": "Ultimate was not run: %s" % e}
        own = _blank("\n".join(row if origin[i] is not None else "" for i, row in enumerate(source.split("\n"))))
        refused, words = state(own, func)
        if OWN.search(own) or refused or re.search(r'^[ \t]*#[ \t]*include[ \t]*[^<\s]', text, re.M):       # a header of the project: not looked at
            return None          # see the module's text: a proof here would not be one of the real function
        memory = bool(re.search(r"\[|\*|->|&", _blank(source).replace("&&", "")))
        head = source + "\n" + "\n".join(decl) + "\n" + translate.C.HELPERS
        seconds = float(options.get("timeout") or os.environ.get("ANYPROOF_ULTIMATE_SECONDS") or SECONDS)
        scope = "inputs that meet the requires clauses" if req else "unconstrained inputs"
        key = head + "\n".join(reached)
        if spec.get("ensures") == ["1 == 0"] and key in self.returned:
            # AnyProof asks this after a proof, to see whether the requires clauses let anything through.
            # The reached run of that proof already answered it for this very program: Ultimate found an
            # input that meets the requires clauses and returns, and any such input violates `1 == 0`.
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "what": "ensures clause violated: 1 == 0", "line": None,
                "inputs": self.returned[key],
                "reason": "reported by Ultimate Automizer for %s; not replayed by AnyProof" % scope}]}
        with tempfile.TemporaryDirectory() as d:
            for name, body in (("unit.c", proof), ("reached.c", reached)):
                with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
                    fh.write(head + "\n".join(body) + "\n")
            jobs = [("proof", os.path.join(d, "unit.c"), REACH, CHECKS),
                    ("reached", os.path.join(d, "reached.c"), REACH, [])]
            if memory:
                jobs.append(("memory", os.path.join(d, "unit.c"), DEREF, []))
            with concurrent.futures.ThreadPoolExecutor(len(jobs)) as pool:
                runs = {r["name"]: r for r in pool.map(lambda j: self.run(d, j[0], j[1], j[2], j[3], seconds), jobs)}
        if runs["reached"]["verdict"].startswith("FALSE"):
            if len(self.returned) > 200:
                self.returned.clear()
            self.returned[key] = self.values(runs["reached"]["path"], f)[0]
        return self.judge(runs, f, spec, req, ens, origin, seconds, words, backends.FramaC.strings(text, func), misread(own, source, words) or (
            "a remainder by something other than a positive literal" if open_rest("\n".join([own] + ["(%s)" % c for c in req + ens])) else
            "a division whose left side may be a negative constant" if constant_dividend("\n".join([own] + ["(%s)" % c for c in req + ens])) else None))

    def judge(self, runs, f, spec, req, ens, origin, seconds, words, strings=False, odd=None):
        scope = "inputs that meet the requires clauses" if req else "unconstrained inputs"
        need = [runs[k] for k in ("proof", "memory") if k in runs]
        failures = []
        for r in need:
            if not r["verdict"].startswith("FALSE"):
                continue
            inputs, clause = self.values(r["path"], f)
            for kind, line, what in r["results"]:
                if kind != "CounterExampleResult":
                    continue
                if "reach_error" in what:
                    what = ("ensures clause violated: " + spec["ensures"][clause - 1]
                            if clause and 1 <= clause <= len(ens) else "an ensures clause is violated")
                    line = None
                else:
                    line = origin[line - 1] if line and line <= len(origin) else None
                failures.append({"status": "potential_counterexample", "what": what, "line": line, "inputs": inputs,
                                 "reason": "reported by Ultimate Automizer for %s; not replayed by AnyProof" % scope})
            if not any(k == "CounterExampleResult" for k, _, _ in r["results"]):
                failures.append({"status": "potential_counterexample", "what": "Ultimate reports " + r["verdict"],
                                 "line": None, "inputs": inputs,
                                 "reason": "reported by Ultimate Automizer for %s; not replayed by AnyProof" % scope})
        if failures:
            return {"status": "potential_counterexample", "failures": failures[:12]}
        for r in need:
            if r["verdict"] == "TIMEOUT":
                return {"status": "inconclusive", "reason": "Ultimate Automizer did not finish its %s run within %d "
                                                            "seconds" % (r["name"], seconds)}
            kinds = [k for k, _, _ in r["results"]]
            if r["verdict"] != "TRUE" or set(kinds) - GOOD or "AllSpecificationsHoldResult" not in kinds:
                return {"status": "inconclusive", "reason": "Ultimate Automizer did not decide its %s run: %s" % (
                    r["name"], r["verdict"][:200])}
            called = [u for u in r["undefined"] if u in words]      # not those only other functions call
            if called:
                return {"status": "inconclusive", "reason": "the function calls %s, which the file does not define: "
                        "Ultimate Automizer's result says nothing about what such a call changes" % ", ".join(called)}
            if r["headers"]:
                return {"status": "inconclusive", "reason": "Ultimate Automizer did not find a header the file includes"}
        if strings:
            return {"status": "inconclusive", "reason": "Ultimate Automizer proved it, but it takes strings inside the first values of a struct or an "
                                                        "array of arrays for something else, and the function uses a string"}
        if odd:
            return {"status": "inconclusive", "reason": "Ultimate Automizer proved it, but the function uses %s, which it was found to read differently from a compiler" % odd}
        shown = sum(1 for k, _, what in runs["proof"]["results"] if k == "PositiveResult" and "reach_error" in what)
        if shown != len(ens):
            return {"status": "inconclusive", "reason": "Ultimate Automizer listed %d of the %d ensures clauses as "
                                                        "proved" % (shown, len(ens))}
        got = runs["reached"]
        if got["verdict"] == "TRUE":
            return {"status": "inconclusive", "reason": "Ultimate Automizer shows that no input meets the requires "
                                                        "clauses and returns from the function: the contract holds "
                                                        "of nothing"}
        settings = ["bit-precise (Bitvector) settings" if r["bitprecise"] else
                    "integer (Default) settings with every signed operation checked for overflow" for r in need]
        checked = "no signed overflow and no division by zero" + (
            ", and every pointer dereference and array access is valid" if "memory" in runs else "")
        return {"status": "tool_proved", "translated_contract": {"requires": req, "ensures": ens},
                "settings": dict((r["name"], s) for r, s in zip(need, settings)),
                "invariants": ["line %s: %s" % (origin[line - 1] if line and line <= len(origin) else "?", what)
                               for kind, line, what in runs["proof"]["invariants"]],
                "reason": "Ultimate Automizer proved, for %s, that %s when the function returns, with %s (%s; LP64). "
                          "%s%s. Termination is not proved" % (
                              "all " + scope if req else "all inputs",
                              "every ensures clause holds" if ens else "nothing is violated", checked,
                              settings[0] if len(set(settings)) == 1 else ", ".join(
                                  "%s run: %s" % (r["name"], s) for r, s in zip(need, settings)),
                              "The loop invariants were found by the tool. " if runs["proof"]["invariants"] else "",
                              "It also found an input that meets the requires clauses and returns"
                              if got["verdict"].startswith("FALSE") else
                              "It did not decide whether any input meets the requires clauses and returns")}


BACKEND = Ultimate()
