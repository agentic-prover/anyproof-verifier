"""The Sui Prover (Boogie and Z3) on one function of integers and truth values in a Sui Move module.

What is checked. A specification function is added to the user's module, in front of its closing brace (or at the
end of a file of the form `module a::m;`), so no line of the file moves:

    #[mode(spec), ext(spec(prove, target = a::m::f))]
    fun ap_contract(x: u64, ...): u64 {
        prover::prover::requires(R); ...
        let result = f(x, ...);
        prover::prover::ensures(D); prover::prover::ensures(E); ...
        result
    }

`requires` is assumed, `ensures` is proved, and the prover also proves that f does not abort, for whatever reason:
overflow, a cast, a division by zero, a shift, and an abort of the author's (`assert!`, `abort`) alike. An
input the function is meant to decline has to be excluded by a requires clause.

Clauses are printed over std::integer::Integer, which is unbounded. `//` and `%` are printed only where neither operand
can be negative by its form, so that every rounding agrees; D states that no divisor is zero and is proved too. A
requires clause may divide only by a positive constant. Anything else is not stated, and the tool does not apply.

What makes the result `tool_proved`:
  - exit status 0, the check of `ap_contract` reported as passed and nothing reported as failed;
  - the same function with `ensures(false)` added is refuted: some input meets the requires clauses;
  - the function and the functions of the file it reaches have no loop, no recursion, no call out of the
    file, no vector, struct or method call. So the proof rests on no library specification, and every call ends;
  - the file has no specification text, macro, `use fun` or attribute of its own that the prover could take as given.

The run is made without network access: proxies that lead nowhere, and git allowed to read files only. The
Sui framework and the prover's own packages must be in MOVE_HOME already. The prover's options for remote runs and for
explanations by a language model are never used.

A failed proof is a counterexample only when the values the prover prints fail on the real function.
"""
import ast
import os
import re
import signal
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import move as plug
from ..langtest import Unreadable

SECONDS = 40
MAX = 2 ** 256 - 1
ANSI = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
BANNED = re.compile(r"\b(?:spec|prover|ghost|macro|native|friend|script|address|integer|real|spec_only|verify_only|ap_\w*)\b|\buse\s+fun\b")
FINE = re.compile(r"#\[\s*(?:allow\s*\([\w\s,()]*\)|test|test_only|expected_failure[^\[\]]*|error)\s*\]")
WORDS = {"if", "else", "return", "abort", "let", "mut", "as", "true", "false", "fun", "public", "entry", "package", "copy", "move",
         "bool", "u8", "u16", "u32", "u64", "u128", "u256"}


class Clauses:
    """print(tree) -> (code, "int" or "bool", condition under which it has a value or None, cannot be negative)."""

    def __init__(self, kinds, ret, before):
        self.kinds, self.ret, self.before = kinds, ret, before

    def clause(self, text):
        code, kind, value, _ = self.print(langtest.clause_tree(text))
        if kind != "bool":
            raise Unreadable("a clause that is not a condition")
        return code, value

    def of(self, n, kind):
        got = self.print(n)
        if got[1] != kind:
            raise Unreadable("a value of another kind")
        return got

    @staticmethod
    def both(*conditions):
        held = [c for c in conditions if c]
        return "(%s)" % " && ".join(held) if held else None

    def name(self, name, kind):
        return ("%s.to_int()" % name, "int", None, True) if kind == "int" else (name, "bool", None, False)

    def print(self, n):
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return "true" if n.value else "false", "bool", None, False
            if type(n.value) is int and 0 <= n.value <= MAX:
                return "%du256.to_int()" % n.value, "int", None, True
        elif isinstance(n, ast.Name):
            if n.id == "result" and not self.before and self.ret:
                return self.name("result", self.ret)
            if n.id in self.kinds and n.id != "result":
                return self.name(n.id, self.kinds[n.id])
        elif isinstance(n, ast.BoolOp):
            every, codes, value = isinstance(n.op, ast.And), [], None
            for x in n.values:
                c, _, v, _ = self.of(x, "bool")
                if v and codes:         # evaluated only when the ones before did not decide
                    v = "(!(%s) || %s)" % (" && ".join(codes), v) if every else "(%s || %s)" % (" || ".join(codes), v)
                value = self.both(value, v)
                codes.append(c)
            return "(%s)" % (" && " if every else " || ").join(codes), "bool", value, False
        elif isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                c, _, v, _ = self.of(n.operand, "bool")
                return "(!%s)" % c, "bool", v, False
            if isinstance(n.op, ast.USub):
                c, _, v, _ = self.of(n.operand, "int")
                return "%s.neg()" % c, "int", v, False
        elif isinstance(n, ast.BinOp):
            (a, _, va, na), (b, _, vb, nb) = self.of(n.left, "int"), self.of(n.right, "int")
            if type(n.op) in (ast.Add, ast.Mult, ast.Sub):
                f = {ast.Add: "add", ast.Mult: "mul", ast.Sub: "sub"}[type(n.op)]
                return "%s.%s(%s)" % (a, f, b), "int", self.both(va, vb), na and nb and f != "sub"
            if type(n.op) in (ast.FloorDiv, ast.Mod):
                return self.divide("div" if isinstance(n.op, ast.FloorDiv) else "mod", (a, va, na), (b, vb, nb), n.right)
        elif isinstance(n, ast.Compare):
            terms, parts = [self.print(x) for x in [n.left] + n.comparators], []
            for i, op in enumerate(n.ops):
                (a, ka, _, _), (b, kb, _, _) = terms[i], terms[i + 1]
                if ka != kb or type(op) not in (ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE):
                    raise Unreadable("a comparison of values of different kinds")
                if type(op) in (ast.Eq, ast.NotEq):
                    parts.append("(%s %s %s)" % (a, "==" if isinstance(op, ast.Eq) else "!=", b))
                elif ka == "int":
                    parts.append("%s.%s(%s)" % (a, {ast.Lt: "lt", ast.LtE: "lte", ast.Gt: "gt", ast.GtE: "gte"}[type(op)], b))
                else:
                    raise Unreadable("an order of truth values")
            return "(%s)" % " && ".join(parts), "bool", self.both(*[t[2] for t in terms]), False
        elif isinstance(n, ast.IfExp):
            c, _, vc, _ = self.of(n.test, "bool")
            a, b = self.print(n.body), self.print(n.orelse)
            if a[1] != b[1]:
                raise Unreadable("a conditional expression with values of different kinds")
            return "(if (%s) { %s } else { %s })" % (c, a[0], b[0]), a[1], self.both(
                vc, a[2] and "(!%s || %s)" % (c, a[2]), b[2] and "(%s || %s)" % (c, b[2])), a[3] and b[3]
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "old" and len(a) == 1 and not self.before and isinstance(a[0], ast.Name) and a[0].id in self.kinds:
                return self.print(a[0])         # a parameter is a value here: the call does not change it
            if f == "implies" and len(a) == 2:
                (p, _, vp, _), (q, _, vq, _) = self.of(a[0], "bool"), self.of(a[1], "bool")
                return "(!%s || %s)" % (p, q), "bool", self.both(vp, vq and "(!%s || %s)" % (p, vq)), False
            if f in ("min", "max") and len(a) >= 2:
                xs = [self.of(x, "int") for x in a]
                code = xs[0][0]
                for x in xs[1:]:
                    code = "(if (%s.%s(%s)) { %s } else { %s })" % (code, "lte" if f == "min" else "gte", x[0], code, x[0])
                return code, "int", self.both(*[x[2] for x in xs]), all(x[3] for x in xs)
            if f == "abs" and len(a) == 1:
                x, _, v, natural = self.of(a[0], "int")
                return x if natural else "(if (%s.lt(0u8.to_int())) { %s.neg() } else { %s })" % (x, x, x), "int", v, True
            if f in ("tdiv", "rem") and len(a) == 2:
                (x, _, vx, nx), (y, _, vy, ny) = self.of(a[0], "int"), self.of(a[1], "int")
                return self.divide("div" if f == "tdiv" else "mod", (x, vx, nx), (y, vy, ny), a[1])
        raise Unreadable("the form %s" % type(n).__name__)

    def divide(self, f, a, b, divisor):
        if not (a[2] and b[2]):
            raise Unreadable("a division of values that may be negative")
        constant = isinstance(divisor, ast.Constant) and divisor.value > 0
        if self.before and not constant:
            raise Unreadable("a requires clause that divides by something else than a positive constant")
        return "%s.%s(%s)" % (a[0], f, b[0]), "int", self.both(a[1], b[1], None if constant else "(%s != 0u8.to_int())" % b[0]), True


def home(quiet):
    """{"path", "named", "insert"} of the only module of the file, or a reason in words."""
    found = list(plug.MODULE.finditer(quiet))
    if len(found) != 1 or found[0].group(1) is None:
        return "the file is not one single module with an address"
    m = found[0]
    if m.group(1) in ("std", "sui", "sui_system", "prover", "specs", "bridge") or re.fullmatch(r"(?:0x)?0*[0-3b]|0xdee9", m.group(1)):
        return "the module is at an address of the framework"
    end = len(quiet) if m.group(3) == ";" else plug.closing(quiet, m.end() - 1) - 1
    if end < 0 or m.group(3) == "{" and quiet[end + 1:].strip():
        return "the module is not closed, or there is code after it"
    return {"path": "%s::%s" % (m.group(1), m.group(2)), "named": None if m.group(1)[0].isdigit() else m.group(1), "insert": end,
            "line": m.group(3) == ";"}


def refusal(quiet, defs, target):
    """Why a proof about `target` in this file would rest on something not proved, or None."""
    m = BANNED.search(quiet)
    if m:
        return "the file uses `%s`, which has or can have a meaning of its own for the prover" % m.group(0)
    m = re.search(r"#\[[^\n]{0,40}", FINE.sub("", quiet))
    if m:
        return "the file has the attribute %s" % m.group(0)
    names = [d["name"] for d in defs]
    if len(set(names)) != len(names):
        return "a function is defined twice"
    held = {d["name"]: d for d in defs}
    calls = {}
    todo = [target["name"]]
    while todo:
        name = todo.pop()
        if name in calls:
            continue
        d = held[name]
        if d["body"] is None or d["generic"]:
            return "%s has no body or is generic" % name
        code = quiet[d["start"]:d["end"]]
        m = re.search(r"\b(?:while|loop|for|match|vector|break|continue|struct|enum)\b|::|\.\s*[A-Za-z_]|@|\"|'|\|(?!\|)\s*\w+\s*\|", code)
        if m:
            return "%s uses `%s`: only functions of integers and truth values without loops, library calls and method calls are " \
                   "sent" % (name, " ".join(m.group(0).split()))
        if any(w != "assert" for w in re.findall(r"\b([A-Za-z_]\w*)\s*!\s*\(", code)):
            return "%s uses a macro" % name
        used = set(re.findall(r"\b([a-z_]\w*)\s*(?=[(<])", re.sub(r"\bassert\s*!", " ", quiet[d["body"][0]:d["body"][1]])))
        local = set(re.findall(r"\blet\s+(?:mut\s+)?(\w+)", code)) | {p for p, _ in d["params"]}
        # `x (` and `x <` where x is a value are no calls; a name of the file always counts as one
        other = used - WORDS - set(names) - local
        if other:
            return "%s calls %s, which is not in the file" % (name, ", ".join(sorted(other)))
        calls[name] = {w for w in re.findall(plug.IDENT, quiet[d["body"][0]:d["body"][1]]) if w in held}
        todo += calls[name]
    for name in calls:
        seen, grow = set(), set(calls[name])
        while grow - seen:
            seen |= grow
            grow = set().union(*(calls[g] for g in grow))
        if name in seen:
            return "%s calls itself: that the calls end is not proved by this tool" % name
    return None


def tool():
    exe = backends.find_tool("sui-prover")
    base = os.environ.get("ANYPROOF_TOOLS") or os.path.join(os.path.expanduser("~"), ".anyproof", "tools")
    near = os.path.join(base, "sui-prover", "bin", "sui-prover")
    return exe or (near if os.access(near, os.X_OK) else None)


def environment(folder):
    nowhere = "http://127.0.0.1:9"
    env = {k: os.environ[k] for k in ("DOTNET_ROOT", "BOOGIE_EXE", "Z3_EXE", "MOVE_HOME") if k in os.environ}
    env.update(HOME=folder, TMPDIR=folder, PATH="/usr/local/bin:/usr/bin:/bin", LANG="C.UTF-8", NO_COLOR="1", DOTNET_CLI_TELEMETRY_OPTOUT="1",
               GIT_ALLOW_PROTOCOL="file", GIT_TERMINAL_PROMPT="0", http_proxy=nowhere, https_proxy=nowhere, all_proxy=nowhere,
               HTTP_PROXY=nowhere, HTTPS_PROXY=nowhere, ALL_PROXY=nowhere)
    return env


class SuiProver(backends.Backend):
    name, langs, method, adapter = "sui-prover", ("move",), backends.DEDUCTIVE, True
    trust = ("the Sui Prover: its translation of the compiled module to Boogie, and Boogie's and Z3's answers, accepted without a "
             "certificate; the clauses as printed over unbounded integers by AnyProof. Only functions of integers and truth values "
             "without loops, recursion and library calls. Gas is not covered")
    install = ("the Linux or macOS bottle of github.com/asymptotic-code/homebrew-sui-prover/releases, .NET 8 or newer and Z3; under "
               "$ANYPROOF_TOOLS/sui-prover with a start script, and MOVE_HOME filled by one run with network access")

    def detect(self):
        exe = tool()
        if not exe:
            return None
        with tempfile.TemporaryDirectory() as folder:
            try:
                r = procs.call([exe, "--version"], 60, text=True, cwd=folder, env=environment(folder))
            except (OSError, subprocess.TimeoutExpired):
                return None
        m = re.search(r"sui-prover\s+(\d[\w.]*)", r.stdout)
        return "Sui Prover " + m.group(1) if r.returncode == 0 and m else None

    def check(self, text, lang, func, spec, options):
        spec, exe = spec or {}, tool()
        if lang != "move" or not exe or any(v for k, v in spec.items() if k not in ("requires", "ensures")):
            return None
        if not spec.get("requires") and not spec.get("ensures"):
            return None
        no = lambda why: {"status": "inconclusive", "reason": why[:700]}
        quiet, L = plug.blank(text), plug.LANGUAGE
        defs = plug.definitions(text)
        target = next((d for d in defs if d["name"] == func), None)
        if target is None:
            return None
        module = home(quiet)
        why = module if isinstance(module, str) else refusal(quiet, defs, target)
        if why:
            return no("not checked: %s" % why)
        kind = lambda t: {"int": "int", "bool": "bool"}.get((L.shape(t) or ("",))[0]) if t and "&" not in t and not re.search(r"\bi\d", t) else None
        kinds = {p: kind(t) for p, t in target["params"]}
        ret = kind(target["ret"]) if target["ret"] not in (None, "()") else None
        if not kinds or None in kinds.values() or "result" in kinds or "_" in kinds or target["ret"] not in (None, "()") and not ret:
            return no("not checked: a parameter or the result is not an unsigned integer or a truth value")
        try:
            req = [Clauses(kinds, None, True).clause(c)[0] for c in spec.get("requires", [])]
            ens = [Clauses(kinds, ret, False).clause(c) for c in spec.get("ensures", [])]
        except (Unreadable, SyntaxError, ValueError, RecursionError):
            return None                 # never check a different claim from the one written
        after = [x for code, value in ens for x in (value, code) if x]
        seconds = int(options.get("timeout", 120))
        runs = [self.prove(exe, text, module, target, req, after + more, ret, seconds) for more in ([], ["false"])]
        for r in runs:
            if isinstance(r, str):
                return no(r)
        (code, said), (absurd, told) = runs
        base = {"translated_contract": {"requires": req, "ensures": after, "aborts": "never"}}
        passed = lambda out: re.search(r"✅\s*\S*::ap_contract_Check\b", out) is not None
        failed = lambda out: re.search(r"❌\s*\S*::ap_contract_Check\b", out) is not None
        broken = lambda out: "❌" in out or re.search(r"(?m)^\s*(?:error|bug)\b|exiting with|⏰|[Tt]imed? ?out", out) is not None
        if code or not passed(said) or broken(said):
            if not failed(said):
                return no("the Sui Prover did not verify the file: %s" % self.message(said))
            return dict(base, **self.failure(text, func, spec, target, said, no))
        if not absurd or not failed(told) or passed(told):
            return dict(base, **no("the Sui Prover also proves `ensures(false)`, or gives no clear answer to it: no input may meet the "
                                   "requires clauses, so the proof may say nothing (%s)" % self.message(told)))
        claim = "for every input that meets the requires clauses the call returns, does not abort (overflow, cast, division by zero, " \
                "shift, or an abort of the author's)%s. Gas is not covered" % (" and every ensures clause is true" if ens else "")
        return dict(base, status="tool_proved", claim=claim, reason="the Sui Prover verified %s: %s. With `ensures(false)` added it is "
                    "refuted, so the contract is not empty" % (func, claim))

    @staticmethod
    def prove(exe, text, module, target, requires, ensures, ret, seconds):
        """(exit status, output), or why there is none."""
        rows = ["prover::prover::requires(%s);" % c for c in requires]
        rows.append("%s%s(%s);" % ("let result = " if ret else "", target["name"], ", ".join(p for p, _ in target["params"])))
        rows += ["prover::prover::ensures(%s);" % c for c in ensures] + (["result"] if ret else [])
        unit = " #[mode(spec), ext(spec(prove, target = %s::%s))] fun ap_contract(%s)%s { %s } " % (
            module["path"], target["name"], ", ".join("%s: %s" % x for x in target["params"]), ": " + target["ret"] if ret else "", " ".join(rows))
        at = module["insert"]
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            os.makedirs(os.path.join(work, "home"))
            os.makedirs(os.path.join(work, "unit", "sources"))
            with open(os.path.join(work, "unit", "Move.toml"), "w", encoding="utf-8") as fh:
                fh.write('[package]\nname = "unit"\nedition = "2024.beta"\n[addresses]\n%s' % (
                    '%s = "0xa9a900"\n' % module["named"] if module["named"] else ""))
            with open(os.path.join(work, "unit", "sources", "unit.move"), "w", encoding="utf-8") as fh:
                fh.write(text[:at] + ("\n" if module["line"] else "") + unit + text[at:])
            cmd = [exe, "--path", os.path.join(work, "unit"), "--skip-fetch-latest-git-deps", "--backend", "boogie", "--timeout",
                   str(SECONDS), "--force-timeout", "--ci", "--functions", "ap_contract"]
            try:
                p = procs.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, text=True, errors="replace",
                                cwd=work, env=environment(os.path.join(work, "home")), limit=seconds)
            except OSError as e:
                return "the Sui Prover could not run: %s" % e
            with p:
                try:
                    out, _ = p.communicate(timeout=seconds)
                except subprocess.TimeoutExpired:
                    return "the Sui Prover did not finish in %d seconds" % seconds
                finally:
                    try:
                        os.killpg(p.pid, signal.SIGKILL)
                    except OSError:
                        pass
        return p.returncode, ANSI.sub("", out)

    @staticmethod
    def message(out):
        rows = [" ".join(x.split()) for x in out.split("\n") if x.strip()]
        return "; ".join([x for x in rows if re.match(r"(?:error|bug)\b", x)][:3] or rows[-1:])[:300]

    def failure(self, text, func, spec, target, said, no):
        values = {}
        for m in re.finditer(r"^\s*=\s+([a-z_]\w*) = (true|false|\d+)(?:u\d+)?\s*$", said, re.M):
            values.setdefault(m.group(1), {"true": True, "false": False}.get(m.group(2)) if m.group(2) in ("true", "false") else int(m.group(2)))
        reason = "the Sui Prover could not prove %s: %s. A failed proof is not a counterexample" % (func, self.message(said))
        inputs = {p: values.get(p) for p, _ in target["params"]}
        if None in inputs.values():
            return no(reason)
        from .. import testing
        real = testing.confirm(text, "move", func, spec, inputs)
        if real is None:
            return no("%s; the values it printed (%s) did not make the real function fail, or it could not be run here" % (
                reason, ", ".join("%s = %s" % kv for kv in inputs.items())[:200]))
        return {"status": "potential_counterexample", "reason": "values from the Sui Prover's model", "failures": [{
            "status": "potential_counterexample", "what": self.message(said), "line": None, "inputs": inputs,
            "reason": "values from the Sui Prover's model, on which the real function failed in the Move VM of the aptos program"}]}


BACKEND = SuiProver()
