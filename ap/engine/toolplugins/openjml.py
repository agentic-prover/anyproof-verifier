"""OpenJML: deductive verification (extended static checking with an SMT solver) of one static
Java method against its written contract.

What is sent. The user's file, unchanged except that (a) a JML specification case
`normal_behavior requires ...; ensures ...;` is put in front of the target method, each clause
translated from the written one, and (b) an `// invariant:` comment directly above a loop of the
target becomes `//@ loop_invariant ...;`. An invariant is a hint only: OpenJML checks it on entry
and after every iteration before it uses it, so a wrong one can lose a proof and cannot make one.

Settled by experiment with OpenJML 21.0.30 (the probes are in tests/test_tool_openjml.py):

- Arithmetic. `--code-math=java`: executable code has Java's wrapping arithmetic. `--spec-math=bigint`:
  the clauses are over mathematical integers, as AnyProof's clause language is. (The default,
  code-math=safe, reports every possible overflow as a warning; AnyProof does not count a wrap as a
  failure by itself, only what the contract then says.) `ensures result > x` for `x + 1` is refused.
- Every integer term of a clause is cast to `\\bigint` (`exact`): --spec-math=bigint alone does not do it.
- Loops. A loop without an invariant is not unrolled: everything it can change is unknown after
  it, so a "no warnings" result with such a loop is still a proof, and nothing is bounded.
- Calls. A method without a specification is assumed to change anything, return anything and
  throw anything. This adapter still refuses a target that calls anything but itself and
  Math.abs/min/max (int, long): a proof resting on OpenJML's library specifications is not claimed.
- Exceptions. AnyProof counts a thrown exception as a failure, a lightweight JML contract does
  not; hence `normal_behavior`. Division by zero, a bad index, a null dereference, a negative
  array size, a bad cast and a failing `assert` are reported by OpenJML. `throw new Error()` is NOT
  reported even under normal_behavior, so a target with a `throw` of anything but a known
  java.lang exception is refused.
- A contract nobody can meet "verifies"; `--check-feasibility=precondition,exit` finds that, and
  it is reported as inconclusive.
- Files that already contain JML (`//@`, `/*@`, org.jmlspecs), e.g. `//@ assume`, are refused:
  OpenJML would trust what they say.

What a proof covers: every input that meets the requires clauses, with array parameters that are
not null (possibly the same array twice). It is partial correctness: termination is not proved.

A reported violation is a possible counterexample with the parameter values of OpenJML's model
when all parameters are scalars. When the target has a loop or calls itself, a warning may only
mean that the invariant or the contract is too weak for a modular proof: that is inconclusive.
"""
import ast
import os
import re
import signal
import subprocess
import tempfile
import time

from .. import procs, backends, langtest

SCALARS = {"int": ("int", 32), "long": ("int", 64), "short": ("int", 16), "byte": ("int", 8), "boolean": ("bool", 1)}
CALLS_OK = {"Math.abs", "Math.max", "Math.min"}
THROWS_OK = {"Exception", "RuntimeException", "IllegalArgumentException", "IllegalStateException",
             "ArithmeticException", "UnsupportedOperationException", "IndexOutOfBoundsException",
             "ArrayIndexOutOfBoundsException", "NullPointerException", "NegativeArraySizeException",
             "ClassCastException", "NumberFormatException"}
WORDS = {"if", "while", "for", "switch", "return", "catch", "synchronized", "assert", "throw", "else", "do",
         "case", "try", "new"}
JAVA_WORDS = WORDS | {"int", "long", "short", "byte", "boolean", "char", "float", "double", "void", "class",
                      "static", "final", "public", "private", "protected", "this", "super", "null", "true",
                      "false", "break", "continue", "default", "instanceof", "var", "result"}
KINDS = {"PossiblyDivideByZero": "division by zero", "PossiblyNegativeIndex": "array index below zero",
         "PossiblyTooLargeIndex": "array index beyond the end", "PossiblyNullDeReference": "null dereference",
         "PossiblyNegativeSize": "array created with a negative size", "PossiblyBadCast": "a cast that can fail",
         "PossiblyBadArrayAssignment": "an array store of the wrong type", "Assert": "an assert statement fails",
         "ExceptionalPostcondition": "an exception is thrown", "PossiblyNullUnbox": "null unboxed",
         "PossiblyNullValue": "null where a value is needed"}
SECONDS = 20         # per solver query; a method's whole proof gets three times this


class Refuse(Exception):
    pass


def strip(code):
    """Java text with comments removed and the contents of string and char literals blanked."""
    out, i, n = [], 0, len(code)
    while i < n:
        c = code[i]
        if code.startswith("//", i):
            j = code.find("\n", i)
            i = n if j < 0 else j
        elif code.startswith("/*", i):
            j = code.find("*/", i + 2)
            out.append(" ")
            i = n if j < 0 else j + 2
        elif c in "\"'":
            j = i + 1
            while j < n and code[j] != c:
                j += 2 if code[j] == "\\" else 1
            out.append(c + c)
            i = j + 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def exact(term, kind, old=False):
    """The term as a mathematical integer. Without the cast OpenJML computes a clause term over int variables that is compared
    with a long as Java does, with a wrap, whatever --spec-math says: `long f(int v) { return -v; }` "proved" result == -v."""
    if old:
        term = r"\old(%s)" % term          # the cast goes outside: OpenJML loses the proof otherwise
    return r"((\bigint)%s)" % term if kind == "int" else term


class Jml:
    """Prints a clause of the contract language as a JML expression of exactly the same meaning under
    --spec-math=bigint, or raises Refuse. Kinds: "int", "bool", ("arr", element kind)."""

    def __init__(self, params, ret, loose=False):
        self.params, self.ret, self.loose = params, ret, loose     # loose: an invariant, names are locals

    def clause(self, text):
        m = re.match(r"^\s*separate\(\s*([A-Za-z_]\w*(?:\s*,\s*[A-Za-z_]\w*)+)\s*\)\s*$", text)
        if m and not self.loose:
            names = [x.strip() for x in m.group(1).split(",")]
            if any(not isinstance(self.params.get(x), tuple) for x in names) or len(set(names)) != len(names):
                raise Refuse("separate() of something that is not an array parameter")
            return "(%s)" % " && ".join("%s != %s" % (a, b) for i, a in enumerate(names) for b in names[i + 1:])
        try:
            tree = langtest.clause_tree(text)
        except langtest.Unreadable as e:
            raise Refuse(str(e))
        t, k = self.go(tree, {}, False)
        if k not in ("bool", "any"):
            raise Refuse("the clause is not a condition")
        return t

    def want(self, n, kind, bound, old):
        t, k = self.go(n, bound, old)
        if k != kind and k != "any":
            raise Refuse("expected %s: %s" % (kind, ast.unparse(n)[:40]))
        return t

    def divisor(self, n):
        v = n.operand if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub) else n
        if not (isinstance(v, ast.Constant) and type(v.value) is int and v.value != 0):
            raise Refuse("division by something that is not a non-zero literal")
        return -v.value if v is not n else v.value

    def number(self, v):
        if not -2 ** 63 <= v < 2 ** 63:
            raise Refuse("an integer literal wider than 64 bits")
        if v == -2 ** 63:
            return r"((\bigint)(-9223372036854775807L - 1))"
        return r"((\bigint)%dL)" % v if v >= 0 else r"(-((\bigint)%dL))" % -v

    def fdiv(self, a, d):
        # floor division from JML's truncating one (checked: (0 - 7) / 2 == -3 and (0 - 7) % 2 == -1)
        ds = self.number(d)
        return "((%s / %s) - ((%s %% %s != 0 && ((%s < 0) != (%s < 0))) ? 1 : 0))" % (a, ds, a, ds, a, ds)

    def go(self, n, bound, old):
        go = lambda x: self.go(x, bound, old)
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return ("true" if n.value else "false"), "bool"
            if type(n.value) is int:
                return self.number(n.value), "int"
            raise Refuse("a constant that is not an integer or a bool")
        if isinstance(n, ast.Name):
            if n.id in bound:
                return bound[n.id]
            if n.id == "result" and not self.loose:
                if self.ret not in ("int", "bool"):
                    raise Refuse("result of a method whose result is not an integer or a bool")
                if old:
                    raise Refuse("old(result)")
                return exact(r"\result", self.ret), self.ret
            if n.id in self.params:
                return exact(n.id, self.params[n.id], old and not isinstance(self.params[n.id], tuple)), self.params[n.id]
            if self.loose and re.fullmatch(r"[A-Za-z_]\w*", n.id) and n.id not in JAVA_WORDS:
                return n.id, "any"
            raise Refuse("the name %s" % n.id)
        if isinstance(n, ast.BoolOp):
            parts = [self.want(v, "bool", bound, old) for v in n.values]
            return "(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join(parts), "bool"
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(!%s)" % self.want(n.operand, "bool", bound, old), "bool"
            if isinstance(n.op, ast.USub):
                if isinstance(n.operand, ast.Constant) and type(n.operand.value) is int:
                    return self.number(-n.operand.value), "int"
                return "(-%s)" % self.want(n.operand, "int", bound, old), "int"
            raise Refuse("an operator")
        if isinstance(n, ast.BinOp):
            if isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
                a, b = self.want(n.left, "int", bound, old), self.want(n.right, "int", bound, old)
                return "(%s %s %s)" % (a, {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(n.op)], b), "int"
            if isinstance(n.op, (ast.FloorDiv, ast.Mod)):
                a, d = self.want(n.left, "int", bound, old), self.divisor(n.right)
                q = self.fdiv(a, d)
                return (q if isinstance(n.op, ast.FloorDiv) else "(%s - %s * %s)" % (a, self.number(d), q)), "int"
            raise Refuse("the operator %s" % type(n.op).__name__)
        if isinstance(n, ast.Compare):
            ops = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
            vals = [go(x) for x in [n.left] + list(n.comparators)]
            parts = []
            for o, (a, ka), (b, kb) in zip(n.ops, vals, vals[1:]):
                if type(o) not in ops or isinstance(ka, tuple) or isinstance(kb, tuple):
                    raise Refuse("a comparison that is not of integers or bools")
                if "any" not in (ka, kb) and (ka != kb or (ka == "bool" and type(o) not in (ast.Eq, ast.NotEq))):
                    raise Refuse("a comparison of different kinds")
                parts.append("(%s %s %s)" % (a, ops[type(o)], b))
            return "(%s)" % " && ".join(parts), "bool"
        if isinstance(n, ast.IfExp):
            c = self.want(n.test, "bool", bound, old)
            (a, ka), (b, kb) = go(n.body), go(n.orelse)
            if ka != kb or isinstance(ka, tuple):
                raise Refuse("branches of different kinds")
            return "(%s ? %s : %s)" % (c, a, b), ka
        if isinstance(n, ast.Subscript):
            a, ka = go(n.value)
            if not isinstance(n.value, ast.Name) or not (isinstance(ka, tuple) or ka == "any"):
                raise Refuse("an index into something that is not an array variable")
            kind = ka[1] if isinstance(ka, tuple) else "any"
            return exact("%s[%s]" % (a, self.want(n.slice, "int", bound, old)), kind, old), kind
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "len" and len(a) == 1 and isinstance(a[0], ast.Name):
                t, k = go(a[0])
                if not isinstance(k, tuple) and k != "any":
                    raise Refuse("len of something that is not an array")
                return exact("%s.length" % t, "int"), "int"
            if f == "old" and len(a) == 1 and not old and not self.loose:
                t, k = self.go(a[0], bound, True)
                if isinstance(k, tuple):
                    raise Refuse("old() of a whole array")
                return t, k
            if f == "implies" and len(a) == 2:
                return "(%s ==> %s)" % (self.want(a[0], "bool", bound, old), self.want(a[1], "bool", bound, old)), "bool"
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                return self.quant(f == "forall", a[0].id, go(a[1]), go(a[2]), a[3], bound, old)
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(
                    a[0].generators) == 1 and not a[0].generators[0].ifs and isinstance(a[0].generators[0].target, ast.Name):
                g = a[0].generators[0]
                it = g.iter
                if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range" \
                        and len(it.args) in (1, 2) and not it.keywords:
                    lo = go(it.args[0]) if len(it.args) == 2 else ("0", "int")
                    return self.quant(f == "all", g.target.id, lo, go(it.args[-1]), a[0].elt, bound, old)
                if isinstance(it, ast.Name):                     # every element of an array
                    arr, k = go(it)
                    if not isinstance(k, tuple):
                        raise Refuse("a quantifier over something that is not an array")
                    i = self.fresh(bound)
                    inner = dict(bound)
                    inner[g.target.id] = (exact("%s[%s]" % (arr, i), k[1], old), k[1])
                    inner["\0" + i] = (i, "int")
                    body = self.want(a[0].elt, "bool", inner, old)
                    return self.bind(f == "all", i, "0", "%s.length" % arr, body), "bool"
                raise Refuse("a quantifier over something that is not a range or an array")
            if f in ("min", "max") and len(a) == 2:
                x, y = self.want(a[0], "int", bound, old), self.want(a[1], "int", bound, old)
                return "((%s %s %s) ? %s : %s)" % (x, "<=" if f == "min" else ">=", y, x, y), "int"
            if f == "abs" and len(a) == 1:
                x = self.want(a[0], "int", bound, old)
                return "((%s < 0) ? (-%s) : %s)" % (x, x, x), "int"
            if f in ("tdiv", "rem") and len(a) == 2:
                x, d = self.want(a[0], "int", bound, old), self.number(self.divisor(a[1]))
                return "(%s %s %s)" % (x, "/" if f == "tdiv" else "%", d), "int"
        raise Refuse("not printed as JML: %s" % ast.unparse(n)[:60])

    def fresh(self, bound):
        k = 0
        while "ap_i%d" % k in self.params or "\0ap_i%d" % k in bound:
            k += 1
        return "ap_i%d" % k

    def bind(self, every, var, lo, hi, body):
        # the bound variable is a mathematical integer: no range of int is silently left out
        return r"(\%s \bigint %s; %s <= %s && %s < %s; %s)" % ("forall" if every else "exists", var, lo, var, var, hi, body)

    def quant(self, every, var, lo, hi, body, bound, old):
        if lo[1] not in ("int", "any") or hi[1] not in ("int", "any"):
            raise Refuse("a quantifier range that is not of integers")
        if var in self.params or var in bound or var in JAVA_WORDS or not re.fullmatch(r"[A-Za-z_]\w*", var) \
                or var.startswith("ap_"):
            raise Refuse("the bound name %s" % var)
        inner = dict(bound)
        inner[var] = (var, "int")
        return self.bind(every, var, lo[0], hi[0], self.want(body, "bool", inner, old)), "bool"


class OpenJml(backends.Backend):
    name, langs, method, adapter = "openjml", ("java",), backends.DEDUCTIVE, True
    trust = ("OpenJML's translation of Java and JML to verification conditions and its SMT solver (Z3); code "
             "arithmetic is Java's (--code-math=java), clauses are over mathematical integers (--spec-math=bigint); "
             "the contract as translated to JML by AnyProof; array parameters are assumed not null; OpenJML's "
             "specifications of Math.abs, Math.min and Math.max when they are called; termination is not proved")
    install = "release from github.com/OpenJML/OpenJML, unpacked under $ANYPROOF_TOOLS/openjml (it brings its own JDK and solvers)"
    OPTIONS = ["--esc", "--code-math=java", "--spec-math=bigint", "--nonnull-by-default",
               "--check-feasibility=precondition,exit", "--esc-max-warnings=1", "--counterexample", "--progress",
               "--timeout=%d" % SECONDS, "--timeout-method=%d" % (3 * SECONDS), "-J-XX:ActiveProcessorCount=2"]

    def tool(self):
        return backends.find_tool("openjml")

    def detect(self):
        exe = self.tool()
        return exe and backends._version([exe, "--version"])

    # --- reading the method ----------------------------------------------------------------
    def target(self, text, func):
        """What is needed of the target method, or Refuse."""
        from .. import api
        clean = strip(text)
        if re.search(r"//@|/\*@|org\.jmlspecs", text):
            raise Refuse("the file already contains JML, which OpenJML would trust")
        if re.search(r"\b(float|double)\b", clean):
            raise Refuse("the file uses floating point")
        funcs = [f for f in api.parse_source(text, "java") if f["name"] == func]
        package, where = backends.java_layout(text)
        at = [(n, line) for (n, line) in where if n == func]
        if len(funcs) != 1 or len(at) != 1:
            raise Refuse("the method is overloaded or was not found")
        f = funcs[0]
        lines = text.split("\n")
        body = strip("\n".join(lines[f["line"] - 1:f.get("end_line", f["line"])]))
        m = re.match(r"^((?:\s*@\w+)*(?:\s*\b(?:public|private|protected|static|final|strictfp|synchronized)\b)*)\s*"
                     r"([\w\[\]]+)\s+%s\s*\(([^()]*)\)\s*(\[\s*\])?\s*(throws\s+[\w.,\s]+)?\{" % re.escape(func), body)
        if not m or m.group(4) or "static" not in m.group(1).split() or "synchronized" in m.group(1).split():
            raise Refuse("not a plain static method")
        params = {}
        for part in filter(None, (p.strip() for p in m.group(3).split(","))):
            pm = re.fullmatch(r"(?:final\s+)?(\w+)\s*(\[\s*\])?\s+(\w+)\s*(\[\s*\])?", part) or \
                re.fullmatch(r"(?:final\s+)?(\w+)\s*(\[\s*\])\s*(\w+)()", part)
            if not pm or pm.group(1) not in SCALARS or (pm.group(2) and pm.group(4)) or pm.group(3) in params:
                raise Refuse("a parameter that is not an integer, a boolean or an array of them: %s" % part)
            name, kind = pm.group(3), SCALARS[pm.group(1)][0]
            if name == "result" or name.startswith("ap_"):
                raise Refuse("a parameter named %s" % name)
            params[name] = ("arr", kind) if pm.group(2) or pm.group(4) else kind
        if list(params) != [n for n, _ in f["params"]]:
            raise Refuse("the parameter list was not read the same way twice")
        ret = "void" if m.group(2) == "void" else SCALARS.get(m.group(2), (None,))[0]
        inside = body[m.end():]
        if "->" in inside or "::" in inside or re.search(r"\b(class|interface|enum|record|try|synchronized|goto)\b", inside):
            raise Refuse("a construct this adapter does not send to OpenJML")
        calls = set(re.findall(r"(?<![\w.])([A-Za-z_][\w.]*)\s*\(", inside)) - WORDS
        news = set(re.findall(r"\bnew\s+([\w.]+)\s*[(<]", inside))
        other = sorted((calls | news) - CALLS_OK - {func} - (THROWS_OK if not news - THROWS_OK else set()))
        if other or re.search(r"\b(class|interface)\s+Math\b", clean):
            raise Refuse("it calls %s: a proof would rest on what OpenJML assumes of that code" % ", ".join(other))
        plain = re.sub(r"\bMath\.(abs|max|min)\s*\(", "(", inside)
        if re.search(r"\.\s*\w+\s*\(|\.\s*<", plain):
            raise Refuse("a call through an object or a class")
        if re.search(r"\b(String|Integer|Long|Short|Byte|Boolean|Character|Object|Number)\b", inside) or \
                '"' in re.sub(r"\bthrow\b[^;]*;", ";", inside):
            raise Refuse("strings or boxed values: their behaviour is OpenJML's library specifications")
        declared = set(re.findall(r"\b(?:class|interface|enum|record)\s+(\w+)", clean))
        for thrown in re.findall(r"\bthrow\b\s*([^;]*);", inside):
            tm = re.match(r"new\s+(?:java\.lang\.)?(\w+)\s*\(", thrown)
            if not tm or tm.group(1) not in THROWS_OK or tm.group(1) in declared:
                raise Refuse("a throw of something that is not a known exception")
        if THROWS_OK & declared:
            raise Refuse("the file declares a class with the name of a java.lang exception")
        vis = next((v for v in ("public", "private", "protected") if v in m.group(1).split()), "")
        top = re.search(r"\bpublic\s+(?:final\s+|abstract\s+|strictfp\s+)*(?:class|interface|enum|record)\s+(\w+)", clean)
        first = re.search(r"\b(?:class|interface|enum|record)\s+(\w+)", clean)
        if not first:
            raise Refuse("no class")
        return {"f": f, "params": params, "ret": ret, "vis": vis, "package": package,
                "file": (top or first).group(1) + ".java", "calls": sorted(calls & CALLS_OK),
                "loops": bool(re.search(r"\b(for|while|do)\b", inside)), "recursive": func in calls}

    def program(self, text, func, spec):
        """(the file as sent, target facts, translated requires, translated ensures, spans of the ensures
        clauses in the inserted line, invariants used), or Refuse."""
        if set(spec) - {"requires", "ensures"}:
            raise Refuse("only requires and ensures clauses are translated")
        t = self.target(text, func)
        printer = Jml(t["params"], t["ret"])
        req = [printer.clause(c) for c in spec.get("requires", [])]
        ens = [printer.clause(c) for c in spec.get("ensures", [])]
        head = "/*@ %snormal_behavior " % (t["vis"] + " " if t["vis"] else "")
        spans = []
        for c in req:
            head += "requires %s; " % c
        for c in ens:
            spans.append((len(head), len(head) + len("ensures %s; " % c)))
            head += "ensures %s; " % c
        head += "*/ "
        lines = text.split("\n")
        f = t["f"]
        # invariants the user wrote above a loop of this method, as hints OpenJML checks itself
        loose, used = Jml(t["params"], t["ret"], loose=True), []
        for i in range(f["line"], f.get("end_line", f["line"])):
            m = re.match(r"^(\s*)//\s*invariant:\s*(.+?)\s*$", lines[i])
            if not m:
                continue
            j = i + 1
            while j < len(lines) and re.match(r"^\s*//\s*invariant:", lines[j]):
                j += 1
            if j >= len(lines) or not re.match(r"^\s*(for|while)\b", lines[j]):
                continue
            try:
                lines[i] = "%s//@ loop_invariant %s;" % (m.group(1), loose.clause(m.group(2)))
                used.append(m.group(2))
            except Refuse:
                pass
        row = lines[f["line"] - 1]
        indent = len(row) - len(row.lstrip())
        lines[f["line"] - 1] = row[:indent] + head + row[indent:]
        spans = [(a + indent, b + indent) for a, b in spans]
        return "\n".join(lines), t, req, ens, spans, used

    # --- running ---------------------------------------------------------------------------
    def run(self, cmd, cwd, seconds):
        """(exit code, output) of OpenJML; the whole process group is ended at the time limit."""
        p = procs.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                             start_new_session=True)
        try:
            out, _ = p.communicate(timeout=seconds)
            return p.returncode, out
        except subprocess.TimeoutExpired:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except OSError:
                pass
            p.communicate()
            raise

    compiles_project = ("java",)        # in_project: the project's other classes are compiled from source and given to it

    def check(self, text, lang, func, spec, options):
        """The file on its own; where OpenJML cannot read it so, with the compiled classes of its project."""
        got = None if options.get("in_project") else self.with_classes(text, func, spec, options, [])
        path = options.get("path")
        if got is not None and "could not analyse" not in got.get("reason", "") or not path or not os.path.isfile(path):
            return got
        if not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        from .. import java_project, java_steady
        try:
            t = self.target(text, func)
            if t["calls"]:      # Math may be a class of the project
                return got
            made = java_project.compiled(path, text)
            m = java_project.methods_at(made, text, func, t["f"]["line"])
            where = java_project.classfile.Path([made.out] + made.others)
            why = java_steady.reason({"": m}, lambda x: True, made, where, text)
        except (Refuse, langtest.Unreadable, SyntaxError, ValueError, KeyError):
            return got
        except java_project.No as e:
            return got or {"status": "inconclusive", "reason": "OpenJML was not asked: %s" % e}
        if why:
            return {"status": "inconclusive", "reason": "OpenJML was not asked: %s" % why}
        return self.with_classes(text, func, spec, options, [made.out] + made.others) or got

    def with_classes(self, text, func, spec, options, classes):
        if not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        try:
            program, t, req, ens, spans, used = self.program(text, func, spec)
        except (Refuse, langtest.Unreadable, KeyError, SyntaxError, ValueError, AttributeError, TypeError,
                RecursionError):
            return None          # never check a different claim from the one written
        exe = self.tool()
        if not exe:
            return None
        started = time.time()
        with tempfile.TemporaryDirectory() as d:
            src = os.path.join(d, *(t["package"].split(".") if t["package"] else []))
            os.makedirs(src, exist_ok=True)
            with open(os.path.join(src, t["file"]), "w", encoding="utf-8") as fh:
                fh.write(program)
            cmd = [exe] + self.OPTIONS + (["-cp", os.pathsep.join(classes)] if classes else []) + ["--method", func, os.path.join(src, t["file"])]
            try:
                code, out = self.run(cmd, d, options.get("timeout", 4 * SECONDS + 30))
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "OpenJML timed out"}
            except OSError as e:
                return {"status": "inconclusive", "reason": "OpenJML could not run: %s" % e}
        res = self.judge(out, code, text, func, spec, t, req, ens, spans)
        res["seconds"] = round(time.time() - started, 1)
        res["translated_contract"] = {"requires": req, "ensures": ens}
        if used:
            res["loop_invariants"] = used
        return res

    def judge(self, out, code, text, func, spec, t, req, ens, spans):
        rows = out.split("\n")
        done = re.findall(r"^Completed proof of (\S+)\((.*)\) with prover (\S+) - (.+?) \[[\d.]+ secs\]\s*$", out, re.M)
        done = [x for x in done if x[0].split(".")[-1] == func]
        errors = [r for r in rows if re.search(r": error: |^error: ", r)]
        if errors or len(done) != 1 or "Operation not performed" in out:
            why = errors[0].split("error: ", 1)[1] if errors else "exit %d" % code
            return {"status": "inconclusive", "reason": "OpenJML could not analyse this method: %s" % why[:160]}
        verdict, prover = done[0][3], done[0][2]
        warned = [(i, m) for i, m in ((i, re.match(r"^.*?:(\d+): verify: (.*)$", r)) for i, r in enumerate(rows)) if m]
        other = [r for r in rows if re.search(r": warning: |^warning: ", r)]
        if verdict == "no warnings" and code == 0 and not warned and not other:
            scope = "every input that meets the requires clauses" if req else "every input"
            notes = ["termination is not proved: the claim is about the calls that return"]
            if any(isinstance(k, tuple) for k in t["params"].values()):
                notes.append("array parameters are taken to be not null; two of them may be the same array")
            if t["recursive"]:
                notes.append("the method calls itself: the proof is by induction on the calls that return; "
                             "running out of stack is not covered")
            if t["calls"]:
                notes.append("uses OpenJML's specifications of %s" % ", ".join(t["calls"]))
            return {"status": "tool_proved", "prover": prover, "notes": notes,
                    "claim": "the contract, translated to JML, and no exception (division by zero, index out of "
                             "bounds, null dereference, failing assert, thrown exception) for %s" % scope,
                    "reason": "OpenJML proved the contract as translated to JML, and that no exception is thrown, "
                              "for %s, with Java's wrapping arithmetic in the code and mathematical integers in "
                              "the clauses (%s)" % (scope, prover)}
        if verdict == "INFEASIBLE" or any("contradictory" in m.group(2) or "no feasible path" in m.group(2)
                                          for _, m in warned):
            if any("contradictory" in m.group(2) for _, m in warned):
                return {"status": "inconclusive", "reason": "OpenJML found no input that meets the requires clauses"}
            return {"status": "inconclusive", "reason": "OpenJML found no input that meets the requires clauses "
                                                        "and returns"}
        fails = []
        for i, m in warned:
            k = re.match(r"The prover cannot establish an assertion \((\w+)(?:: [^)]*)?\) in method", m.group(2))
            if k:
                fails.append((i, int(m.group(1)), k.group(1), m.group(2)))
        if verdict != "with warnings" or not fails or other:
            msg = (warned[0][1].group(2) if warned else other[0] if other else verdict)
            return {"status": "inconclusive", "reason": "OpenJML did not finish a proof of this method: %s" % msg[:160]}
        undefined = [x for x in fails if x[2].startswith("Undefined")]
        if undefined:
            return {"status": "inconclusive", "reason": "OpenJML cannot show that a clause of the contract is defined "
                    "for every input (%s)" % undefined[0][2]}
        if t["loops"] or t["recursive"]:
            return {"status": "inconclusive", "reason":
                    "OpenJML could not prove the contract (%s at line %d). The method has a loop or calls itself: "
                    "OpenJML reasons about a loop only through its invariant and about a call only through the "
                    "contract, so this is not a counterexample" % (fails[0][2], fails[0][1])}
        inputs = self.inputs(out, t["params"])
        scope = "inputs that meet the requires clauses" if req else "any input"
        failures, last = [], len(text.split("\n"))
        for i, line, kind, msg in fails[:12]:
            what = KINDS.get(kind, kind)
            if kind == "Postcondition":
                what, k = "an ensures clause is violated", self.which(rows, i, spans)
                if k is not None:
                    what = "ensures clause violated: " + spec["ensures"][k]
                line = None
            failures.append({"status": "potential_counterexample", "what": what,
                             "line": line if line and line <= last else None, "inputs": inputs,
                             "reason": "reported by OpenJML for %s; not replayed by AnyProof" % scope})
        return {"status": "potential_counterexample", "failures": failures, "reason": ""}

    @staticmethod
    def which(rows, i, spans):
        """The ensures clause the 'Associated declaration' caret after row i points at."""
        for j in range(i + 1, min(i + 8, len(rows) - 1)):
            if "verify: Associated declaration" in rows[j]:
                for r in rows[j + 1:j + 4]:
                    if r.strip() == "^":
                        col = len(r) - 1
                        hit = [k for k, (a, b) in enumerate(spans) if a <= col < b]
                        return hit[0] if len(hit) == 1 else None
                return None
        return None

    @staticmethod
    def inputs(out, params):
        """The parameter values of OpenJML's counterexample, or None (arrays are not read)."""
        at = out.find("\nCOUNTEREXAMPLE")
        if at < 0 or any(isinstance(k, tuple) for k in params.values()):
            return None
        block, res = out[at:], {}
        for name, kind in params.items():
            # <name>_<position of its declaration, twice>___<n>; position 0 is not the parameter
            hits = [v for pos, v in re.findall(r"^%s_(\d+)_\1___\d+ = (.+?)\s*$" % re.escape(name), block, re.M)
                    if pos != "0"]
            if len(hits) != 1:
                return None
            v = hits[0]
            if kind == "bool":
                if v not in ("true", "false"):
                    return None
                res[name] = v == "true"
            else:
                m = re.fullmatch(r"\(- (\d+)\)|(\d+)", v)
                if not m:
                    return None
                res[name] = -int(m.group(1)) if m.group(1) else int(m.group(2))
        return res


BACKEND = OpenJml()
