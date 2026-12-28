"""Dafny: the declaration reader and the exact printing of contract clauses. No test runner.

Dafny differs from the other languages here: the contract is part of the language. A `method` or
`function` carries its own `requires`, `ensures`, `decreases` (and its loops their `invariant`)
clauses, and the Dafny verifier proves them (toolplugins/dafny.py). AnyProof does not run Dafny
code, so `harness` declines and the test core reports "not tested".

What the reader returns (`functions`). One entry per `method`, `function` and `predicate` (with
the modifiers ghost, static, opaque) that is declared at the top level, in a `module` (nested
modules too), or in a `class` when it is `static`. The name is Dafny's own qualified name
(`Abs`, `M.Dbl`, `M.C.Inc`), which is also the name the verifier reports. Lemmas, constructors,
instance members and members of traits and datatypes are not entries; they are still read as
declarations (`declarations`), because a proof may rest on them.

How declarations are found. Comments, strings and character literals are blanked. Inside one
container a declaration starts at a declaration keyword that is outside every bracket and ends
where the next one starts; a `module`, `class`, `trait` (and the member block of a datatype or
newtype) is read again inside its braces. The body of a method or function is the last brace
group of its text, unless that group is an operand of the last clause (`ensures s == {}`): then
there is no body.

Where the contract comes from. Dafny's native clauses are the contract. AnyProof comment clauses
above the declaration (`// requires: n > 0`, `// ensures: result >= 0`) are accepted too: they
are printed as native clauses (`Dafny.contract`) and ADDED to the declaration's own, on the line
of the body's opening brace, so no line of the file moves. How a clause is printed:
  - integers: the clause language is about mathematical integers and so are Dafny's `int` and
    `nat`. Only parameters of the types int, nat, bool, seq<int|nat|bool> and array<int|nat|bool>
    can be named in a clause; a clause that names another one is not printed (newtypes, bv, real,
    char and string have their own arithmetic);
  - `result` is the single named out-parameter of a method, and `F(a, b)` for a function `F`;
  - `forall(k, lo, hi, c)` and `all(c for k in range(lo, hi))` are `forall k: int :: lo <= k < hi
    ==> c`; `exists`/`any` are `exists k: int :: lo <= k < hi && c`; `all(c for x in a)` is
    `forall x :: x in a ==> c`;
  - `len(a)` is `|a|` for a seq and `a.Length` for an array; equality of arrays is equality of
    their contents (`a[..] == b[..]`), as in the clause language, not of the references;
  - `old(e)` is Dafny's `old(e)` in an ensures clause of a method (an array under `old` is its
    old contents, `old(a[..])`); in a function, which cannot change anything, it is `e`; in a
    requires clause it is not printed;
  - `//` and `%` (floor): Dafny's `/` and `%` are Euclidean, which is the floor for a positive
    divisor. `a // b` is printed as `if b > 0 then a / b else (-a) / (-b)` and `a % b` as
    `if b > 0 then a % b else -((-a) % (-b))`, which are the floor quotient and remainder for
    every b other than 0; for b == 0 Dafny reports the division, so nothing is proved. `tdiv`
    and `rem` are printed from the same Euclidean division of the absolute values;
  - `and`, `or`, `==>` and conditional expressions evaluate their operands lazily in both.
An index out of range in a clause is an error of the clause for Dafny (never a silent value).
"""
import ast
import re

from .. import langtest
from ..langtest import Unreadable

QUIET = re.compile(r'//[^\n]*|/\*.*?\*/|@"(?:[^"]|"")*"|"(?:\\.|[^"\\\n])*"|(?<![\w\'?])\'(?:\\[^\n]{1,7}?|[^\\\'\n])\'', re.S)
IDENT = r"[A-Za-z_?'][\w?']*"
MODS = r"(?:(?:ghost|static|opaque|abstract|least|greatest|twostate|inductive|replaceable)\s+)*"
KEYS = ("method|function|predicate|copredicate|lemma|colemma|constructor|iterator|const|var|type|newtype|datatype|"
        "codatatype|class|trait|module|import|export|include")
TOKEN = re.compile(r"[(\[{]|[)\]}]|(?<![\w?'.])(%s)(%s)(?![\w?'])" % (MODS, KEYS))
CALLABLE = ("method", "function", "predicate", "copredicate", "lemma", "colemma", "constructor", "iterator")
CONTAINER = ("module", "class", "trait")
MEMBERS = ("datatype", "codatatype", "newtype", "type")
SPEC = ("requires", "ensures", "reads", "modifies", "decreases", "invariant")
# a brace after one of these opens an expression (a set display), not a body
OPERAND = re.compile(r"(?:\b(?:in|then|else|if|requires|ensures|reads|modifies|invariant|returns|var|by)|"
                     r"[=!<>+\-/%&|(\[{,:]|==>|<==|\b(?:requires|ensures|invariant)\s*\*|(?<!decreases)(?<!reads)"
                     r"(?<!modifies)\s\*)\s*$")
SCALAR = {"int": "int", "nat": "int", "bool": "bool"}


def blank(text):
    """The text with comments, strings and character literals replaced by spaces; offsets kept."""
    return QUIET.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), text)


def closing(text, at, hi=None):
    """The offset after the bracket that closes the one at `at`, or -1."""
    depth = 0
    for k in range(at, len(text) if hi is None else hi):
        c = text[k]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                return k + 1
    return -1


def pieces(text):
    """The parts of a parameter list, split at commas outside brackets and type arguments."""
    out, depth, start = [], 0, 0
    for k, c in enumerate(text):
        if c in "([{<":
            depth += 1
        elif c in ")]}" or (c == ">" and text[k - 1:k] not in ("-", "~", "=")):
            depth -= 1
        elif c == "," and depth == 0:
            out.append(text[start:k])
            start = k + 1
    out.append(text[start:])
    return [" ".join(p.split()) for p in out if p.strip()]


def fields(text):
    """[(name, type text or None)] of a parameter or out-parameter list."""
    out = []
    for piece in pieces(text):
        piece = re.sub(r"^(?:(?:ghost|nameonly|older|new)\s+)+", "", piece)
        m = re.match(r"(%s)\s*:\s*(.+)$" % IDENT, piece, re.S)
        if not m:
            out.append((piece.split(":")[0].strip() or "_", None))
        elif ":=" in m.group(2):
            out.append((m.group(1), None))        # a default value: not a plain parameter
        else:
            out.append((m.group(1), " ".join(m.group(2).split())))
    return out


def groups(quiet, lo, hi):
    """[(open, after close)] of the brace groups of quiet[lo:hi] that are outside every bracket."""
    out, k = [], lo
    while k < hi:
        c = quiet[k]
        if c in "([{":
            end = closing(quiet, k, hi)
            if end < 0:
                raise Unreadable("a bracket that is not closed at line %d" % (quiet.count("\n", 0, k) + 1))
            if c == "{":
                out.append((k, end))
            k = end
        else:
            k += 1
    return out


def declarations(text):
    """Every declaration of the file, containers and what is inside them:
    [{"kind", "name", "qual", "start", "end", "line", "mods", "chain": [(kind, name)], ...}].
    A method, function, predicate, lemma, constructor or iterator also has "params", "outs"
    (a method's out-parameters), "ret" (a function's result type), "head" (where its clauses start),
    "body": (open, after close) or None, and "insert" (where a clause can be added)."""
    quiet = blank(text)
    out = []
    scan(quiet, 0, len(quiet), [], out)
    return out


def scan(quiet, lo, hi, chain, out):
    depth, starts = 0, []
    for m in TOKEN.finditer(quiet, lo, hi):
        t = m.group(0)
        if t in ("(", "[", "{"):
            depth += 1
        elif t in (")", "]", "}"):
            depth -= 1
            if depth < 0:
                raise Unreadable("a bracket that is not opened at line %d" % (quiet.count("\n", 0, m.start()) + 1))
        elif depth == 0:
            if m.group(2) == "method":
                if re.search(r"\bby\s*$", quiet[max(lo, m.start() - 16):m.start()]):
                    continue                  # function ... { } by method { }
                if starts and starts[-1].group(2) in ("function", "predicate") and not quiet[
                        starts[-1].end():m.start()].strip():
                    continue                  # the old spelling `function method`
            starts.append(m)
    for i, m in enumerate(starts):
        start = m.start()
        end = starts[i + 1].start() if i + 1 < len(starts) else hi
        end = start + len(quiet[start:end].rstrip())
        kind, mods = m.group(2), m.group(1).split()
        k = m.end()
        if kind in ("function", "predicate"):
            k += len(re.match(r"\s*(?:method\b)?", quiet[k:end]).group(0))
        # attributes, then the name
        while True:
            k += len(quiet[k:end]) - len(quiet[k:end].lstrip())
            if quiet[k:k + 2] == "{:":
                k = closing(quiet, k, end)
                if k < 0:
                    raise Unreadable("an attribute that is not closed")
                continue
            break
        if kind == "import":
            k += len(re.match(r"(?:opened\b)?\s*", quiet[k:end]).group(0))
        nm = re.match(IDENT, quiet[k:end])
        name = nm.group(0) if nm else None
        if kind == "constructor" and name is None:
            name = "_ctor"
        k += len(name) if nm else 0
        d = {"kind": kind, "name": name, "start": start, "end": end, "mods": mods, "chain": list(chain),
             "line": quiet.count("\n", 0, start) + 1,
             "qual": ".".join([n for _, n in chain if n] + [name or "?"])}
        out.append(d)
        if kind in CALLABLE:
            signature(quiet, d, k)
        elif kind in CONTAINER or kind in MEMBERS:
            held = groups(quiet, k, end)
            if kind in CONTAINER:
                held = held[:1]
            elif held and held[-1][1] == end and not OPERAND.search(quiet[k:held[-1][0]]):
                held = held[-1:]
            else:
                held = []
            for a, b in held:
                scan(quiet, a + 1, b - 1, chain + [(kind, name)], out)
    return out


def signature(quiet, d, k):
    end = d["end"]
    k += len(quiet[k:end]) - len(quiet[k:end].lstrip())
    if quiet[k:k + 1] == "<":                 # type parameters
        depth = 0
        while k < end:
            depth += quiet[k] == "<"
            depth -= quiet[k] == ">"
            k += 1
            if depth == 0:
                break
    k += len(quiet[k:end]) - len(quiet[k:end].lstrip())
    d.update(params=None, outs=[], ret=None)
    if quiet[k:k + 1] == "(":
        close = closing(quiet, k, end)
        if close < 0:
            raise Unreadable("the parameter list of %s is not closed" % d["name"])
        d["params"] = fields(quiet[k + 1:close - 1])
        k = close
    rest = quiet[k:end]
    r = re.match(r"\s*returns\s*\(", rest)
    c = re.match(r"\s*:(?!=)", rest)
    if r:
        close = closing(quiet, k + r.end() - 1, end)
        if close < 0:
            raise Unreadable("the out-parameters of %s are not closed" % d["name"])
        d["outs"] = fields(quiet[k + r.end():close - 1])
        k = close
    elif c and d["kind"] in ("function", "predicate"):
        k += c.end()
        stop = re.search(r"\b(?:%s)\b|\{" % "|".join(SPEC), quiet[k:end])
        t = quiet[k:k + stop.start()] if stop else quiet[k:end]
        named = re.match(r"\s*\(\s*(%s)\s*:(.*)\)\s*$" % IDENT, t, re.S)
        d["ret"] = " ".join((named.group(2) if named else t).split()) or None
        d["ret_name"] = named.group(1) if named else None
        k += len(t)
    if d["kind"] in ("predicate", "copredicate"):
        d["ret"] = "bool"
    d["head"] = k
    held = groups(quiet, k, end)
    body = None
    if held and held[-1][1] == end and quiet[held[-1][0]:held[-1][0] + 2] != "{:" \
            and not OPERAND.search(quiet[k:held[-1][0]]):
        body = held[-1]
        if len(held) > 1 and re.search(r"\bby\s+method\s*$", quiet[k:body[0]]):
            body = held[-2]
    d["body"] = body
    d["insert"] = body[0] if body else None
    d["end_all"] = end


def clauses(text, quiet, d):
    """The native clauses of a method or function as written: {"requires": [...], "ensures": [...],
    "decreases": [...], ...}, read from between the signature and the body."""
    a, b = d.get("head"), (d["body"][0] if d.get("body") else d["end"])
    if a is None:
        return {}
    out, depth, marks = {}, 0, []
    for m in re.finditer(r"[(\[{]|[)\]}]|\b(?:%s)\b" % "|".join(SPEC), quiet[a:b]):
        t = m.group(0)
        if t in "([{":
            depth += 1
        elif t in ")]}":
            depth -= 1
        elif depth == 0:
            marks.append(m)
    for i, m in enumerate(marks):
        stop = marks[i + 1].start() if i + 1 < len(marks) else b - a
        out.setdefault(m.group(0), []).append(" ".join(text[a + m.end():a + stop].split()))
    return out


def entry(d):
    """Whether a declaration is one AnyProof lists: a method, function or predicate that can be
    named from outside without an object."""
    if d["kind"] not in ("method", "function", "predicate") or not d["name"] or d.get("params") is None:
        return False
    if set(d["mods"]) - {"ghost", "static", "opaque"}:
        return False
    kinds = [k for k, _ in d["chain"]]
    if any(k not in ("module", "class") for k in kinds) or "class" in kinds[:-1]:
        return False
    return "static" in d["mods"] if kinds and kinds[-1] == "class" else True


class Dafny(langtest.Language):
    name = "dafny"
    suffixes = (".dfy",)
    needs = ()
    runs = False            # the reader serves the proof tools; there is no test runner
    file = "unit.dfy"

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        out = []
        for d in declarations(text):
            if not entry(d):
                continue
            outs = d["outs"]
            ret = d["ret"] if d["kind"] != "method" else (outs[0][1] if len(outs) == 1 else None)
            out.append({"name": d["qual"], "line": d["line"], "params": list(d["params"]), "ret": ret, "dafny": d})
        return out

    def kind(self, t):
        t = "".join((t or "").split())
        if t in SCALAR:
            return SCALAR[t]
        m = re.fullmatch(r"(?:seq|array)<(\w+)>", t)
        return "list:" + SCALAR[m.group(1)] if m and m.group(1) in SCALAR else None

    # --- the harness of the test core: there is none -------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        raise Unreadable("AnyProof has no test runner for Dafny (Dafny code is not run here); the method "
                         "dafny proves the declaration's own clauses")

    def command(self, path, work):
        raise Unreadable("AnyProof has no test runner for Dafny")

    # --- printing a clause exactly -------------------------------------------------------
    @staticmethod
    def vtype(t):
        """The clause type of a declared type: int, bool, seq:int, array:bool, ... or None."""
        t = "".join((t or "").split())
        if t in SCALAR:
            return SCALAR[t]
        m = re.fullmatch(r"(seq|array)<(\w+)>", t)
        return "%s:%s" % (m.group(1), SCALAR[m.group(2)]) if m and m.group(2) in SCALAR else None

    def contract(self, d, spec):
        """(requires, ensures): the comment clauses of `spec` as Dafny expressions for the
        declaration `d`. Unreadable when one cannot be stated exactly."""
        types = {}
        for p, t in d["params"]:
            types[p] = self.vtype(t)
        result = None
        if d["kind"] == "method":
            if len(d["outs"]) == 1 and d["outs"][0][0] not in types:
                result = (d["outs"][0][0], self.vtype(d["outs"][0][1]))
            two = True
        else:
            result = ("%s(%s)" % (d["name"], ", ".join(p for p, _ in d["params"])), self.vtype(d["ret"]))
            two = False
        if "result" in types:
            result = None
        env = {"types": types, "result": None, "old": None}
        req = [self.truth(langtest.clause_tree(c), env, {}) for c in spec.get("requires", [])]
        env = {"types": types, "result": result, "old": two}
        ens = [self.truth(langtest.clause_tree(c), env, {}) for c in spec.get("ensures", [])]
        return req, ens

    def truth(self, n, env, bound):
        code, t = self.pr(n, env, bound)
        if t != "bool":
            raise Unreadable("a number where a condition is needed")
        return code

    def number(self, n, env, bound):
        code, t = self.pr(n, env, bound)
        if t != "int":
            raise Unreadable("a value that is not an integer where a number is needed")
        return code

    @staticmethod
    def as_seq(x):
        code, t = x
        return ("%s[..]" % code, "seq:" + t[6:]) if t.startswith("array:") else x

    def pr(self, n, env, bound):
        """(code, type): type is int, bool, seq:<int|bool> or array:<int|bool>."""
        go = lambda x: self.pr(x, env, bound)
        num = lambda x: self.number(x, env, bound)
        truth = lambda x: self.truth(x, env, bound)
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return ("true" if n.value else "false", "bool")
            if type(n.value) is int:
                return (str(n.value) if n.value >= 0 else "(%d)" % n.value, "int")
            raise Unreadable("a constant that is not an integer or a truth value")
        if isinstance(n, ast.Name):
            if n.id in bound:
                return (n.id, bound[n.id])
            if n.id == "result":
                if not env["result"] or env["result"][1] is None:
                    raise Unreadable("result, for a declaration without one result of a supported type")
                return env["result"]
            if env["types"].get(n.id):
                return (n.id, env["types"][n.id])
            raise Unreadable("the name %s (not a parameter of a supported type)" % n.id)
        if isinstance(n, ast.BoolOp):
            return ("(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join(truth(v) for v in n.values), "bool")
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return ("(!%s)" % truth(n.operand), "bool")
            if isinstance(n.op, ast.USub):
                return ("(-%s)" % num(n.operand), "int")
        if isinstance(n, ast.BinOp):
            if isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
                return ("(%s %s %s)" % (num(n.left), {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(n.op)],
                                        num(n.right)), "int")
            if isinstance(n.op, (ast.FloorDiv, ast.Mod)):
                return (self.divide("fdiv" if isinstance(n.op, ast.FloorDiv) else "fmod", num(n.left), num(n.right),
                                    n.right), "int")
        if isinstance(n, ast.Compare):
            terms = [go(x) for x in [n.left] + n.comparators]
            parts = []
            for i, op in enumerate(n.ops):
                a, b = terms[i], terms[i + 1]
                if isinstance(op, (ast.Eq, ast.NotEq)):
                    a, b = self.as_seq(a), self.as_seq(b)
                    if a[1] != b[1]:
                        raise Unreadable("a comparison of values of different types")
                    parts.append("(%s %s %s)" % (a[0], "!=" if isinstance(op, ast.NotEq) else "==", b[0]))
                elif type(op) in (ast.Lt, ast.LtE, ast.Gt, ast.GtE):
                    if a[1] != "int" or b[1] != "int":
                        raise Unreadable("an order comparison of values that are not integers")
                    parts.append("(%s %s %s)" % (a[0], {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}[
                        type(op)], b[0]))
                elif isinstance(op, (ast.In, ast.NotIn)):
                    b = self.as_seq(b)
                    if not b[1].startswith("seq:") or b[1][4:] != a[1]:
                        raise Unreadable("a membership test that is not of an element in a sequence")
                    parts.append("(%s %s %s)" % (a[0], "!in" if isinstance(op, ast.NotIn) else "in", b[0]))
                else:
                    raise Unreadable("the comparison %s" % type(op).__name__)
            return ("(%s)" % " && ".join(parts), "bool")
        if isinstance(n, ast.Subscript) and not isinstance(n.slice, ast.Slice):
            code, t = go(n.value)
            if ":" not in t:
                raise Unreadable("an index into a value that is not a sequence")
            return ("%s[%s]" % (code, num(n.slice)), t.split(":")[1])
        if isinstance(n, ast.IfExp):
            a, b = self.as_seq(go(n.body)), self.as_seq(go(n.orelse))
            if a[1] != b[1]:
                raise Unreadable("a conditional expression with values of different types")
            return ("(if %s then %s else %s)" % (truth(n.test), a[0], b[0]), a[1])
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "len" and len(a) == 1:
                code, t = go(a[0])
                if t.startswith("seq:"):
                    return ("|%s|" % code, "int")
                if t.startswith("array:"):
                    return ("%s.Length" % code, "int")
                raise Unreadable("the length of a value that is not a sequence")
            if f == "old" and len(a) == 1:
                if env["old"] is None:
                    raise Unreadable("old in a requires clause")
                code, t = self.as_seq(go(a[0]))
                return (("old(%s)" % code) if env["old"] else code, t)
            if f == "implies" and len(a) == 2:
                return ("(%s ==> %s)" % (truth(a[0]), truth(a[1])), "bool")
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                return (self.ranged(a[0].id, num(a[1]), num(a[2]), a[3], f == "forall", env, bound), "bool")
            if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(
                    a[0].generators) == 1 and not a[0].generators[0].ifs and isinstance(
                    a[0].generators[0].target, ast.Name):
                g = a[0].generators[0]
                it = g.iter
                if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range" \
                        and len(it.args) in (1, 2) and not it.keywords:
                    lo = num(it.args[0]) if len(it.args) == 2 else "0"
                    return (self.ranged(g.target.id, lo, num(it.args[-1]), a[0].elt, f == "all", env, bound), "bool")
                xs, t = self.as_seq(go(it))
                if not t.startswith("seq:"):
                    raise Unreadable("a quantifier over a value that is not a sequence")
                self.fresh(g.target.id, env)
                body = self.truth(a[0].elt, env, dict(bound, **{g.target.id: t[4:]}))
                return ("(%s %s :: %s in %s %s %s)" % ("forall" if f == "all" else "exists", g.target.id, g.target.id,
                                                       xs, "==>" if f == "all" else "&&", body), "bool")
            if f == "abs" and len(a) == 1:
                x = num(a[0])
                return ("(if %s < 0 then -%s else %s)" % (x, x, x), "int")
            if f in ("min", "max") and len(a) >= 2:
                xs = [num(x) for x in a]
                code = xs[0]
                for x in xs[1:]:
                    code = "(if %s %s %s then %s else %s)" % (code, "<=" if f == "min" else ">=", x, code, x)
                return (code, "int")
            if f in ("tdiv", "rem") and len(a) == 2:
                return (self.divide(f, num(a[0]), num(a[1]), a[1]), "int")
        raise Unreadable("the form %s" % type(n).__name__)

    @staticmethod
    def fresh(var, env):
        if var == "result" or not re.fullmatch(r"[A-Za-z_]\w*", var):
            raise Unreadable("the bound name %s" % var)

    def ranged(self, var, lo, hi, body, every, env, bound):
        self.fresh(var, env)
        inner = self.truth(body, env, dict(bound, **{var: "int"}))
        return "(%s %s: int :: %s <= %s < %s %s %s)" % ("forall" if every else "exists", var, lo, var, hi,
                                                        "==>" if every else "&&", inner)

    @staticmethod
    def divide(op, a, b, divisor):
        """Floor and truncating division from Dafny's Euclidean `/` and `%`. Exact for every
        divisor other than 0; for 0 the printed expression divides by 0, which Dafny reports."""
        positive = isinstance(divisor, ast.Constant) and type(divisor.value) is int and divisor.value > 0
        if op == "fdiv":
            return "(%s / %s)" % (a, b) if positive else "(if %s > 0 then %s / %s else (-%s) / (-%s))" % (b, a, b, a, b)
        if op == "fmod":
            return "(%s %% %s)" % (a, b) if positive else "(if %s > 0 then %s %% %s else -((-%s) %% (-%s)))" % (
                b, a, b, a, b)
        mag = lambda x: "(if %s < 0 then -%s else %s)" % (x, x, x)
        quot = "(if (%s >= 0) == (%s > 0) then %s / %s else -(%s / %s))" % (a, b, mag(a), mag(b), mag(a), mag(b))
        return quot if op == "tdiv" else "(%s - %s * %s)" % (a, b, quot)


LANGUAGE = Dafny()
