"""Stainless: deductive verification of one Scala function against its written contract.

The plug-in writes a new file for Stainless. It holds the function asked about and the functions
of the file that it may call (every function of the file whose name occurs in its text, and so
on), each copied byte for byte. Nothing else of the file is carried over: no import, no `val`,
no class. The only text added is

    def f(x: Int): Int = { require(R1 && R2);
    <the body, unchanged>
    }.ensuring(apRes => E1 && E2)

around the body of the function asked about, and the same around a called function that has a
contract written above it (its requires clauses are then checked at every call and its ensures
clauses are proved in the same run, not assumed). No `import stainless.lang.*` is added: it would
give `Option`, `Some`, `Map` and other names of the user's code another meaning. `require` and
`ensuring` are the ones of scala.Predef, which Stainless reads as the contract.

What was settled by experiment with Stainless 0.11.6 (solver: its bundled Z3 through SMT-LIB):

* Integers. `Int` and `Long` are 32- and 64-bit bitvectors. With --strict-arithmetic (the default,
  and stated on the command line) `x + 1` without a bound on `x` is rejected with the input
  2147483647, and so are a negation of the least value, a division of it by -1, a narrowing
  `toInt` that loses bits and a shift by 32 or more. The last matters: Stainless gives `1 << 33`
  another value than the JVM does, so its model is the JVM's only where these checks hold. A
  function that overflows on purpose is therefore never proved here. `/` and `%` on Int, Long and
  BigInt round as on the JVM (checked at -7 / 2 and -7 % 2 with every sign).
* Clause arithmetic is mathematical. Every integer term of a clause carries its exact range
  (an Int parameter is in [-2^31, 2^31), a constant is itself, a sum has the sum of the ranges).
  A term whose range and whose operands' ranges fit in 64 bits is written in `Long`
  (`x.toLong + 1L`), which then is exact; any other term is written in `BigInt`
  (`BigInt(x) + BigInt("1")`). Stainless checks the Long arithmetic of a clause for overflow too,
  so a mistake in the ranges would show as a failed check, not as a proof. (Z3 often times out on
  the conversion between bitvectors and integers, so the BigInt form is used only where needed.)
* Termination is checked (--check-measures=yes, --infer-measures=true): a recursive function or a
  loop whose measure Stainless cannot infer gets an invalid `measure missing` condition, and a
  function that never returns is not proved against `1 == 0`. A proof here is total: for every
  input that meets the requires clauses the function returns, and every ensures clause holds.
* Checked as verification conditions, each with a counterexample when it fails: the precondition
  of a called function, `throw`, `???`, `assert`, division and remainder by zero, an array index,
  a `match` that is not exhaustive.
* Not checked but assumed: a `require` anywhere in the body of the function itself, also inside
  a nested block. So a function whose own text has `require` is refused; a called function that
  starts with `require(...)` is carried as it is (its `require` is then a precondition that
  Stainless checks at each call).
* `--functions=f` does not check the functions `f` calls, so all carried functions are named
  there, and one construct Stainless cannot read anywhere in a file stops the whole run, which is
  why only the functions needed are carried.
* `while` loops are read without change. Stainless needs an invariant and often a `decreases`
  clause inside the loop to prove anything about one; neither is added (it would rewrite the
  body), so a loop usually ends as inconclusive with `measure missing` or a timeout.

The first version takes functions whose parameters and result are `Int`, `Long`, `Boolean` or
`BigInt`. Anything else returns None, and so does a function with a modifier, an annotation or a
type parameter, a body whose end cannot be told for certain from the text, the words `assume`,
`choose`, `ensuring`, `decreases`, `stainless`, `asInstanceOf`, and whatever the Scala plug-in
refuses to run.

A verification condition of the function that Stainless reports invalid, with a model, is a
`potential_counterexample` with the parameter values; AnyProof runs the real function on them.
An overflow reported this way is an input on which the JVM wraps: whether the contract fails
there is decided by that run. Anything else that is not valid is `inconclusive`.
"""
import ast
import json
import os
import re
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import scala
from ..spec import _split_implies

SECONDS = 150           # the whole run
VC_SECONDS = 10         # each verification condition
LONG = (-(2 ** 63), 2 ** 63 - 1)
TYPES = {"Int": (-(2 ** 31), 2 ** 31 - 1), "Long": LONG, "BigInt": (None, None), "Boolean": "bool"}
# words that Stainless gives a meaning of its own (an assumption, a hole, a hint) or that reach around the types
WORDS = re.compile(r"\b(?:assume|choose|ensuring|decreases|stainless|asInstanceOf|isInstanceOf|import|synchronized|"
                   r"apRes)\b|@")
NAMES = {"require", "ensuring", "assert", "assume", "choose", "decreases", "old", "apRes", "BigInt", "main"}
NEXT = re.compile(r"(?:(?:def|val|var|lazy|object|class|trait|enum|type|given|extension|import|export|package|private|"
                  r"protected|final|override|implicit|inline|sealed|abstract|open|opaque|transparent|infix)\b|@|\})")
TERMINATION = ("measure missing", "measure decreases", "non-negative measure")


class No(Exception):
    """The function or its contract is outside what is stated exactly for Stainless."""


# ------------------------------------------------------------------ the clauses

def _fits(lo, hi):
    return lo is not None and hi is not None and LONG[0] <= lo and hi <= LONG[1]


class Int:
    """An integer term of a clause: its exact range (None: unbounded), its text as a Long (None when
    the term or one of its parts may leave 64 bits) and its text as a BigInt."""

    def __init__(self, lo, hi, long, big):
        self.lo, self.hi, self.big = lo, hi, big
        self.long = long if long is not None and _fits(lo, hi) else None


def _const(v):
    return Int(v, v, "(%dL)" % v, 'BigInt("%d")' % v)


def _span(values):
    return (None, None) if any(v is None for v in values) else (min(values), max(values))


class Clause:
    """Prints a clause of the contract language as a Scala condition that is exact over the integers."""

    def __init__(self, env, ret):
        self.env, self.ret = env, ret        # name -> "bool" or (lo, hi); ret likewise, or None

    def clause(self, text):
        t = self.top(text)
        if not isinstance(t, str):
            raise No("a clause that is not a condition")
        return t

    def top(self, text):
        sp = _split_implies(text)
        if sp:
            a, b = self.top(sp[0]), self.top(sp[1])
            if not isinstance(a, str) or not isinstance(b, str):
                raise No("==> between things that are not conditions")
            return "(!%s || %s)" % (a, b)
        try:
            tree = ast.parse(langtest.c_ops(text.strip()), mode="eval").body
        except (SyntaxError, ValueError):
            raise No("a clause that is not an expression of the clause language")
        return self.go(tree)

    def cond(self, n):
        t = self.go(n)
        if not isinstance(t, str):
            raise No("a number where a condition is needed")
        return t

    def num(self, n):
        t = self.go(n)
        if not isinstance(t, Int):
            raise No("a condition where a number is needed")
        return t

    def name(self, ident):
        if ident == "result" and "result" not in self.env:
            if self.ret is None:
                raise No("result where there is none")
            kind, text = self.ret, "apRes"
        elif ident in self.env:
            kind, text = self.env[ident], ident
        else:
            raise No("the name %s in a clause" % ident)
        if kind == "bool":
            return text
        lo, hi = kind
        if lo is None:
            return Int(None, None, None, text)
        return Int(lo, hi, text if kind == LONG else "%s.toLong" % text, "BigInt(%s)" % text)

    @staticmethod
    def compare(a, op, b):
        if a.long is not None and b.long is not None:
            return "(%s %s %s)" % (a.long, op, b.long)
        return "(%s %s %s)" % (a.big, op, b.big)

    @staticmethod
    def choice(c, a, b):
        lo, hi = _span([a.lo, b.lo])[0], _span([a.hi, b.hi])[1]
        return Int(lo, hi, "(if (%s) %s else %s)" % (c, a.long, b.long) if a.long and b.long else None,
                   "(if (%s) %s else %s)" % (c, a.big, b.big))

    @staticmethod
    def divisor(n):
        if isinstance(n, ast.Constant) and type(n.value) is int and 0 < n.value <= LONG[1]:
            return n.value
        raise No("division by something that is not a positive constant")

    def floor(self, a, d):
        """a // d for a constant d > 0. Scala rounds toward zero, so a negative a is moved first."""
        lo = None if a.lo is None else a.lo // d
        hi = None if a.hi is None else a.hi // d
        shifted = a.long is not None and _fits(a.lo - (d - 1), a.hi)
        return Int(lo, hi,
                   "(if (%s >= 0L) %s / %dL else (%s - %dL) / %dL)" % (a.long, a.long, d, a.long, d - 1, d) if shifted else None,
                   '(if (%s >= BigInt("0")) %s / BigInt("%d") else (%s - BigInt("%d")) / BigInt("%d"))' % (
                       a.big, a.big, d, a.big, d - 1, d))

    def go(self, n):
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return "true" if n.value else "false"
            if type(n.value) is int and n.value >= 0:
                return _const(n.value)
            raise No("a constant in a clause")
        if isinstance(n, ast.Name):
            return self.name(n.id)
        if isinstance(n, ast.BinOp):
            a = self.num(n.left)
            if isinstance(n.op, (ast.FloorDiv, ast.Mod)):
                d = self.divisor(n.right)
                q = self.floor(a, d)
                if isinstance(n.op, ast.FloorDiv):
                    return q
                # a - d * (a // d): d * (a // d) lies between a - (d - 1) and a
                return Int(0, d - 1, "(%s - %dL * %s)" % (a.long, d, q.long) if q.long is not None else None,
                           '(%s - BigInt("%d") * %s)' % (a.big, d, q.big))
            b = self.num(n.right)
            if isinstance(n.op, ast.Add):
                lo = a.lo + b.lo if a.lo is not None and b.lo is not None else None
                hi = a.hi + b.hi if a.hi is not None and b.hi is not None else None
                op = "+"
            elif isinstance(n.op, ast.Sub):
                lo = a.lo - b.hi if a.lo is not None and b.hi is not None else None
                hi = a.hi - b.lo if a.hi is not None and b.lo is not None else None
                op = "-"
            elif isinstance(n.op, ast.Mult):
                ends = [a.lo, a.hi, b.lo, b.hi]
                lo, hi = (None, None) if None in ends else _span([x * y for x in (a.lo, a.hi) for y in (b.lo, b.hi)])
                op = "*"
            else:
                raise No("an operator in a clause")
            return Int(lo, hi, "(%s %s %s)" % (a.long, op, b.long) if a.long and b.long else None,
                       "(%s %s %s)" % (a.big, op, b.big))
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "(!%s)" % self.cond(n.operand)
            if isinstance(n.op, ast.USub):
                a = self.num(n.operand)
                return Int(None if a.hi is None else -a.hi, None if a.lo is None else -a.lo,
                           "(-%s)" % a.long if a.long else None, "(-%s)" % a.big)
            raise No("an operator in a clause")
        if isinstance(n, ast.BoolOp):
            return "(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join(self.cond(v) for v in n.values)
        if isinstance(n, ast.Compare):
            ops = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
            terms = [self.go(x) for x in [n.left] + list(n.comparators)]
            parts = []
            for i, o in enumerate(n.ops):
                a, b = terms[i], terms[i + 1]
                if type(o) not in ops or isinstance(a, str) != isinstance(b, str):
                    raise No("a comparison in a clause")
                if isinstance(a, str):
                    if type(o) not in (ast.Eq, ast.NotEq):
                        raise No("an order between conditions")
                    parts.append("(%s %s %s)" % (a, ops[type(o)], b))
                else:
                    parts.append(self.compare(a, ops[type(o)], b))
            return "(%s)" % " && ".join(parts)
        if isinstance(n, ast.IfExp):
            c, a, b = self.cond(n.test), self.go(n.body), self.go(n.orelse)
            if isinstance(a, str) and isinstance(b, str):
                return "(if (%s) %s else %s)" % (c, a, b)
            if isinstance(a, Int) and isinstance(b, Int):
                return self.choice(c, a, b)
            raise No("branches of different kinds")
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "old" and len(a) == 1:
                return self.go(a[0])            # a parameter of these types cannot change
            if f == "implies" and len(a) == 2:
                return "(!%s || %s)" % (self.cond(a[0]), self.cond(a[1]))
            if f in ("min", "max") and len(a) == 2:
                x, y = self.num(a[0]), self.num(a[1])
                return self.choice(self.compare(x, "<=" if f == "min" else ">=", y), x, y)
            if f == "abs" and len(a) == 1:
                x = self.num(a[0])
                both = self.choice(self.compare(x, "<", _const(0)), Int(
                    None if x.hi is None else -x.hi, None if x.lo is None else -x.lo,
                    "(-%s)" % x.long if x.long else None, "(-%s)" % x.big), x)
                if both.lo is not None and both.lo < 0:
                    both.lo = 0
                return both
            if f in ("tdiv", "rem") and len(a) == 2:
                x, d = self.num(a[0]), self.divisor(a[1])
                if f == "tdiv":
                    lo = None if x.lo is None else -(-x.lo // d) if x.lo < 0 else x.lo // d
                    hi = None if x.hi is None else -(-x.hi // d) if x.hi < 0 else x.hi // d
                    return Int(lo, hi, "(%s / %dL)" % (x.long, d) if x.long else None, '(%s / BigInt("%d"))' % (x.big, d))
                return Int(-(d - 1), d - 1, "(%s %% %dL)" % (x.long, d) if x.long else None,
                           '(%s %% BigInt("%d"))' % (x.big, d))
        raise No("a form the clause language has but this translation does not: %s" % ast.unparse(n)[:50])


def contract(spec, fn):
    """(requires, ensures) as lists of Scala conditions for a function read by `layout`, or No."""
    spec = spec or {}
    if set(spec) - {"requires", "ensures"}:
        raise No("a contract with more than requires and ensures clauses")
    env = {}
    for name, ty in fn["params"]:
        kind = TYPES.get(re.sub(r"\s+", "", ty or ""))
        if kind is None or name in NAMES or name in env:
            raise No("the parameter %s" % name)
        env[name] = kind
    ret = TYPES.get(re.sub(r"\s+", "", fn["ret"] or ""))
    if ret is None:
        raise No("the result type")
    return ([Clause(env, None).clause(c) for c in spec.get("requires") or []],
            [Clause(env, ret).clause(c) for c in spec.get("ensures") or []])


# ------------------------------------------------------------------ the source

def layout(text):
    """name -> what is needed to copy each function of the file: where its text starts, where the
    `=` ends, where its body ends. A function whose extent cannot be told for certain has "why"."""
    code = scala.mask(text)
    known = {}
    for f in scala.LANGUAGE.functions(text):
        known.setdefault(f["name"], []).append(f)
    out = {}
    for m in scala.HEAD.finditer(code):
        at = code.rindex("def", m.start(), m.start(3))
        line = text.count("\n", 0, at) + 1
        name = m.group(3)
        same = [f for f in known.get(name, []) if f["line"] == line]
        if not same:
            continue                    # a local function, or one without a body
        f = dict(same[0])
        why = None
        if len(known[name]) > 1:
            why = "a name declared more than once"
        elif any(t is None for _, t in f["params"]):
            why = "a function the Scala reader does not take (%s)" % f["params"][0][0]
        elif m.group(2).strip() or m.group(4):
            why = "a modifier, an annotation or a type parameter"
        elif not f.get("parens"):
            why = "no parameter list"
        start = code.rfind("\n", 0, at) + 1
        if code[start:at].strip():
            why = why or "text before def on its line"
        indent = at - start
        # the end of the one parameter list, then the result type and `=`
        j = m.end()
        while j < len(code) and code[j] in " \t":
            j += 1
        depth, e = 0, j
        while e < len(code):
            depth += {"(": 1, ")": -1}.get(code[e], 0)
            e += 1
            if depth == 0:
                break
        tail = scala.TAIL.match(code, e) if j < len(code) and code[j] == "(" and depth == 0 else None
        if tail is None:
            out[name] = dict(f, why=why or "a signature that could not be read")
            continue
        eq = tail.end()
        try:
            end = _body_end(code, eq, indent)
        except No as err:
            end, why = eq, why or str(err)
        f.update(start=start, eq=eq, end=end, indent=indent, why=why, first=line,
                 object=f["call"].split(".")[0] if "." in f["call"] else None)
        out[name] = f
    return code, out


def _body_end(code, eq, indent):
    """Where the body that starts after `=` at `eq` ends, or No when the text does not settle it."""
    def eol(p):
        k = code.find("\n", p)
        return len(code) if k < 0 else k

    def lines(p):
        while p <= len(code):
            e = eol(p)
            yield p, e
            p = e + 1
    if code[eq:eol(eq)].strip():
        # the body starts on the line of `=`: it ends at the first line end outside every bracket
        depth, end = 0, None
        for p, e in lines(eq):
            for ch in code[max(p, eq):e]:
                if ch in "([{":
                    depth += 1
                elif ch in ")]}":
                    depth -= 1
                    if depth < 0:
                        raise No("brackets that do not match")
                elif ch == ";" and depth == 0:
                    raise No("a semicolon after the body")
            if depth == 0:
                end = e
                break
        if end is None:
            raise No("brackets that do not match")
    else:
        # an indented body: every following line that is indented more than `def`
        end, depth = None, 0
        for p, e in lines(eol(eq) + 1):
            row = code[p:e]
            if not row.strip():
                continue
            if len(row) - len(row.lstrip(" \t")) <= indent:
                break
            for ch in row:
                depth += {"(": 1, "[": 1, "{": 1, ")": -1, "]": -1, "}": -1}.get(ch, 0)
                if depth < 0:
                    raise No("brackets that do not match")
            end = e
        if end is None or depth:
            raise No("a body that could not be found")
    # what follows must start a new declaration (or close the object): a line that starts with
    # `.`, an operator, `else`, `case`, `catch` or `end` could belong to the body
    for p, e in lines(end + 1):
        row = code[p:e]
        if not row.strip():
            continue
        if len(row) - len(row.lstrip(" \t")) > indent or not NEXT.match(row.strip()):
            raise No("a body whose end is not certain")
        break
    return end


def written(text, fn):
    """The contract written in comments directly above a function of the file (as project.source_specs
    reads it), or None when it has a line that is not a requires or ensures clause of this kind."""
    from .. import project
    rows, spec, i = text.split("\n"), {}, fn["first"] - 2
    while i >= 0 and project.LEAD.match(rows[i]):
        m = project.CLAUSE.match(rows[i])
        if m:
            spec.setdefault(m.group(1), []).insert(0, m.group(2))
        elif project.RAISES.match(rows[i]):
            return None
        i -= 1
    return spec


def generate(text, func, spec):
    """The file for Stainless and what is needed to read its answer; or No."""
    for pattern in scala.LANGUAGE.refuse:
        if re.search(pattern, text, re.M):
            raise No("a file the Scala plug-in does not run")
    code, fns = layout(text)
    if func not in fns:
        raise No("the function was not found")
    # the function and every function of the file whose name occurs in the text of one already taken
    taken, todo = [], [func]
    while todo:
        name = todo.pop()
        if name in taken:
            continue
        f = fns[name]
        if f.get("why"):
            raise No("%s: %s" % (name, f["why"]))
        if name in NAMES:
            raise No("a function named %s" % name)
        body = code[f["start"]:f["end"]]
        if WORDS.search(body):
            raise No("%s uses %s" % (name, WORDS.search(body).group(0)))
        taken.append(name)
        todo += [w for w in set(re.findall(r"[A-Za-z_]\w*", body)) if w in fns and w not in taken]
    target = fns[func]
    if re.search(r"\brequire\b", code[target["start"]:target["end"]]):
        raise No("require in the function: Stainless would assume it")
    requires, ensures = contract(spec, target)
    wrap = {func: (requires, ensures)}
    for name in taken[1:]:
        f = fns[name]
        body = code[f["start"]:f["end"]]
        if re.search(r"\brequire\b", body):
            # carried as written: a leading require is a precondition that is checked at each call
            if len(re.findall(r"\brequire\b", body)) != 1 or not re.match(r"\s*\{\s*require\s*\(", code[f["eq"]:f["end"]]):
                raise No("%s has a require that is not its first statement" % name)
            continue
        try:
            own = written(text, f)
            if own:
                wrap[name] = contract(own, f)
        except No:
            pass            # carried without a contract: it must then be safe for every input
    # --- the file, with the place of every row: (function, row of the user's file or None)
    rows, where, limit = [], {}, {}

    def put(piece, name, first):
        for k, row in enumerate(piece.split("\n")):
            rows.append(row)
            where[len(rows)] = (name, None if first is None else first + k)

    def emit(name):
        f = fns[name]
        head, body = text[f["start"]:f["eq"]], text[f["eq"]:f["end"]]
        if name not in wrap:
            put(head + body, name, f["first"])
            return
        req, ens = wrap[name]
        put(head, name, f["first"])
        limit[len(rows)] = len(rows[-1])            # beyond this column the row is the contract
        rows[-1] += " {" + (" require(%s);" % " && ".join(req) if req else "")
        put(body, name, f["first"] + head.count("\n"))
        put(" " * f["indent"] + "}" + (".ensuring(apRes => %s)" % " && ".join(ens) if ens else ""), name, None)
    order = sorted(taken, key=lambda n: fns[n]["start"])
    for name in order:
        if fns[name]["object"] is None:
            emit(name)
    for obj in sorted({fns[n]["object"] for n in order} - {None}):
        put("object %s {" % obj, None, None)
        for name in order:
            if fns[name]["object"] == obj:
                emit(name)
        put("}", None, None)
    return {"program": "\n".join(rows) + "\n", "where": where, "limit": limit, "functions": order,
            "requires": requires, "ensures": ensures, "params": [(p, re.sub(r"\s+", "", t)) for p, t in target["params"]],
            "with_contract": [n for n in order if n in wrap and n != func]}


def model(reason, params):
    """The parameter values of a counterexample as Stainless prints it, or None."""
    if not reason.startswith("counter-example:"):
        return None
    seen = {}
    for row in reason[len("counter-example:"):].split("\n"):
        m = re.match(r'^\s*(\w+)\s*:\s*(Int|Long|BigInt|Boolean)\s*->\s*(?:BigInt\("(-?\d+)"\)|(-?\d+)|(true|false))\s*$', row)
        if m:
            seen[m.group(1)] = (m.group(2), int(m.group(3) or m.group(4)) if m.group(5) is None else m.group(5) == "true")
    inputs = {}
    for name, ty in params:
        if name in seen and seen[name][0] != ty:
            return None
        v = seen[name][1] if name in seen else (False if ty == "Boolean" else 0)     # a value the model leaves free
        if (ty == "Boolean") != isinstance(v, bool):
            return None
        inputs[name] = v
    return inputs


class Stainless(backends.Backend):
    name, langs, method, adapter = "stainless", ("scala",), backends.DEDUCTIVE, True
    trust = ("Stainless's reading of Scala (its bundled Scala 3 compiler front end), its translation to verification "
             "conditions with Int and Long as 32- and 64-bit bitvectors and overflow checked, its termination checker, "
             "and the Z3 solver, accepted without a proof certificate; the contract as translated by AnyProof to "
             "Scala conditions that are exact over the integers; the function and the functions of the file it "
             "calls are verified in a generated file, each copied unchanged")
    install = ("stainless-dotty-standalone-<version>-linux.zip (or -mac-arm64) from github.com/epfl-lara/stainless "
               "releases, unpacked under $ANYPROOF_TOOLS/stainless with `stainless` linked into $ANYPROOF_TOOLS/bin; "
               "it brings its own Z3 and Scala compiler and needs a JDK (17 or later) on PATH")

    def tool(self):
        exe = backends.find_tool("stainless")
        return os.path.realpath(exe) if exe else None

    def environment(self, work=None):
        """Stainless is started by its own script, which runs `java` from PATH. Nothing is read from or
        written to the user's home folder: the run gets the work folder for everything."""
        env = dict(os.environ)
        java = backends.find_tool("java")
        if java:
            env["PATH"] = os.pathsep.join([os.path.dirname(java), env.get("PATH", "")])
            if not env.get("JAVA_HOME"):
                env["JAVA_HOME"] = os.path.dirname(os.path.dirname(os.path.realpath(java)))
        opts = "-XX:ActiveProcessorCount=4 -XX:TieredStopAtLevel=1"
        if work:
            cache = os.path.join(work, ".cache")
            env.update({"HOME": work, "XDG_CACHE_HOME": cache, "XDG_CONFIG_HOME": os.path.join(cache, "config"),
                        "XDG_DATA_HOME": os.path.join(cache, "data"), "COURSIER_CACHE": os.path.join(cache, "coursier"),
                        "COURSIER_MODE": "offline", "TMPDIR": work})
            opts += " -Duser.home=%s -Djava.io.tmpdir=%s" % (work, work)
        env["JAVA_OPTS"] = opts
        return env

    def detect(self):
        exe = self.tool()
        if not exe:
            return None
        try:
            r = procs.call([exe, "--no-colors", "--version"], capture_output=True, text=True, timeout=60,
                               env=self.environment(), stdin=subprocess.DEVNULL)
        except (OSError, subprocess.TimeoutExpired):
            return None
        m = re.search(r"Version:\s*(\d[\w.+-]*)", r.stdout + r.stderr)
        return "Stainless %s" % m.group(1) if m else None

    def command(self, exe, names, seconds=VC_SECONDS):
        return [exe, "--no-colors", "--config-file=false", "--vc-cache=false", "--strict-arithmetic=true",
                "--check-measures=yes", "--infer-measures=true", "--solvers=smt-z3", "--timeout=%d" % seconds,
                "--functions=%s" % ",".join(names), "--json=report.json", "unit.scala"]

    def check(self, text, lang, func, spec, options):
        try:
            made = generate(text, func, spec)
        except (No, KeyError, ValueError, AttributeError, TypeError, IndexError, RecursionError, UnicodeError):
            return None          # never check a different claim from the one written
        exe = self.tool()
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            with open(os.path.join(d, "unit.scala"), "w", encoding="utf-8") as fh:
                fh.write(made["program"])
            try:
                r = procs.call(self.command(exe, made["functions"]), capture_output=True, text=True, cwd=d,
                                   env=self.environment(d), timeout=options.get("timeout", SECONDS),
                                   stdin=subprocess.DEVNULL)
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "Stainless timed out"}
            except (OSError, TypeError) as e:
                return {"status": "inconclusive", "reason": "Stainless could not run: %s" % e}
            report = None
            try:
                with open(os.path.join(d, "report.json"), encoding="utf-8") as fh:
                    report = json.load(fh)
            except (OSError, ValueError):
                pass
        return self.judge(made, r, report, func, spec or {})

    @staticmethod
    def rows(report):
        """(verification conditions, names of the functions Stainless took), or None."""
        try:
            got = dict((k, v) for k, v in report["stainless"])["verification"]
            vcs, names = got[0], [x["name"] for x in got[1]]
            for v in vcs:
                v["id"]["name"], v["derivedFrom"]["name"], v["kind"], v["status"], v["pos"]
            return vcs, names
        except (KeyError, TypeError, ValueError, IndexError):
            return None

    def judge(self, made, r, report, func, spec):
        translated = {"requires": made["requires"], "ensures": made["ensures"]}
        out = r.stdout + "\n" + r.stderr
        read = self.rows(report) if report is not None else None
        if read is None or r.returncode not in (0, 1) or "Stainless terminated with an error" in out:
            errors = [x.split("error:", 1)[1].strip() for x in out.split("\n") if "error:" in x]
            errors = [e for e in errors if e and not e.startswith(("Stainless terminated", "Debug output", "You may use"))]
            return {"status": "inconclusive", "translated_contract": translated,
                    "reason": "Stainless did not accept the function as written for it: %s" % (
                        "; ".join(errors[:3])[:300] if errors else "no result (exit %d)" % r.returncode)}
        vcs, names = read
        missing = [n for n in made["functions"] if n not in names]
        if missing:
            return {"status": "inconclusive", "translated_contract": translated,
                    "reason": "Stainless did not take the function %s" % ", ".join(missing)}

        def place(v):
            """(row of the user's file or None, True when the position is in text this plug-in wrote)."""
            pos = v["pos"].get("begin") or v["pos"]
            row, col = pos.get("line"), pos.get("col", 0)
            name, user = made["where"].get(row, (None, None))
            mine = user is None or (row in made["limit"] and col > made["limit"][row])
            return user, mine
        failures, open_ = [], []
        for v in vcs:
            status = next(iter(v["status"]), "") if isinstance(v["status"], dict) else str(v["status"])
            if status in ("Valid", "Trivial"):
                continue
            kind, owner, inner = str(v["kind"]), v["derivedFrom"]["name"], v["id"]["name"]
            user, mine = place(v)
            at = "line %d" % user if user else "the contract"
            detail = v["status"].get(status) if isinstance(v["status"], dict) else None
            reason = str((detail or {}).get("reason", "")) if isinstance(detail, dict) else ""
            if status != "Invalid":
                open_.append("%s of %s at %s was not decided (%s)" % (kind, owner, at, reason or status.lower()))
                continue
            if kind in TERMINATION:
                open_.append("termination of %s was not proved (%s at %s); Stainless needs a measure it could "
                             "not infer" % (inner, kind, at))
                continue
            # the position does not tell the body from the contract (a division of the body is reported
            # at the ensures clause its value flows into), so every model is passed on to be run
            inputs = model(reason, made["params"]) if owner == func and inner == func else None
            if inputs is None:
                open_.append("%s of %s at %s does not hold for every input%s" % (kind, inner, at, (
                    "" if owner == func else "; the function is called by %s and was checked on its own, with the "
                    "contract written above it and nothing else" % func)))
                continue
            wraps = "overflow" in kind.lower() or "narrowing" in kind.lower() or "strict arithmetic" in kind.lower()
            failures.append({"status": "potential_counterexample", "what": "%s%s" % (
                kind, " (on the JVM the operation wraps; the run decides whether the contract fails)" if wraps else ""),
                "line": user, "inputs": inputs, "order": 1 if wraps else 0,
                "reason": "reported by Stainless at %s; not replayed by AnyProof" % at})
        if failures and not spec.get("ensures") and all(f["order"] for f in failures):
            # an operation that wraps breaks no clause when there is no ensures clause to break
            open_ += ["%s at line %s for %s: on the JVM the operation wraps, and no ensures clause is written "
                      "that it could break" % (f["what"].split(" (")[0], f["line"], f["inputs"]) for f in failures]
            failures = []
        if failures:
            failures.sort(key=lambda f: f.pop("order"))
            unique = []
            for f in failures:
                if all(f["inputs"] != u["inputs"] for u in unique):
                    unique.append(f)
            return {"status": "potential_counterexample", "translated_contract": translated, "failures": unique[:6],
                    "reason": ""}
        if open_:
            seen = []
            for o in open_:
                if o not in seen:
                    seen.append(o)
            return {"status": "inconclusive", "translated_contract": translated,
                    "reason": ("Stainless did not prove the function: %s. This is not a counterexample: the "
                               "function may be correct" % "; ".join(seen)[:500])}
        mine = [v for v in vcs if v["derivedFrom"]["name"] == func]
        if spec.get("ensures") and not any(str(v["kind"]).startswith("postcondition") for v in mine):
            return {"status": "inconclusive", "translated_contract": translated,
                    "reason": "Stainless listed no postcondition among its verification conditions for the function"}
        if r.returncode != 0:
            return {"status": "inconclusive", "translated_contract": translated,
                    "reason": "Stainless ended with exit code %d though no verification condition failed" % r.returncode}
        claim = ("for every input%s the function returns%s, with no arithmetic overflow, division by zero, failed "
                 "assert, throw, missing match case or index out of range" % (
                     " that meets the requires clauses" if spec.get("requires") else "",
                     " and every ensures clause holds" if spec.get("ensures") else ""))
        notes = []
        others = [n for n in made["functions"] if n != func]
        if others:
            notes.append("the functions of the file it calls (%s) were verified in the same run%s" % (
                ", ".join(others), ", %s with the contract written above it" % ", ".join(made["with_contract"])
                if made["with_contract"] else ""))
        return {"status": "tool_proved", "terminates": True, "translated_contract": translated, "claim": claim,
                "reason": "Stainless verified the function, copied unchanged, %s (all %d verification conditions "
                          "valid, termination included): %s%s" % (
                              "against the contract as translated to Scala conditions that are exact over the "
                              "integers" if spec.get("requires") or spec.get("ensures") else "without a contract",
                              len(vcs), claim, ". " + "; ".join(notes).capitalize() if notes else "")}


BACKEND = Stainless()
