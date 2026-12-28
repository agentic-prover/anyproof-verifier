"""LiquidHaskell: refinement types for Haskell, checked by a GHC plug-in and an SMT solver
(github.com/ucsd-progsys/liquidhaskell).

What is sent to LiquidHaskell is a new module: the function asked about and every definition of the file
it can reach, copied unchanged with the comments blanked, and above each a type written here:

    {-@ f :: apA0:{apV:Integer | R0} -> apA1:{apV:Integer | R1} -> {apR:Integer | E} @-}

R0, R1 are the requires clauses (each on the last parameter it mentions) and E the ensures clauses. No
annotation of the user's file is passed on (`{-@ assume`, `lazy`, `ignore`, `LIQUID "--no-termination"`
are comments and are blanked), LIQUIDHASKELL_OPTS is removed, and the module imports by name only the
operations listed below, so anything else (`undefined`, `length`, `Double`, an unsafe function) is out of
scope and ends as a compile error, never as a proof.

What was settled by experiment with LiquidHaskell 0.9.10.1.2 on GHC 9.10.3:

* `Int` is treated as an unbounded integer: `f x = x + 1` with the result type `{v:Int | v > x}` is
  accepted, and is false at maxBound. So a module over Int gets its own `+ - * div mod quot rem abs
  negate`, which are the real ones under types that state the overflow obligation (`x + y` must lie in
  the 64-bit range), and every Int parameter and result carries its range. A minus sign in front of
  anything but a literal is refused (it is syntax for the real `negate`), and so is a literal outside the
  range. A module that mentions both Int and Integer is refused: conversions are not modelled.
* The types LiquidHaskell itself gives to `div mod quot rem` are WRONG for a negative operand: they equate
  them with the SMT solver's division. It accepts `x `div` (-2) == -3` for x = 7 (GHC: -4), and
  `x `rem` 2 >= 0` for x = -7 (GHC: -1). These four are therefore always replaced by the real ones under
  types that are exact for all signs (`DIVISION`; the test suite compares them with GHC).
* Termination is checked for every recursive definition (no option turns it off), by a structurally
  smaller argument or a natural number that decreases, or by a `-- decreases: E` comment above the
  signature, which is checked too. Patterns must be exhaustive and `error` unreachable.
* A type error of LiquidHaskell is no counterexample; it prints no input. It is reported as inconclusive.

Every run checks itself: the module ends with `apImpossible`, which calls the function under its requires
clauses and claims `false` of the result. LiquidHaskell must refuse exactly that and nothing else. If it
accepts it, no input meets the requires clauses; if it reports nothing at all, it did not run.

Taken: functions with a signature over Integer, Int, Bool and lists of them. Of a list a clause can only
use `len`. Everything else returns None.
"""
import ast
import os
import re
import signal
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import haskell
from ..spec import _split_implies

SECONDS = 120
MIN, MAX = -(2 ** 63), 2 ** 63 - 1
RANGE = "(0 - %d) <= {0} && {0} <= %d" % (-MIN, MAX)
IMPORTS = ["min", "max", "not", "otherwise", "error", "&&", "||", "==", "/=", "<", "<=", ">", ">=", "$"]

# The exact meaning of Haskell's division for every sign, in the solver's `/` and `mod`, which round down
# when the divisor is positive. {x} and {y} are the operands, {v} the result; y is not zero.
DIVISION = {
    "div": "({y} > 0 => {v} == {x} / {y}) && ({y} < 0 => {v} == (0 - {x}) / (0 - {y}))",
    "mod": "({y} > 0 => {v} == {x} mod {y}) && ({y} < 0 => {v} == 0 - ((0 - {x}) mod (0 - {y})))",
    "quot": "(({x} >= 0 && {y} > 0) => {v} == {x} / {y}) && (({x} >= 0 && {y} < 0) => {v} == 0 - ({x} / (0 - {y}))) && "
            "(({x} < 0 && {y} > 0) => {v} == 0 - ((0 - {x}) / {y})) && (({x} < 0 && {y} < 0) => {v} == (0 - {x}) / (0 - {y}))",
    "rem": "(({x} >= 0 && {y} > 0) => {v} == {x} mod {y}) && (({x} >= 0 && {y} < 0) => {v} == {x} mod (0 - {y})) && "
           "(({x} < 0 && {y} > 0) => {v} == 0 - ((0 - {x}) mod {y})) && (({x} < 0 && {y} < 0) => {v} == 0 - ((0 - {x}) mod (0 - {y})))",
}


class No(Exception):
    """The function or its contract is outside what is stated exactly for LiquidHaskell."""


class Hint(Exception):
    """The function is understood, and there is a reason worth telling why it is not checked."""


# ------------------------------------------------------------------ the clauses

class Clause:
    """Prints a clause of the contract language as a refinement over mathematical integers."""

    def __init__(self, env):
        self.env = env              # name of the clause -> (type tree, name in the refinement)
        self.used = set()

    def clause(self, text):
        sp = _split_implies(text)
        if sp:
            return "(%s => %s)" % (self.clause(sp[0]), self.clause(sp[1]))
        try:
            tree = ast.parse(langtest.c_ops(text.strip()), mode="eval").body
        except (SyntaxError, ValueError):
            raise No("a clause that is not an expression of the clause language")
        return self.cond(tree)

    def cond(self, n):
        k, t = self.go(n)
        if k != "bool":
            raise No("a value where a condition is needed")
        return t

    def num(self, n):
        k, t = self.go(n)
        if k != "int":
            raise No("a value where a number is needed")
        return t

    @staticmethod
    def divisor(n):
        if isinstance(n, ast.Constant) and type(n.value) is int and n.value > 0:
            return n.value
        raise No("division by something that is not a positive constant")

    def go(self, n):
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return "bool", "true" if n.value else "false"
            if type(n.value) is int and n.value >= 0:
                return "int", "%d" % n.value
            raise No("a constant in a clause")
        if isinstance(n, ast.Name):
            if n.id not in self.env:
                raise No("the name %s in a clause" % n.id)
            tree, text = self.env[n.id]
            self.used.add(text)
            return ("int" if tree in ("Int", "Integer") else "bool" if tree == "Bool" else "list"), text
        if isinstance(n, ast.BinOp):
            a = self.num(n.left)
            if isinstance(n.op, (ast.FloorDiv, ast.Mod)):
                return "int", "(%s %s %d)" % (a, "/" if isinstance(n.op, ast.FloorDiv) else "mod", self.divisor(n.right))
            op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}.get(type(n.op))
            if op is None:
                raise No("an operator in a clause")
            return "int", "(%s %s %s)" % (a, op, self.num(n.right))
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "bool", "(not %s)" % self.cond(n.operand)
            if isinstance(n.op, ast.USub):
                return "int", "(0 - %s)" % self.num(n.operand)
            raise No("an operator in a clause")
        if isinstance(n, ast.BoolOp):
            return "bool", "(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join(self.cond(v) for v in n.values)
        if isinstance(n, ast.Compare):
            terms, parts = [self.go(x) for x in [n.left] + list(n.comparators)], []
            ops = {ast.Eq: "==", ast.NotEq: "/=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
            for i, o in enumerate(n.ops):
                (ka, a), (kb, b) = terms[i], terms[i + 1]
                if ka == kb == "bool" and type(o) in (ast.Eq, ast.NotEq):
                    parts.append(("(%s <=> %s)" if isinstance(o, ast.Eq) else "(not (%s <=> %s))") % (a, b))
                elif ka == kb == "int" and type(o) in ops:
                    parts.append("(%s %s %s)" % (a, ops[type(o)], b))
                else:
                    raise No("a comparison in a clause")
            return "bool", "(%s)" % " && ".join(parts)
        if isinstance(n, ast.IfExp):
            c, (ka, a), (kb, b) = self.cond(n.test), self.go(n.body), self.go(n.orelse)
            if ka != kb or ka == "list":
                raise No("branches of different kinds")
            if ka == "bool":
                return ka, "((%s => %s) && ((not %s) => %s))" % (c, a, c, b)
            return ka, "(if %s then %s else %s)" % (c, a, b)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "len" and len(a) == 1:
                k, t = self.go(a[0])
                if k != "list":
                    raise No("the length of a value that has none")
                return "int", "(len %s)" % t
            if f == "old" and len(a) == 1:
                return self.go(a[0])                # values do not change
            if f == "implies" and len(a) == 2:
                return "bool", "(%s => %s)" % (self.cond(a[0]), self.cond(a[1]))
            if f in ("min", "max") and len(a) == 2:
                x, y = self.num(a[0]), self.num(a[1])
                return "int", "(if (%s %s %s) then %s else %s)" % (x, "<=" if f == "min" else ">=", y, x, y)
            if f == "abs" and len(a) == 1:
                x = self.num(a[0])
                return "int", "(if (%s < 0) then (0 - %s) else %s)" % (x, x, x)
            if f in ("tdiv", "rem") and len(a) == 2:
                x, d = self.num(a[0]), self.divisor(a[1])
                op = "/" if f == "tdiv" else "mod"
                return "int", "(if (%s >= 0) then (%s %s %d) else (0 - ((0 - %s) %s %d)))" % (x, x, op, d, x, op, d)
        raise No("a form the clause language has but this translation does not: %s" % ast.unparse(n)[:50])


# ------------------------------------------------------------------ the module

def scalars(tree):
    """The scalar types in a type that is taken, or No."""
    if tree in ("Int", "Integer", "Bool"):
        return {tree}
    if isinstance(tree, tuple) and tree[0] == "list":
        return scalars(tree[1])
    raise No("a type other than Integer, Int, Bool and lists of them")


def source_type(tree):
    return tree if isinstance(tree, str) else "[%s]" % source_type(tree[1])


def refined(tree, name, conditions):
    """A refined type: the 64-bit range for every Int in it, and the conditions about `name`."""
    if isinstance(tree, tuple):
        base = "[%s]" % refined(tree[1], "apE", [])
    else:
        base = tree
        if tree == "Int":
            conditions = [RANGE.format(name)] + conditions
    return "{%s:%s | %s}" % (name, base, " && ".join(conditions)) if conditions else base


def definitions(text):
    """name -> {"sig": [type trees], "body": text, "line": first line of the signature} of the file, comments and strings blanked."""
    code = haskell.mask(text)
    out, bad = {}, set()
    for at, body in haskell.chunks(code):
        m = re.match(r"([a-z_][\w']*(?:\s*,\s*[a-z_][\w']*)*)\s*::(?![%s])" % re.escape(haskell.SYMBOL), body)
        if m:
            parts = haskell.split_top(" ".join(body[m.end():].split()), "->")
            for name in [x.strip() for x in m.group(1).split(",")]:
                d = out.setdefault(name, {"body": ""})
                if "sig" in d:
                    bad.add(name)
                d["sig"], d["line"] = parts, code.count("\n", 0, at) + 1
            continue
        m = re.match(r"[a-z_][\w']*", body)
        if m and m.group(0) in ("infix", "infixl", "infixr", "default", "instance", "foreign"):
            raise No("a %s declaration in the file" % m.group(0))
        if m and m.group(0) in haskell.KEYWORDS:
            continue
        infix = re.match(r"[^=|]*?`([a-z_][\w']*)`", body)
        if infix:
            bad.add(infix.group(1))         # perhaps an equation of that function, written infix
        if m:
            out.setdefault(m.group(0), {"body": ""})["body"] += body.rstrip() + "\n"
    return out, bad


# Int, + and the like can have another meaning only in a file that changes what it takes from Prelude (a second
# definition is otherwise ambiguous and does not compile) or that turns on one of these extensions.
OTHER_MEANING = re.compile(r"\b(?:NoImplicitPrelude|RebindableSyntax|CPP|Strict|NegativeLiterals|LexicalNegation|NumDecimals|OverloadedLists)\b")


def usual(text):
    """No, unless the names of Prelude have their usual meaning in the file: the copy imports its own Prelude."""
    for m in re.finditer(r"\{-#\s*(LANGUAGE|OPTIONS_GHC|OPTIONS)\b(.*?)#-\}", text, re.S | re.I):
        if OTHER_MEANING.search(m.group(2)) or re.search(r"(?:^|\s)-(?:F|cpp|pgm)", m.group(2)):
            raise No("a language extension that can change what the function means")
    if re.search(r"(?m)^\s*import\s+(?:safe\s+)?(?:qualified\s+)?(?:\"[^\"]*\"\s+)?Prelude\b", haskell.mask(text)):
        raise No("a file that changes what it takes from Prelude")


BINARY_BEFORE = re.compile(r"(?:[\w')\]])\s*$")


def vet(name, body, machine):
    """Refuse what would not mean here what it means in the user's file."""
    if "{-#" in body or "#-}" in body:
        raise No("a pragma inside %s" % name)
    if ".." in body:
        raise No("an enumeration in %s" % name)
    if re.search(r"'\s+'", body):
        raise No("a character literal in %s" % name)
    if len(re.findall(r'"', body)) != 2 * len(re.findall(r'\berror\s*\(?\s*\$?\s*"[ ]*"', body)):
        raise No("a string in %s that is not the message of error" % name)
    for m in re.finditer(r"(?<![\w'])\d[\w.]*", body):
        if not m.group(0).isdigit():
            raise No("the literal %s" % m.group(0)[:20])
        if machine and int(m.group(0)) > MAX:
            raise No("a literal that does not fit Int")
    if re.search(r"(?<![\w'])(?:do|mdo|proc|rec|class|instance|data|type|newtype|infix[lr]?)(?![\w'])", body):
        raise No("a construct in %s that is not taken" % name)
    if machine:
        for m in re.finditer(r"(?<![%s])-(?![%s])" % ((re.escape(haskell.SYMBOL),) * 2), body):
            before = body[:m.start()]
            word = re.search(r"([A-Za-z_][\w']*)\s*$", before)
            if BINARY_BEFORE.search(before) and not (word and word.group(1) in haskell.KEYWORDS):
                continue                    # subtraction
            after = body[m.end():]
            if re.match(r"\s*\d+(?!\d)(?!\s*[*`])", after):
                continue                    # negation of a literal (`-1 * x` would negate the product)
            if re.search(r"\(\s*$", before) and re.match(r"\s*\)", after):
                continue                    # (-) as a function
            raise Hint("%s uses a minus sign as negation, which on Int can wrap and which cannot be given an "
                       "overflow obligation; write `0 - x`" % name)
        if re.search(r"(?<![%s])-\s*%d(?!\d)" % (re.escape(haskell.SYMBOL), -MIN), body):
            raise No("the least Int as a literal")


def operations(machine, defined):
    """The arithmetic of the module, as the real operations under exact types."""
    t = "Int" if machine else "Integer"
    fit = lambda e: " && " + RANGE.format("(%s)" % e) if machine else ""
    res = " && " + RANGE.format("v") if machine else ""
    rows, names = [], []

    def put(name, spec, op, params=2):
        plain = name.strip("()")
        if plain in defined:
            return                          # the file has its own function of this name
        names.append(plain)
        rows.extend(["{-@ ignore %s @-}" % plain, "{-@ assume %s :: %s @-}" % (name, spec),
                     "%s :: %s" % (name, " -> ".join([t] * (params + 1))), "%s = %s" % (name, op)])
    for op in "+-*":
        put("(%s)" % op, "x:%s -> y:{%s | true%s} -> {v:%s | v == x %s y%s}" % (t, t, fit("x %s y" % op), t, op, res), "(ApP.%s)" % op)
    for f, meaning in DIVISION.items():
        guard = " && not (x == (0 - %d) && y == (0 - 1))" % -MIN if machine and f in ("div", "quot") else ""
        put(f, "x:%s -> y:{%s | y /= 0%s} -> {v:%s | %s%s}" % (t, t, guard, t, meaning.format(x="x", y="y", v="v"), res), "ApP." + f)
    least = " && x > (0 - %d)" % -MIN if machine else ""
    put("negate", "x:{%s | true%s} -> {v:%s | v == 0 - x%s}" % (t, least, t, res), "ApP.negate", 1)
    put("abs", "x:{%s | true%s} -> {v:%s | v == (if x < 0 then 0 - x else x)%s}" % (t, least, t, res), "ApP.abs", 1)
    fix = [n for n in ("+", "-") if n in names], [n if n == "*" else "`%s`" % n for n in ("*", "div", "mod", "quot", "rem") if n in names]
    return ["infixl %d %s" % (p, ", ".join(ns)) for p, ns in zip((6, 7), fix) if ns] + rows


def written(rows, line):
    """The contract above a signature and its `-- decreases:` comment; None when it has a clause of another kind."""
    from .. import project
    spec, metric, i = {}, None, line - 2
    while i >= 0 and re.match(r"^\s*--", rows[i]):
        m = project.CLAUSE.match(rows[i])
        d = re.match(r"^\s*--+\s*(?:\|\s*)?(?:anyproof\s*:?\s*)?decreases\s*:\s*(.+?)\s*$", rows[i])
        if m:
            spec.setdefault(m.group(1), []).insert(0, m.group(2))
        elif d:
            metric = d.group(1)
        elif project.RAISES.match(rows[i]):
            return None, metric
        i -= 1
    return spec, metric


def generate(text, func, spec):
    """The module for LiquidHaskell and where its one expected error must be; No or Hint."""
    if set(k for k, v in (spec or {}).items() if v) - {"requires", "ensures"}:
        raise No("a contract with more than requires and ensures clauses")
    if re.search(r"\bAp[A-Z]", text):
        raise No("a name of the generated module")
    if "\t" in text or "\r" in text:
        raise No("tabs or carriage returns in the file")        # the layout of a copied part could change
    for pattern in haskell.LANGUAGE.refuse:
        if re.search(pattern, text, re.M):
            raise No("a file the Haskell plug-in does not run")
    usual(text)
    known = {f["name"]: [p for p, _ in f["params"]] for f in haskell.LANGUAGE.functions(text)}
    defs, bad = definitions(text)
    taken, todo, seen = [], [func], set()
    while todo:
        name = todo.pop()
        if name in taken:
            continue
        d = defs.get(name)
        if d is None or not d["body"] or "sig" not in d or name in bad:
            raise No("%s has no signature or is not defined by plain equations" % name)
        d["trees"] = [haskell.parse_type(p) for p in d["sig"]]
        for t in d["trees"]:
            seen |= scalars(t)
        taken.append(name)
        todo += [w for w in set(re.findall(r"(?<![\w'])[a-z_][\w']*", d["body"])) if w in defs and w not in taken]
    if len(defs[func]["trees"]) < 2:
        raise No("not a function")
    machine = "Int" in seen
    if machine and "Integer" in seen:
        raise Hint("the function and what it calls use both Int and Integer; the conversions between them are not modelled")
    for name in taken:
        vet(name, defs[name]["body"], machine)
    rows = text.split("\n")
    hide = set(taken)
    names = [n for n in IMPORTS if n not in hide]
    head = ["module Unit where", "import Prelude (%s, Bool(..)%s)" % (
        "Int" if machine else "Integer", "".join(", " + (n if n[0].isalpha() else "(%s)" % n) for n in names)),
        "import qualified Prelude as ApP"] + operations(machine, hide)
    out, where, translated, carried = list(head), {}, {}, []

    def contract(name, own, metric, impossible=False):
        trees = defs[name]["trees"]
        params = known.get(name) or []
        formal = ["apA%d" % i for i in range(len(trees) - 1)]
        if len(params) != len(formal):
            if own.get("requires") or own.get("ensures"):
                raise No("the parameters of %s" % name)
            params = ["" for _ in formal]
        if "result" in params:
            raise No("a parameter named result")
        env = {p: (t, a) for p, t, a in zip(params, trees, formal) if p}
        at, req = {a: [] for a in formal}, []
        for c in own.get("requires") or []:
            q = Clause(env)
            t = q.clause(c)
            req.append(t)
            at[max(q.used, key=formal.index) if q.used else formal[0]].append(t)
        scope = dict(env, result=(trees[-1], "apR"))
        ens = [Clause(scope).clause(c) for c in own.get("ensures") or []]
        pieces = ["%s:%s" % (a, refined(t, a, at[a])) for a, t in zip(formal, trees)]
        pieces.append(refined(trees[-1], "apR", ["false"] if impossible else ens))
        tail = ""
        if metric and not impossible:
            q = Clause(env)
            try:
                k, t = q.go(ast.parse(metric, mode="eval").body)
            except (No, SyntaxError, ValueError):
                k = None
            if k == "int":
                tail = " / [%s]" % t
        return "{-@ %s :: %s%s @-}" % ("apImpossible" if impossible else name, " -> ".join(pieces), tail), req, ens

    for name in taken:
        own, metric = written(rows, defs[name]["line"])
        if name == func:
            line, req, ens = contract(name, spec or {}, metric)
            translated = {"requires": req, "ensures": ens}
        else:
            try:
                line, _, _ = contract(name, own or {}, metric)
                if own:
                    carried.append(name)
            except No:
                line, _, _ = contract(name, {}, metric)     # without its contract: it must be safe for every input
        start = len(out) + 1
        out.append(line)
        out.append("%s :: %s" % (name, " -> ".join(source_type(t) for t in defs[name]["trees"])))
        out += defs[name]["body"].rstrip("\n").split("\n")
        for k in range(start, len(out) + 1):
            where[k] = name
    line, _, _ = contract(func, spec or {}, None, True)
    formal = " ".join("x%d" % i for i in range(len(defs[func]["trees"]) - 1))
    start = len(out) + 1
    out += [line, "apImpossible :: %s" % " -> ".join(source_type(t) for t in defs[func]["trees"]),
            "apImpossible %s = %s %s" % (formal, func, formal)]
    for k in range(start, len(out) + 1):
        where[k] = "apImpossible"
    return {"program": "\n".join(out) + "\n", "where": where, "functions": taken, "translated": translated,
            "with_contract": carried, "machine": machine}


# ------------------------------------------------------------------ running

class LiquidHaskell(backends.Backend):
    name, langs, method, adapter = "liquidhaskell", ("haskell",), backends.DEDUCTIVE, True
    trust = ("LiquidHaskell's refinement type checker and termination check, GHC's front end and Z3, accepted without a "
             "proof certificate; the types AnyProof states for the arithmetic operations (Int as 64 bits with overflow "
             "excluded, division exact for every sign); the contract as translated by AnyProof to refinements over "
             "mathematical integers; the function and the definitions it uses are checked in a generated module, "
             "copied unchanged")
    install = ("cabal install --lib liquidhaskell --package-env $ANYPROOF_TOOLS/liquidhaskell/env (the version made for the "
               "installed GHC, from Hackage); needs that GHC and z3 on PATH")

    def tool(self):
        """(ghc, package environment, z3) or None."""
        ghc, z3 = backends.find_tool("ghc"), backends.find_tool("z3")
        roots = [os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]
        env = next((p for p in (os.path.join(r, "liquidhaskell", "env") for r in roots if r) if os.path.isfile(p)), None)
        return (ghc, env, z3) if ghc and env and z3 else None

    def environment(self, work, z3):
        env = haskell.LANGUAGE.environment(work)
        for k in list(env):
            if k.startswith("LIQUID"):
                del env[k]
        env["PATH"] = os.pathsep.join([os.path.dirname(z3), env.get("PATH", "")])
        return env

    def detect(self):
        got = self.tool()
        if not got:
            return None
        with open(got[1], encoding="utf-8") as fh:
            m = re.search(r"^package-id\s+(?:liquidhaskell|lqdhskll)-([\d.]+)", fh.read(), re.M)
        version = backends._version([got[0], "--numeric-version"])
        return "LiquidHaskell %s with GHC %s" % (m.group(1), version) if m and version else None

    def command(self, ghc, env):
        return [ghc, "-v1", "-O0", "-w", "-fdiagnostics-color=never", "-package-env", env, "-fplugin=LiquidHaskell",
                "-outputdir", "out", "-c", "Unit.hs"]

    def check(self, text, lang, func, spec, options):
        try:
            made = generate(text, func, spec)
        except Hint as e:
            return {"status": "inconclusive", "reason": "not given to LiquidHaskell: %s" % e}
        except (No, haskell.Unreadable, RecursionError, KeyError, IndexError):
            return None                          # never check a different claim from the one written
        ghc, package, z3 = self.tool()
        limit = int(options.get("timeout") or SECONDS)
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            with open(os.path.join(d, "Unit.hs"), "w", encoding="utf-8") as fh:
                fh.write(made["program"])
            try:
                p = procs.Popen(self.command(ghc, package), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                                     errors="replace", cwd=d, env=self.environment(d, z3), stdin=subprocess.DEVNULL,
                                     start_new_session=True)
            except OSError as e:
                return {"status": "inconclusive", "reason": "LiquidHaskell could not run: %s" % e}
            try:
                out, err = p.communicate(timeout=limit)
            except subprocess.TimeoutExpired:
                out = err = None
            finally:
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except OSError:
                    pass
                p.communicate()
        if err is None:
            return {"status": "inconclusive", "reason": "LiquidHaskell timed out after %d seconds" % limit,
                    "translated_contract": made["translated"]}
        return self.judge(made, p.returncode, err + "\n" + out, func, spec or {})

    @staticmethod
    def errors(out):
        """[(line, first line of the message, whole message)]."""
        rows, found = out.split("\n"), []
        for i, row in enumerate(rows):
            m = re.match(r"^Unit\.hs:(?:\((\d+),\d+\)-\(\d+,\d+\)|(\d+):\d+(?:-\d+)?): error:?(.*)$", row)
            if m:
                body = []
                for r in rows[i + 1:]:
                    if not r.strip() or re.match(r"^\S", r) and body and r.startswith("Unit.hs"):
                        break
                    body.append(r.strip())
                found.append((int(m.group(1) or m.group(2)), m.group(3).strip() or (body[0] if body else ""), "\n".join(body)))
        return found

    def judge(self, made, code, out, func, spec):
        def undecided(reason):
            return {"status": "inconclusive", "reason": reason, "translated_contract": made["translated"]}
        found = self.errors(out)
        if out.count(": error") + out.count("<no location info>") != len(found):
            rows = [x for x in out.split("\n") if "error" in x and not x.startswith("Unit.hs")]
            return undecided("LiquidHaskell gave no complete answer: %s" % (rows[0][:200] if rows else "unreadable errors"))
        if any("GHC-" in e[1] for e in found):
            e = next(e for e in found if "GHC-" in e[1])
            return undecided("the module written for LiquidHaskell did not compile (it offers only integer arithmetic, "
                             "comparisons, Bool and lists): %s" % re.sub(r"\s+", " ", e[2])[:200])
        mismatch = lambda e: "Liquid Type Mismatch" in e[1]
        ours = [e for e in found if not (made["where"].get(e[0]) == "apImpossible" and mismatch(e))]
        expected = len(found) - len(ours)
        if ours:
            said = []
            for line, what, body in ours:
                name = made["where"].get(line)
                got = re.search(r"([^\n]*\S)\n\|?\s*\^+", body)
                src = re.search(r"^%d \|\s*(.*)$" % line, body, re.M)
                s = "%s%s%s" % (what, " at `%s`" % src.group(1).strip()[:80] if src else "",
                                " (in %s, which it uses)" % name if name not in (func, None) else "")
                if s not in said:
                    said.append(s)
            return undecided("LiquidHaskell did not prove the function: %s. It gives no counterexample; the function may be "
                             "correct and need a contract on a function it uses or a `-- decreases:` comment%s" % (
                                 "; ".join(said)[:400], ". Int is 64 bits wide: every sum, difference and product must be "
                                 "shown to stay in range" if made["machine"] else ""))
        if expected != 1 or code != 1:
            return undecided("LiquidHaskell also accepts the impossible result `false` for this function: no input meets "
                             "its requires clauses, or it did not check the module, so nothing is proved")
        others = sorted(n for n in made["functions"] if n != func)
        claim = "for every input%s the function returns%s, without reaching a missing pattern, a call of error or a division by zero%s" % (
            " that meets the requires clauses" if spec.get("requires") else "",
            " and every ensures clause holds" if spec.get("ensures") else "",
            ", and no Int operation wraps" if made["machine"] else "")
        return {"status": "tool_proved", "terminates": True, "translated_contract": made["translated"], "claim": claim,
                "reason": "LiquidHaskell checked the function, termination included: %s%s. In the same run it refused the "
                          "result `false` for this function, as it must" % (claim, (
                              "; the definitions it uses (%s) were checked in the same run" % ", ".join(others)) if others else "")}


BACKEND = LiquidHaskell()
