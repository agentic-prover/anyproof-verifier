"""Lean 4: the declaration reader and the exact statement of a contract as a Lean proposition.
No test runner: AnyProof does not run Lean functions; toolplugins/lean.py proves them.

How a function and its contract are connected. The contract is written as comment clauses above
the definition, and the proof is a theorem of the file with the fixed name `<function>_spec`:

    -- requires: lo <= hi
    -- ensures: lo <= result && result <= hi
    def clamp (x lo hi : Int) : Int := if x < lo then lo else if x > hi then hi else x

    theorem clamp_spec (x lo hi : Int) (h : lo ≤ hi) :
        lo ≤ clamp x lo hi ∧ clamp x lo hi ≤ hi := by
      unfold clamp; split <;> (try split) <;> omega

From the clauses `Lean.claim` writes one definition, in a file of its own that imports nothing but
Lean's `Init`, so no notation, macro, instance or name of the user's file can change its meaning:

    def AnyProof.claim (ap_f : Int → Int → Int → Int) : Prop :=
      ∀ (x : Int) (lo : Int) (hi : Int), (lo ≤ hi) → ((lo ≤ ap_f x lo hi) ∧ (ap_f x lo hi ≤ hi))

What has to be proved is `AnyProof.claim clamp`. `clamp_spec` is accepted as it is when its
statement is this one up to definitional equality; the shape is: the parameters in order, one
hypothesis per requires clause, the conjunction of the ensures clauses.

What the reader returns (`functions`): every `def` and `abbrev`, with its name qualified by the
namespaces around it. The reader works on text and is not trusted: the checker compares the names
and types of the parameters with the compiled definition. Parameters that are implicit, that are
proofs, or that come from `variable`, and definitions written `def f : A → B | ...` without named
parameters, are not supported.

How a clause is printed. All arithmetic is in `Int`, which is the clause language's mathematical
integers:
  - types: Int, Nat, Bool, UInt8/16/32/64, Int8/16/32/64, and List and Array of these. A Nat x is
    `(x : Int)`, a UInt32 x is `(x.toNat : Int)`, an Int32 x is `x.toInt`: a clause never wraps and
    a subtraction never stops at 0, whatever the function itself does;
  - `//` and `%` are the floor quotient and remainder (`Int.fdiv`, `Int.fmod`; for a positive
    constant divisor Lean's `/` and `%`, which are the same there); `tdiv`, `rem` are `Int.tdiv`,
    `Int.tmod`;
  - operations without a value in the clause language have one in Lean (`x / 0 = 0`, an index out of
    range gives a default). For each of them the statement also demands that it does not occur:
    `b ≠ 0`, `0 ≤ i ∧ i < len`, in the place where it is evaluated (after the left side of `and`,
    `or`, `==>`, inside a quantifier's range). For a requires clause this must be PROVED from the
    clauses before it, never assumed. It is left out where it is plain from the clause itself: a
    constant divisor, `a[k]` under `forall(k, 0, len(a), ...)`, `a[k + 1]` under `len(a) - 1`;
  - `old(e)` in an ensures clause is `e`: a Lean function changes nothing.
Anything else (strings, floats, slices, a number compared with a truth value) is Unreadable.
"""
import ast
import random
import re
import time

from .. import langtest
from ..langtest import Unreadable

IDENT = r"[A-Za-z_][\w!?']*"
QUALIFIED = r"%s(?:\.%s)*" % (IDENT, IDENT)
SIGNED = {"Int%d" % b: b for b in (8, 16, 32, 64)}
UNSIGNED = {"UInt%d" % b: b for b in (8, 16, 32, 64)}
SCALARS = {"Int", "Nat", "Bool"} | set(SIGNED) | set(UNSIGNED)
# a parameter or bound variable with one of these names would change the printed statement
TAKEN = SCALARS | {"List", "Array", "Prop", "Type", "Sort", "AnyProof", "True", "False", "result"} | set(
    "if then else fun let in do have show from by at with match end def theorem where forall exists open "
    "section namespace variable universe import instance class structure inductive mutual example axiom "
    "deriving extends private protected noncomputable partial unsafe abbrev opaque set_option attribute "
    "local scoped infix infixl infixr prefix postfix notation macro syntax elab return for unless try catch "
    "finally nomatch nofun calc suffices this using export hiding renaming termination_by decreasing_by "
    "initialize suppress_compilation "
    "min max not and or id".split())
COMMAND = re.compile(
    r"(?<![\w.'!?«])(?:(namespace|section|end)\b[ \t]*(%s)?|(mutual)\b|(def|abbrev)\s+(%s))" % (QUALIFIED, QUALIFIED))


def blank(text):
    """The text with comments (they nest), strings, raw strings and character literals replaced by
    spaces; offsets are kept."""
    out, k, n = list(text), 0, len(text)

    def wipe(a, b):
        for j in range(a, b):
            if out[j] != "\n":
                out[j] = " "
    while k < n:
        two = text[k:k + 2]
        if two == "--":
            e = text.find("\n", k)
            e = n if e < 0 else e
        elif two == "/-":
            depth, e = 1, k + 2
            while e < n and depth:
                if text.startswith("/-", e):
                    depth, e = depth + 1, e + 2
                elif text.startswith("-/", e):
                    depth, e = depth - 1, e + 2
                else:
                    e += 1
        elif text[k] == '"':
            e = k + 1
            while e < n and text[e] != '"':
                e += 2 if text[e] == "\\" else 1
            e = min(e + 1, n)
        elif text[k] == "«":
            e = text.find("»", k)
            k = n if e < 0 else e + 1
            continue
        elif text[k].isalnum() or text[k] == "_":
            raw = re.compile(r'r(#*)"').match(text, k)
            if raw:
                e = text.find('"' + raw.group(1), raw.end())
                e = n if e < 0 else e + 1 + len(raw.group(1))
            else:
                k = re.compile(r"[\w'!?]+").match(text, k).end()
                continue
        elif text[k] == "'":
            c = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'").match(text, k)
            if not c:
                k += 1
                continue
            e = c.end()
        else:
            k += 1
            continue
        wipe(k, e)
        k = e
    return "".join(out)


def signature(quiet, k):
    """(parameters [(name, type or None)], result type or None) read from after a definition's name.
    A parameter that is not a plain explicit one has the type None."""
    params, n = [], len(quiet)
    while True:
        while k < n and quiet[k].isspace():
            k += 1
        if k >= n or quiet[k] not in "([{⦃":
            break
        depth, e = 0, k
        while e < n:
            depth += (quiet[e] in "([{⦃") - (quiet[e] in ")]}⦄")
            e += 1
            if depth == 0:
                break
        inner, plain = quiet[k + 1:e - 1], quiet[k] == "("
        names, colon, t = inner.partition(":")
        t = " ".join(t.split())
        if not colon or not names.split():
            params.append((" ".join(inner.split())[:40] or "_", None))
        else:
            params += [(x, t if plain and ":=" not in t and not t.startswith("=") else None) for x in names.split()]
        k = e
    m = re.compile(r":(?!=)\s*(.*?)\s*(?::=|\||\bwhere\b|\Z|\n\s*\n)", re.S).match(quiet, k)
    return params, " ".join(m.group(1).split()) if m and m.group(1) else None


def parse_type(t):
    """("", T) for a scalar, ("List", T) or ("Array", T) for a sequence, or None."""
    t = (t or "").strip()
    while t.startswith("(") and t.endswith(")"):
        t = t[1:-1].strip()
    if t in SCALARS:
        return ("", t)
    m = re.fullmatch(r"(List|Array)\s+\(?\s*(\w+)\s*\)?", t)
    return (m.group(1), m.group(2)) if m and m.group(2) in SCALARS else None


def limits(t):
    """The least and greatest value of an integer type (None: no limit)."""
    if t in SIGNED:
        return -(2 ** (SIGNED[t] - 1)), 2 ** (SIGNED[t] - 1) - 1
    if t in UNSIGNED:
        return 0, 2 ** UNSIGNED[t] - 1
    return (0 if t == "Nat" else None), None


def join(*conditions):
    """The conjunction of the conditions that are not None, or None."""
    held = [c for c in conditions if c]
    return None if not held else held[0] if len(held) == 1 else "(%s)" % " ∧ ".join(held)


def after(condition, d):
    """The demand `d` where it matters only if `condition` holds."""
    return "(%s → %s)" % (condition, d) if d else None


class Lean(langtest.Language):
    name = "lean"
    suffixes = (".lean",)
    needs = ()
    runs = False            # the reader serves the proof tools; there is no test runner
    file = "unit.lean"

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        quiet = blank(text)
        out, scopes = [], []
        for m in COMMAND.finditer(quiet):
            word, scope, mutual, _, name = m.groups()
            if word in ("namespace", "section"):
                for part in (scope or "").split("."):       # `namespace A.B` opens two
                    scopes.append(part if word == "namespace" else "")
            elif mutual:
                scopes.append("")
            elif word == "end":
                for _ in range(len(scope.split(".")) if scope else 1):
                    if scopes:
                        scopes.pop()
            else:
                full = name[len("_root_."):] if name.startswith("_root_.") else ".".join(
                    [s for s in scopes if s] + [name])
                params, ret = signature(quiet, m.end())
                row = quiet[quiet.rfind("\n", 0, m.start()) + 1:m.start()]
                out.append({"name": full, "line": quiet.count("\n", 0, m.start()) + 1, "params": params, "ret": ret,
                            "private": bool(re.search(r"\bprivate\b", row))})
        return out

    def kind(self, t):
        p = parse_type(t)
        if p is None:
            return None
        k = "bool" if p[1] == "Bool" else "int"
        return "list:" + k if p[0] else k

    # --- the harness of the test core: there is none -------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        raise Unreadable("AnyProof has no test runner for Lean; the method lean checks a proof of the contract")

    def command(self, path, work):
        raise Unreadable("AnyProof has no test runner for Lean")

    # --- the statement -------------------------------------------------------------------
    def claim(self, fn, spec):
        """The text of `AnyProof.claim` for a function of `functions` and its clauses. Unreadable
        when a clause or the signature cannot be stated exactly."""
        types = {}
        for p, t in fn["params"]:
            if parse_type(t) is None:
                raise Unreadable("the type of the parameter %s" % p)
            self.fresh(p, types)
            types[p] = parse_type(t)
        ret = parse_type(fn["ret"])
        if ret is None:
            raise Unreadable("the result type")
        show = lambda t: "%s %s" % t if t[0] else t[1]
        call = "(%s)" % " ".join(["ap_f"] + list(types)) if types else "ap_f"
        env = {"types": types, "result": None, "old": False}
        req = [self.truth(langtest.clause_tree(c), env, {}) for c in spec.get("requires", [])]
        env = {"types": types, "result": (call, ret), "old": True}
        ens = [self.truth(langtest.clause_tree(c), env, {}) for c in spec.get("ensures", [])]
        if not ens:
            raise Unreadable("no ensures clause")
        body = join(*[join(d, v) for v, d in ens])
        for v, d in reversed(req):
            body = "(%s → %s)" % (v, body)
            body = join(d, body)
        arrow = " → ".join([("(%s)" if t[0] else "%s") % show(t) for t in types.values()] + [show(ret)])
        binders = "∀ %s,\n    " % " ".join("(%s : %s)" % (p, show(t)) for p, t in types.items()) if types else ""
        return "def AnyProof.claim (ap_f : %s) : Prop :=\n  %s%s\n" % (arrow, binders, body)

    @staticmethod
    def fresh(name, *scopes):
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", name) or name == "_" or name in TAKEN or name.startswith("ap_"):
            raise Unreadable("the name %s" % name)
        if any(name in s for s in scopes):
            raise Unreadable("the name %s, which is used twice" % name)

    def truth(self, n, env, bound):
        code, t, d = self.pr(n, env, bound)
        if t != "bool":
            raise Unreadable("a number where a condition is needed")
        return code, d

    def number(self, n, env, bound):
        code, t, d = self.pr(n, env, bound)
        if t != "int":
            raise Unreadable("a value that is not an integer where a number is needed")
        return code, d

    @staticmethod
    def value(code, t):
        """A Lean value of a scalar type as a clause value: (code, "int" or "bool")."""
        if t == "Bool":
            return "(%s = true)" % code, "bool"
        if t == "Int":
            return code, "int"
        if t in SIGNED:
            return "(%s.toInt %s)" % (t, code), "int"
        return "((%s : Nat) : Int)" % (code if t == "Nat" else "%s.toNat %s" % (t, code)), "int"

    def typed(self, code, t):
        return (code, t) if t[0] else self.value(code, t[1])

    def pr(self, n, env, bound):
        """(code, type, demand): the type is "int" (code is an Int), "bool" (code is a Prop) or a
        pair (List or Array, element type); the demand is the condition under which every operation
        in the expression has a value, None when that is plain."""
        go = lambda x: self.pr(x, env, bound)
        truth = lambda x: self.truth(x, env, bound)
        num = lambda x: self.number(x, env, bound)
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return ("True" if n.value else "False"), "bool", None
            if type(n.value) is int:
                return "(%d : Int)" % n.value, "int", None
            raise Unreadable("a constant that is not an integer or a truth value")
        if isinstance(n, ast.Name):
            if n.id in bound:
                return self.typed(n.id, ("", bound[n.id][0])) + (None,)
            if n.id == "result":
                if env["result"] is None:
                    raise Unreadable("result in a requires clause")
                return self.typed(*env["result"]) + (None,)
            if n.id in env["types"]:
                return self.typed(n.id, env["types"][n.id]) + (None,)
            raise Unreadable("the name %s" % n.id)
        if isinstance(n, ast.BoolOp):
            code, d = truth(n.values[0])
            conj = isinstance(n.op, ast.And)
            for v in n.values[1:]:
                c, e = truth(v)
                d = join(d, after(code if conj else "(¬ %s)" % code, e))
                code = "(%s %s %s)" % (code, "∧" if conj else "∨", c)
            return code, "bool", d
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
            c, d = truth(n.operand)
            return "(¬ %s)" % c, "bool", d
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            if isinstance(n.operand, ast.Constant) and type(n.operand.value) is int:
                return "(-%d : Int)" % n.operand.value, "int", None
            c, d = num(n.operand)
            return "(-%s)" % c, "int", d
        if isinstance(n, ast.BinOp):
            if isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
                (a, d), (b, e) = num(n.left), num(n.right)
                return "(%s %s %s)" % (a, {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(n.op)], b), "int", join(d, e)
            if isinstance(n.op, (ast.FloorDiv, ast.Mod)):
                return self.divide("fdiv" if isinstance(n.op, ast.FloorDiv) else "fmod", n.left, n.right, env, bound)
        if isinstance(n, ast.Compare):
            terms = [go(x) for x in [n.left] + n.comparators]
            parts = [self.compare(op, terms[i], terms[i + 1]) for i, op in enumerate(n.ops)]
            return join(*parts), "bool", join(*[t[2] for t in terms])
        if isinstance(n, ast.Subscript) and not isinstance(n.slice, (ast.Slice, ast.Tuple)):
            xs, t, d = go(n.value)
            if not isinstance(t, tuple):
                raise Unreadable("an index into a value that is not a sequence")
            i, e = num(n.slice)
            if not self.within(n.slice, xs, bound):
                e = join(e, "((0 : Int) ≤ %s)" % i, "(%s < %s)" % (i, self.size(xs, t)))
            return self.value("(%s.getD %s (Int.toNat %s) %s)" % (t[0], xs, i, "false" if t[1] == "Bool" else "0"),
                              t[1]) + (join(d, e),)
        if isinstance(n, ast.IfExp):
            (c, d), a, b = truth(n.test), go(n.body), go(n.orelse)
            if a[1] != b[1]:
                raise Unreadable("a conditional expression with values of different types")
            d = join(d, after(c, a[2]), after("(¬ %s)" % c, b[2]))
            if a[1] == "bool":
                return "((%s → %s) ∧ ((¬ %s) → %s))" % (c, a[0], c, b[0]), "bool", d
            if re.search("[∀∃]", c):
                raise Unreadable("a conditional expression on a quantifier")
            return "(if %s then %s else %s)" % (c, a[0], b[0]), a[1], d
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            return self.named(n.func.id, n.args, env, bound)
        raise Unreadable("the form %s" % type(n).__name__)

    def named(self, f, a, env, bound):
        num = lambda x: self.number(x, env, bound)
        if f == "len" and len(a) == 1:
            xs, t, d = self.pr(a[0], env, bound)
            if not isinstance(t, tuple):
                raise Unreadable("the length of a value that is not a sequence")
            return self.size(xs, t), "int", d
        if f == "old" and len(a) == 1:
            if not env["old"]:
                raise Unreadable("old in a requires clause")
            return self.pr(a[0], env, bound)
        if f == "implies" and len(a) == 2:
            (p, d), (q, e) = self.truth(a[0], env, bound), self.truth(a[1], env, bound)
            return "(%s → %s)" % (p, q), "bool", join(d, after(p, e))
        if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
            return self.ranged(a[0].id, a[1], a[2], a[3], f == "forall", env, bound)
        if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(
                a[0].generators) == 1 and not a[0].generators[0].ifs and isinstance(a[0].generators[0].target, ast.Name):
            g, every = a[0].generators[0], f == "all"
            it, var = g.iter, g.target.id
            if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range" \
                    and len(it.args) in (1, 2) and not it.keywords:
                lo = it.args[0] if len(it.args) == 2 else ast.Constant(0)
                return self.ranged(var, lo, it.args[-1], a[0].elt, every, env, bound)
            xs, t, d = self.pr(it, env, bound)
            if not isinstance(t, tuple):
                raise Unreadable("a quantifier over a value that is not a sequence")
            self.fresh(var, env["types"], bound)
            c, e = self.truth(a[0].elt, env, dict(bound, **{var: (t[1], None)}))
            inside = "(%s ∈ %s)" % (var, xs)
            code = "(∀ (%s : %s), %s → %s)" if every else "(∃ (%s : %s), %s ∧ %s)"
            return code % (var, t[1], inside, c), "bool", join(
                d, "(∀ (%s : %s), %s → %s)" % (var, t[1], inside, e) if e else None)
        if f == "abs" and len(a) == 1:
            x, d = num(a[0])
            return "((Int.natAbs %s : Nat) : Int)" % x, "int", d
        if f in ("min", "max") and len(a) >= 2:
            xs = [num(x) for x in a]
            code = xs[0][0]
            for x, _ in xs[1:]:
                code = "(%s %s %s)" % (f, code, x)
            return code, "int", join(*[d for _, d in xs])
        if f in ("tdiv", "rem") and len(a) == 2:
            return self.divide(f, a[0], a[1], env, bound)
        raise Unreadable("the call of %s" % f)

    @staticmethod
    def size(xs, t):
        return "((%s %s : Nat) : Int)" % ("List.length" if t[0] == "List" else "Array.size", xs)

    @staticmethod
    def compare(op, a, b):
        kind = type(op)
        if kind in (ast.Eq, ast.NotEq):
            if a[1] != b[1]:
                raise Unreadable("a comparison of values of different types")
            eq = "(%s %s %s)" % (a[0], "↔" if a[1] == "bool" else "=", b[0])
            return eq if kind is ast.Eq else "(¬ %s)" % eq
        if kind in (ast.Lt, ast.LtE, ast.Gt, ast.GtE):
            if a[1] != "int" or b[1] != "int":
                raise Unreadable("an order comparison of values that are not integers")
            return "(%s %s %s)" % (a[0], {ast.Lt: "<", ast.LtE: "≤", ast.Gt: ">", ast.GtE: "≥"}[kind], b[0])
        if kind in (ast.In, ast.NotIn) and isinstance(b[1], tuple):
            code, t = Lean.value("ap_e", b[1][1])
            if t != a[1]:
                raise Unreadable("a membership test of a value of another type")
            c = "(%s ∈ %s)" % (a[0], b[0]) if b[1][1] == "Int" else "(∃ ap_e, ap_e ∈ %s ∧ (%s %s %s))" % (
                b[0], code, "↔" if t == "bool" else "=", a[0])
            return c if kind is ast.In else "(¬ %s)" % c
        raise Unreadable("the comparison %s" % kind.__name__)

    @staticmethod
    def shifted(n):
        """(variable, constant) of `k`, `k + c`, `k - c`; (None, 0) for anything else."""
        if isinstance(n, ast.Name):
            return n.id, 0
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub)) and isinstance(n.left, ast.Name) \
                and isinstance(n.right, ast.Constant) and type(n.right.value) is int:
            return n.left.id, n.right.value if isinstance(n.op, ast.Add) else -n.right.value
        return None, 0

    def within(self, index, xs, bound):
        """Whether the range of a bound variable alone shows that the index is in the sequence."""
        var, c = self.shifted(index)
        fact = bound.get(var, (None, None))[1]
        return bool(fact) and fact[0] == xs and c + fact[1] >= 0 and c <= fact[2]

    def ranged(self, var, lo, hi, body, every, env, bound):
        self.fresh(var, env["types"], bound)
        (a, d), (b, e) = self.number(lo, env, bound), self.number(hi, env, bound)
        # lo <= var < len(xs) - cut, with a constant lo: (xs, lo, cut)
        fact, cut, end = None, 0, hi
        if isinstance(hi, ast.BinOp) and isinstance(hi.op, ast.Sub) and isinstance(hi.right, ast.Constant) \
                and type(hi.right.value) is int:
            cut, end = hi.right.value, hi.left
        if isinstance(lo, ast.Constant) and type(lo.value) is int and isinstance(end, ast.Call) \
                and isinstance(end.func, ast.Name) and end.func.id == "len" and len(end.args) == 1:
            fact = (self.pr(end.args[0], env, bound)[0], lo.value, cut)
        c, inner = self.truth(body, env, dict(bound, **{var: ("Int", fact)}))
        inside = ("(%s ≤ %s)" % (a, var), "(%s < %s)" % (var, b))
        code = "(∀ (%s : Int), %s → %s → %s)" if every else "(∃ (%s : Int), %s ∧ %s ∧ %s)"
        return code % ((var,) + inside + (c,)), "bool", join(
            d, e, "(∀ (%s : Int), %s → %s → %s)" % ((var,) + inside + (inner,)) if inner else None)

    def divide(self, op, x, y, env, bound):
        (a, d), (b, e) = self.number(x, env, bound), self.number(y, env, bound)
        const = y.value if isinstance(y, ast.Constant) and type(y.value) is int else 0
        if const > 0 and op in ("fdiv", "fmod"):
            return "(%s %s %s)" % (a, "/" if op == "fdiv" else "%", b), "int", d
        code = "(%s %s %s)" % ({"fdiv": "Int.fdiv", "fmod": "Int.fmod", "tdiv": "Int.tdiv", "rem": "Int.tmod"}[op], a, b)
        return code, "int", join(d, e, None if const else "(%s ≠ (0 : Int))" % b)

    # --- an input that meets the requires clauses ------------------------------------------
    def example(self, fn, spec, text="", seconds=3.0):
        """{parameter: value} of an input that meets every requires clause, evaluated here with
        Python's integers, or None when none was found. A proof about no input says nothing."""
        types = [parse_type(t) for _, t in fn["params"]]
        names = [p for p, _ in fn["params"]]
        conditions = [compile(ast.fix_missing_locations(ast.Expression(Evaluable().visit(langtest.clause_tree(c)))),
                              "<requires>", "eval") for c in spec.get("requires", [])]
        pool = sorted({int(x) for x in re.findall(r"(?<![\w.])\d{1,20}(?![\w.])", " ".join(spec.get("requires", [])))} | {
            int(x) for x in re.findall(r"(?<![\w.])\d{1,6}(?![\w.])", text)})[:60]
        rng, stop = random.Random(20261228), time.time() + seconds

        def fit(v, t):
            if isinstance(v, bool):
                return v
            lo, hi = limits(t)
            return max(lo if lo is not None else v, min(hi if hi is not None else v, v))
        for turn in range(20000):
            if time.time() > stop:
                break
            values = []
            for c, t in types:
                if turn < 3:
                    v = bool(turn) if t == "Bool" else turn
                    v = [v] * turn if c else v
                else:
                    v = langtest.make(("list:" if c else "") + ("bool" if t == "Bool" else "int"), rng, pool)
                values.append(Row(fit(x, t) for x in v) if c else fit(v, t))
            scope = dict(HELPERS, **dict(zip(names, values)))
            try:
                if all(eval(c, scope) for c in conditions):
                    return {p: list(v) if isinstance(v, Row) else v for p, v in zip(names, values)}
            except (ValueError, ZeroDivisionError, OverflowError):
                continue
        return None


class Row(list):
    """A sequence whose index must be in range (Python's own also takes negative ones)."""

    def __getitem__(self, i):
        if not 0 <= i < len(self):
            raise ValueError("index")
        return list.__getitem__(self, i)


def span(lo, hi=None):
    lo, hi = (0, lo) if hi is None else (lo, hi)
    if hi - lo > 2000:
        raise ValueError("a long range")
    return range(lo, hi)


def tdiv(a, b):
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b > 0) else -q


HELPERS = {"__builtins__": {}, "len": len, "abs": abs, "min": min, "max": max, "all": all, "any": any, "range": span,
           "tdiv": tdiv, "rem": lambda a, b: a - b * tdiv(a, b)}


class Evaluable(ast.NodeTransformer):
    """A clause that `claim` has printed, as Python: only implies, forall and exists differ."""

    def visit_Call(self, n):
        self.generic_visit(n)
        f = n.func.id
        if f == "implies":
            return ast.BoolOp(ast.Or(), [ast.UnaryOp(ast.Not(), n.args[0]), n.args[1]])
        if f in ("forall", "exists"):
            g = ast.comprehension(ast.Name(n.args[0].id, ast.Store()), ast.Call(
                ast.Name("range", ast.Load()), [n.args[1], n.args[2]], []), [], 0)
            return ast.Call(ast.Name("all" if f == "forall" else "any", ast.Load()), [ast.GeneratorExp(n.args[3], [g])], [])
        return n


LANGUAGE = Lean()
