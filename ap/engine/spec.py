"""The language-neutral clause language and its translation to AIR expressions.

Clauses are written over parameter names and ``result`` with mathematical
integers, so ``a + b`` in a clause never wraps. Syntax is a small Python-like
expression language:

    integers, True, False, parameter names, result
    + - * // %                 (floor division and modulus)
    == != < <= > >= and chains such as 0 <= i < n
    and, or, not, A ==> B, implies(A, B)
    len(a), a[i]               (element i counted from zero; no negative indexing)
    old(e)                     value of e at function entry
    nonnull(a)                 a is not the null reference or pointer
    forall(i, lo, hi, P)       for every integer i with lo <= i < hi
    exists(i, lo, hi, P)
    min(a, b), max(a, b), abs(a)
    tdiv(a, b), rem(a, b)      division rounding toward zero, and its remainder

In C, Java and Rust `universal.c_ops` turns what is written there into these forms: && || !, `/` and `%` into tdiv
and rem, all/any over a range into forall/exists.

In an ensures clause a parameter name denotes its value at entry; heap reads
denote the final heap unless wrapped in old().
"""
import unicodedata
import ast

from .ir import C, TRUE, is_map, map_keys


class SpecError(Exception):
    pass


def _split_implies(text):
    depth = 0
    i = 0
    while i < len(text) - 2:
        ch = text[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif depth == 0 and text.startswith("==>", i):
            return text[:i], text[i + 3:]
        i += 1
    return None


def _env(fn, local):
    if not local:
        return {p: t for p, t in fn.params}
    return {v: t for v, t in fn.vars.items() if not v.startswith("$")}


def parse(text, fn, local=False):
    """Parse a clause for function ``fn``. Returns a boolean AIR expression.
    With ``local`` the clause may also mention local variables (loop invariants)."""
    e, k = _parse(text, _env(fn, local), fn.ret, ())
    if k != "bool":
        raise SpecError("clause is not a condition: " + text)
    return e


def parse_int(text, fn, local=False):
    e, k = _parse(text, _env(fn, local), fn.ret, ())
    if k != "int":
        raise SpecError("expected an integer expression: " + text)
    return e


def _parse(text, env, ret, bound):
    sp = _split_implies(text)
    if sp:
        a, ka = _parse(sp[0], env, ret, bound)
        b, kb = _parse(sp[1], env, ret, bound)
        if ka != "bool" or kb != "bool":
            raise SpecError("==> needs conditions on both sides")
        return ("implies", a, b), "bool"
    try:
        tree = ast.parse(text.strip(), mode="eval").body
    except SyntaxError as exc:
        raise SpecError("cannot parse clause %r: %s" % (unicodedata.normalize("NFKC", text), exc.msg))
    return _conv(tree, env, ret, tuple(bound), False)


def _kind(ty):
    return {"int": "int", "bv": "int", "bool": "bool", "ref": "ref", "str": "str"}.get(ty.kind)


def _conv(n, env, ret, bound, old):
    def go(x):
        return _conv(x, env, ret, bound, old)

    def want(x, kind):
        e, k = go(x)
        if k != kind:
            raise SpecError("expected %s in %s" % (kind, ast.unparse(x)))
        return e

    if isinstance(n, ast.Constant):
        if isinstance(n.value, bool):
            return C(n.value), "bool"
        if isinstance(n.value, int):
            return C(n.value), "int"
        if isinstance(n.value, str) and all(ord(c) <= 0x2FFFF for c in n.value):
            return C(n.value), "str"
        raise SpecError("unsupported constant " + repr(n.value))
    if isinstance(n, ast.Name):
        if n.id in bound:
            return ("var", n.id), "int"
        if n.id == "result":
            if ret.kind == "void":
                raise SpecError("result used for a function without a result")
            return ("var", "$result"), _kind(ret)
        if n.id in env:
            k = _kind(env[n.id])
            return (("oldvar", n.id) if old else ("var", n.id)), k
        raise SpecError("unknown name " + n.id)
    if isinstance(n, ast.BinOp):
        ops = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.FloorDiv: "fdiv", ast.Mod: "fmod"}
        if type(n.op) not in ops:
            raise SpecError("operator not available in clauses: " + ast.unparse(n))
        if isinstance(n.op, ast.Add):
            (a, ka), (b, kb) = go(n.left), go(n.right)
            if ka == kb == "str":
                return ("scat", a, b), "str"
        return (ops[type(n.op)], want(n.left, "int"), want(n.right, "int")), "int"
    if isinstance(n, ast.UnaryOp):
        if isinstance(n.op, ast.Not):
            return ("not", want(n.operand, "bool")), "bool"
        if isinstance(n.op, ast.USub):
            return ("neg", want(n.operand, "int")), "int"
        raise SpecError("operator not available in clauses: " + ast.unparse(n))
    if isinstance(n, ast.BoolOp):
        k = "and" if isinstance(n.op, ast.And) else "or"
        out = want(n.values[0], "bool")
        for v in n.values[1:]:
            out = (k, out, want(v, "bool"))
        return out, "bool"
    if isinstance(n, ast.Compare):
        ops = {ast.Eq: "eq", ast.NotEq: "ne", ast.Lt: "lt", ast.LtE: "le", ast.Gt: "gt", ast.GtE: "ge"}
        operands = [n.left] + list(n.comparators)
        vals = [go(o) for o in operands]
        out = None
        for (o, (a, ka), (b, kb)), right in zip(zip(n.ops, vals, vals[1:]), operands[1:]):
            if isinstance(o, (ast.In, ast.NotIn)):
                part = None
                if ka == kb == "str":
                    part = ("sin", a, b)
                elif kb == "ref" and isinstance(right, ast.Name):
                    ty = ret if right.id == "result" else env[right.id]
                    if is_map(ty) and _kind(ty.elem.parts[0]) == ka:
                        part = (("oldload" if old else "load"), map_keys(ty.elem)[0], b, a)
                if part is None:
                    raise SpecError("membership not available in clauses: " + ast.unparse(n))
                part = ("not", part) if isinstance(o, ast.NotIn) else part
                out = part if out is None else ("and", out, part)
                continue
            if ka == kb == "str" and type(o) in ops:
                op = ops[type(o)]
                part = ((op, a, b) if op == "eq" else ("not", ("eq", a, b)) if op == "ne" else
                        ("slt" if op in ("lt", "gt") else "sle",) + ((a, b) if op in ("lt", "le") else (b, a)))
                out = part if out is None else ("and", out, part)
                continue
            if {ka, kb} == {"int", "bool"} and type(o) in (ast.Eq, ast.NotEq):
                # a number compared with a condition: the condition counts as 1 when it holds and
                # 0 otherwise, which is what C computes and what Python's == says of True and 1
                a = ("ite", a, C(1), C(0)) if ka == "bool" else a
                b = ("ite", b, C(1), C(0)) if kb == "bool" else b
                ka = kb = "int"
            if type(o) not in ops or ka != kb or ka == "ref" or (ka == "bool" and type(o) not in (ast.Eq, ast.NotEq)):
                raise SpecError("comparison not available in clauses: " + ast.unparse(n))
            part = (ops[type(o)], a, b)
            if ka == "bool" and part[0] == "ne":
                part = ("not", ("eq", a, b))
            out = part if out is None else ("and", out, part)
        return out, "bool"
    if isinstance(n, ast.IfExp):
        c = want(n.test, "bool")
        a, ka = go(n.body)
        b, kb = go(n.orelse)
        if ka != kb:
            raise SpecError("branches of different kinds: " + ast.unparse(n))
        return ("ite", c, a, b), ka
    if isinstance(n, ast.Subscript):
        r, k = go(n.value)
        if k == "str":
            return ("sat", r, want(n.slice, "int")), "str"
        if k != "ref" or not isinstance(n.value, ast.Name):
            raise SpecError("only parameters and result can be indexed: " + ast.unparse(n))
        ty = ret if n.value.id == "result" else env[n.value.id]
        if is_map(ty):
            key, kk = go(n.slice)
            if kk != _kind(ty.elem.parts[0]):
                raise SpecError("key of the wrong kind: " + ast.unparse(n))
            return (("oldload" if old else "load"), map_keys(ty.elem)[1], r, key), _kind(ty.elem.parts[1])
        i = want(n.slice, "int")
        return (("oldload" if old else "load"), ty.elem.key, r, i), _kind(ty.elem)
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
        f, a = n.func.id, n.args
        if f == "len" and len(a) == 1:
            r, k = go(a[0])
            if k == "str":
                return ("slen", r), "int"
            if k != "ref":
                raise SpecError("len of something that is not a sequence")
            return (("oldlen" if old else "len"), r), "int"
        if f == "nonnull" and len(a) == 1:
            return ("ne", want(a[0], "ref"), C(0)), "bool"
        if f == "old" and len(a) == 1:
            return _conv(a[0], env, ret, bound, True)
        if f == "implies" and len(a) == 2:
            return ("implies", want(a[0], "bool"), want(a[1], "bool")), "bool"
        if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
            v = a[0].id
            if v in env or v == "result":
                raise SpecError("bound variable %s shadows a parameter" % v)
            lo, hi = want(a[1], "int"), want(a[2], "int")
            body, k = _conv(a[3], env, ret, bound + (v,), old)
            if k != "bool":
                raise SpecError("quantifier body is not a condition")
            return (f, v, lo, hi, body), "bool"
        if f in ("min", "max") and len(a) == 2:
            x, y = want(a[0], "int"), want(a[1], "int")
            return ("ite", ("le", x, y) if f == "min" else ("ge", x, y), x, y), "int"
        if f == "abs" and len(a) == 1:
            x = want(a[0], "int")
            return ("ite", ("lt", x, C(0)), ("neg", x), x), "int"
        if f in ("tdiv", "rem") and len(a) == 2:
            # division rounding toward zero and its remainder, as C, Java and Rust compute them;
            # // and % in clauses round down, as Python does
            return ("tdiv" if f == "tdiv" else "trem", want(a[0], "int"), want(a[1], "int")), "int"
    raise SpecError("not available in clauses: " + ast.unparse(n))


_BIN = {"add": "+", "sub": "-", "mul": "*", "fdiv": "//", "fmod": "%", "tdiv": "/", "trem": "rem",
        "eq": "==", "ne": "!=", "lt": "<", "le": "<=", "gt": ">", "ge": ">=", "and": "and", "or": "or",
        "implies": "==>"}


def show(e):
    """Render an AIR expression as clause text for reports."""
    k = e[0]
    if k == "const":
        return repr(e[1]) if isinstance(e[1], str) else str(e[1])
    if k == "slen":
        return "len(%s)" % show(e[1])
    if k == "sat":
        return "%s[%s]" % (show(e[1]), show(e[2]))
    if k == "scat":
        return "(%s + %s)" % (show(e[1]), show(e[2]))
    if k == "sin":
        return "(%s in %s)" % (show(e[1]), show(e[2]))
    if k in ("slt", "sle"):
        return "(%s %s %s)" % (show(e[1]), "<" if k == "slt" else "<=", show(e[2]))
    if k == "var":
        return "result" if e[1] == "$result" else e[1]
    if k == "oldvar":
        return "old(%s)" % e[1]
    if k == "prevar":
        return "at_loop_entry(%s)" % e[1]
    if k in _BIN:
        return "(%s %s %s)" % (show(e[1]), _BIN[k], show(e[2]))
    if k == "neg":
        return "-" + show(e[1])
    if k == "not":
        return "not " + show(e[1])
    if k == "ite":
        return "(%s if %s else %s)" % (show(e[2]), show(e[1]), show(e[3]))
    if k == "load" and e[1].startswith("mh:"):
        return "(%s in %s)" % (show(e[3]), show(e[2]))
    if k == "load":
        return "%s[%s]" % (show(e[2]), show(e[3]))
    if k == "oldload":
        return "old(%s[%s])" % (show(e[2]), show(e[3]))
    if k == "len":
        return "len(%s)" % show(e[1])
    if k == "oldlen":
        return "old(len(%s))" % show(e[1])
    if k in ("forall", "exists"):
        return "%s(%s, %s, %s, %s)" % (k, e[1], show(e[2]), show(e[3]), show(e[4]))
    if k == "wrap":
        return "wrap%s%d(%s)" % ("i" if e[2] else "u", e[1], show(e[3]))
    if k == "pow2":
        return "2**%s" % show(e[1])
    return str(e)


def subst(e, mapping):
    """Replace sub-expressions according to ``mapping`` (expr -> expr)."""
    if e in mapping:
        return mapping[e]
    if not isinstance(e, tuple):
        return e
    return tuple(subst(x, mapping) if isinstance(x, tuple) else x for x in e)


def subterms(e):
    yield e
    for x in e[1:]:
        if isinstance(x, tuple):
            yield from subterms(x)
