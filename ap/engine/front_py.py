"""Python frontend: parses functions and methods into the structured tree.

Only syntax is handled here. Semantics are assigned in lower.py. Anything the
engine does not model precisely becomes an explicit opaque node,
("opq", what, subexpressions, may_raise, may_modify_lists, result), which the
lowering turns into an arbitrary value plus a recorded assumption.
"""
import ast

from .ir import INT, BOOL, VOID, STR, ref, mapping

BIN = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/", ast.FloorDiv: "//", ast.Mod: "%",
       ast.BitAnd: "&", ast.BitOr: "|", ast.BitXor: "^", ast.LShift: "<<", ast.RShift: ">>"}
CMP = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}


class Skip(Exception):
    pass


def ty(node):
    if node is None:
        return None
    if isinstance(node, ast.Constant) and node.value is None:
        return VOID
    if isinstance(node, ast.Name):
        return {"int": INT, "bool": BOOL, "str": STR}.get(node.id)
    if (isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name) and node.value.id in ("dict", "Dict")
            and isinstance(node.slice, ast.Tuple) and len(node.slice.elts) == 2):
        k, v = ty(node.slice.elts[0]), ty(node.slice.elts[1])
        return mapping(k, v) if k in (INT, STR) and v in (INT, BOOL, STR) else None
    if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name) and node.value.id in ("list", "List"):
        inner = ty(node.slice)
        return ref(inner) if inner in (INT, BOOL) else None
    return None


def has_call(node):
    return any(isinstance(n, ast.Call) for n in ast.walk(node))


def opq(what, subs, raises=True, heap=True, res="obj"):
    return ("opq", what, list(subs), raises, heap, res)


def label(node, limit=40):
    try:
        text = ast.unparse(node)
    except Exception:
        text = type(node).__name__
    return text if len(text) <= limit else text[:limit - 3] + "..."


def expr(n):
    if isinstance(n, ast.Constant):
        if isinstance(n.value, bool):
            return ("bool", n.value)
        if isinstance(n.value, int):
            return ("num", n.value, None)
        if isinstance(n.value, str) and len(n.value) <= 200 and all(ord(c) <= 0x2FFFF for c in n.value):
            return ("str", n.value)
        return ("constobj", type(n.value).__name__ + ":" + repr(n.value)[:200])
    if isinstance(n, ast.Name):
        return ("name", n.id)
    if isinstance(n, ast.BinOp):
        if isinstance(n.op, ast.Mult):
            for lst, cnt in ((n.left, n.right), (n.right, n.left)):
                if isinstance(lst, ast.List) and len(lst.elts) == 1 and isinstance(lst.elts[0], ast.Constant):
                    v = lst.elts[0].value
                    if v is False or (v == 0 and isinstance(v, int)):
                        return ("alloc", BOOL if v is False else INT, expr(cnt))
        if type(n.op) not in BIN:
            return opq("operator " + type(n.op).__name__, [expr(n.left), expr(n.right)], True, False)
        return ("bin", BIN[type(n.op)], expr(n.left), expr(n.right))
    if isinstance(n, ast.UnaryOp):
        op = {ast.USub: "-", ast.UAdd: "+", ast.Not: "!", ast.Invert: "~"}[type(n.op)]
        return ("un", op, expr(n.operand))
    if isinstance(n, ast.BoolOp):
        k = "and" if isinstance(n.op, ast.And) else "or"
        out = expr(n.values[0])
        for v in n.values[1:]:
            out = (k, out, expr(v))
        return out
    if isinstance(n, ast.Compare):
        operands = [n.left] + list(n.comparators)
        if (len(n.ops) == 1 and isinstance(n.ops[0], (ast.Is, ast.IsNot))
                and isinstance(operands[1], ast.Constant) and operands[1].value is None):
            return ("isnone", expr(n.left), isinstance(n.ops[0], ast.IsNot))
        if len(n.ops) == 1 and isinstance(n.ops[0], (ast.In, ast.NotIn)):
            return ("in", expr(n.left), expr(operands[1]), isinstance(n.ops[0], ast.NotIn), label(n))
        if any(type(o) not in CMP for o in n.ops):
            may_raise = any(not isinstance(o, (ast.Is, ast.IsNot)) for o in n.ops)
            return opq("comparison " + label(n), [expr(o) for o in operands], may_raise, False, "bool")
        if len(operands) > 2 and any(has_call(o) for o in operands[1:-1]):
            # The middle operand must be evaluated once; keep the whole chain unmodelled.
            return opq("comparison " + label(n), [expr(o) for o in operands], True, False, "bool")
        parts = [("cmp", CMP[type(o)], expr(a), expr(b)) for o, a, b in zip(n.ops, operands, operands[1:])]
        out = parts[0]
        for p in parts[1:]:
            out = ("and", out, p)
        return out
    if isinstance(n, ast.IfExp):
        return ("cond", expr(n.test), expr(n.body), expr(n.orelse))
    if isinstance(n, ast.Subscript):
        if isinstance(n.slice, ast.Slice):
            if n.slice.step is None:
                lo, hi = n.slice.lower, n.slice.upper
                return ("slice", expr(n.value), None if lo is None else expr(lo), None if hi is None else expr(hi),
                        label(n))
            parts = [expr(p) for p in (n.slice.lower, n.slice.upper, n.slice.step) if p is not None]
            return opq("slice " + label(n), [expr(n.value)] + parts, True, False)
        if isinstance(n.slice, ast.Tuple):
            return opq("subscript " + label(n), [expr(n.value)] + [expr(x) for x in n.slice.elts
                                                                   if not isinstance(x, (ast.Slice, ast.Starred))], True, False)
        return ("index", expr(n.value), expr(n.slice))
    if isinstance(n, ast.Call):
        plain = isinstance(n.func, ast.Name) and not n.keywords and not any(isinstance(a, ast.Starred) for a in n.args)
        if plain and n.func.id == "len" and len(n.args) == 1:
            return ("len", expr(n.args[0]))
        if plain:
            return ("call", n.func.id, [expr(a) for a in n.args])
        if isinstance(n.func, ast.Attribute) and not n.keywords and not any(isinstance(a, ast.Starred) for a in n.args):
            return ("mcall", n.func.attr, expr(n.func.value), [expr(a) for a in n.args], label(n.func))
        subs = []
        if isinstance(n.func, ast.Attribute):
            subs.append(expr(n.func.value))
        elif not isinstance(n.func, ast.Name):
            subs.append(expr(n.func))
        subs += [expr(a.value if isinstance(a, ast.Starred) else a) for a in n.args]
        subs += [expr(k.value) for k in n.keywords]
        return opq("call to " + label(n.func), subs, True, True)
    if isinstance(n, ast.Attribute):
        return ("attr", expr(n.value), n.attr)
    if isinstance(n, ast.List) and not any(isinstance(x, ast.Starred) for x in n.elts):
        return ("list", [expr(x) for x in n.elts])
    if isinstance(n, (ast.List, ast.Tuple, ast.Set)):
        starred = any(isinstance(x, ast.Starred) for x in n.elts)
        if isinstance(n, ast.Tuple) and not starred:
            return ("tuple", [expr(x) for x in n.elts])
        return opq("display " + label(n, 24), [expr(x.value if isinstance(x, ast.Starred) else x) for x in n.elts],
                   starred or isinstance(n, ast.Set), False)
    if isinstance(n, ast.Dict) and n.keys and None not in n.keys:
        return ("dict", [(expr(k), expr(v)) for k, v in zip(n.keys, n.values)], "display " + label(n, 24))
    if isinstance(n, ast.Dict):
        return opq("display " + label(n, 24), [expr(x) for x in list(n.keys) + list(n.values) if x is not None],
                   True, False)
    if isinstance(n, ast.JoinedStr):
        plain = all(v.format_spec is None and v.conversion == -1 for v in n.values if isinstance(v, ast.FormattedValue))
        return ("fstr", [expr(v.value) for v in n.values if isinstance(v, ast.FormattedValue)], plain)
    if isinstance(n, ast.Lambda):
        return opq("lambda", [], False, False)
    if isinstance(n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
        return opq("comprehension " + label(n, 30), [expr(n.generators[0].iter)], True, True)
    raise Skip("expression " + type(n).__name__)


def target(n):
    if isinstance(n, ast.Name):
        return ("name", n.id)
    if isinstance(n, ast.Subscript) and not isinstance(n.slice, (ast.Slice, ast.Tuple)):
        return ("index", expr(n.value), expr(n.slice))
    if isinstance(n, ast.Attribute):
        return ("attrset", expr(n.value), n.attr)
    if isinstance(n, ast.Subscript):
        return ("attrset", expr(n.value), "[slice]")
    raise Skip("assignment target " + type(n).__name__)


def flat_targets(n):
    if isinstance(n, (ast.Tuple, ast.List)):
        out = []
        for x in n.elts:
            out += flat_targets(x.value if isinstance(x, ast.Starred) else x)
        return out
    return [target(n)]


def assign(t, value, line, out):
    """Assign an already-built value expression to one target."""
    if isinstance(t, (ast.Tuple, ast.List)):
        flat = all(isinstance(x, ast.Name) for x in t.elts)
        out.append(("unpack", flat_targets(t), value, line, flat))
        return
    tg = target(t)
    if tg[0] == "attrset":
        out.append(("opqstore", "assignment to " + label(t), [tg[1], value], line))
    else:
        out.append(("assign", tg, value, line, False))


def stmt(n, out):
    line = n.lineno
    try:
        if isinstance(n, ast.Assign):
            t = n.targets[0]
            simple_swap = (len(n.targets) == 1 and isinstance(t, ast.Tuple) and isinstance(n.value, ast.Tuple)
                           and len(t.elts) == len(n.value.elts)
                           and not any(isinstance(x, (ast.Starred, ast.Tuple, ast.List, ast.Attribute))
                                       for x in t.elts + n.value.elts))
            if simple_swap:
                names = ["$u%d_%d" % (line, i) for i in range(len(t.elts))]
                for nm, v in zip(names, n.value.elts):
                    out.append(("assign", ("name", nm), expr(v), line, False))
                for nm, tg in zip(names, t.elts):
                    out.append(("assign", target(tg), ("name", nm), line, False))
            elif len(n.targets) == 1:
                assign(t, expr(n.value), line, out)
            else:
                tmp = "$m%d" % line
                out.append(("assign", ("name", tmp), expr(n.value), line, False))
                for t in n.targets:
                    assign(t, ("name", tmp), line, out)
        elif isinstance(n, ast.AnnAssign):
            if n.value is not None:
                made = ty(n.annotation)
                empty = isinstance(n.value, ast.Dict) and not n.value.keys
                if empty and made is not None and made.kind == "ref" and made.elem.kind == "map":
                    assign(n.target, ("newmap", made), line, out)
                else:
                    assign(n.target, expr(n.value), line, out)
        elif isinstance(n, ast.AugAssign):
            t = target(n.target)
            if type(n.op) not in BIN:
                value = opq("operator " + type(n.op).__name__, [expr(n.target), expr(n.value)], True, False)
            else:
                value = ("bin", BIN[type(n.op)], t if t[0] != "attrset" else expr(n.target), expr(n.value))
            if t[0] == "attrset":
                out.append(("opqstore", "update of " + label(n.target), [t[1], value], line))
            else:
                out.append(("assign", t, value, line, True))
        elif isinstance(n, ast.If):
            out.append(("if", expr(n.test), block(n.body), block(n.orelse), line))
        elif isinstance(n, ast.While):
            if n.orelse:
                raise Skip("while-else")
            out.append(("loop", expr(n.test), block(n.body), [], line, False))
        elif isinstance(n, ast.For):
            if n.orelse:
                raise Skip("for-else")
            it = n.iter
            ranged = (isinstance(n.target, ast.Name) and isinstance(it, ast.Call) and isinstance(it.func, ast.Name)
                      and it.func.id == "range" and not it.keywords
                      and not any(isinstance(a, ast.Starred) for a in it.args))
            if ranged:
                a = it.args
                step = 1
                if len(a) == 3:
                    s = a[2]
                    if isinstance(s, ast.UnaryOp) and isinstance(s.op, ast.USub) and isinstance(s.operand, ast.Constant):
                        step = -s.operand.value
                    elif isinstance(s, ast.Constant):
                        step = s.value
                    else:
                        raise Skip("range with a non-constant step")
                    if not isinstance(step, int) or isinstance(step, bool) or step == 0:
                        raise Skip("range step")
                if not 1 <= len(a) <= 3:
                    raise Skip("range arguments")
                lo = ("num", 0, None) if len(a) == 1 else expr(a[0])
                hi = expr(a[0] if len(a) == 1 else a[1])
                out.append(("pyrange", n.target.id, lo, hi, step, block(n.body), line))
            elif isinstance(n.target, ast.Name):
                some = (isinstance(it, (ast.Tuple, ast.List)) and it.elts
                        and not any(isinstance(x, ast.Starred) for x in it.elts))
                out.append(("each", n.target.id, expr(it), block(n.body), line, None, bool(some)))
            else:
                tmp = "$e%d" % line
                body = [("unpack", flat_targets(n.target), ("name", tmp), line)] + block(n.body)
                out.append(("each", tmp, expr(it), body, line))
        elif isinstance(n, ast.With):
            for item in n.items:
                entered = opq("with " + label(item.context_expr), [expr(item.context_expr)], True, False)
                if item.optional_vars is None:
                    out.append(("expr", entered, line))
                else:
                    assign(item.optional_vars, entered, line, out)
            for s in n.body:
                stmt(s, out)
        elif isinstance(n, ast.Try):
            for part in n.finalbody:
                if any(isinstance(x, (ast.Return, ast.Break, ast.Continue)) for x in ast.walk(part)):
                    raise Skip("finally block that returns, breaks or continues")
            handlers = []
            for h in n.handlers:
                if h.type is None:
                    types = None
                else:
                    items = h.type.elts if isinstance(h.type, ast.Tuple) else [h.type]
                    types = [x.id if isinstance(x, ast.Name) else "?" + label(x) for x in items]
                handlers.append((types, h.name, block(h.body)))
            out.append(("try", block(n.body), handlers, block(n.orelse), block(n.finalbody), line))
        elif isinstance(n, ast.Delete):
            targets = list(n.targets)
            while any(isinstance(t, (ast.Tuple, ast.List)) for t in targets):
                targets = [x for t in targets for x in (t.elts if isinstance(t, (ast.Tuple, ast.List)) else [t])]
            for t in targets:
                if isinstance(t, ast.Name):
                    raise Skip("del of a local name")
                out.append(("opqstore", "deletion of " + label(t), [expr(t.value)], line))
        elif isinstance(n, ast.Return):
            none = n.value is None or (isinstance(n.value, ast.Constant) and n.value.value is None)
            out.append(("return", None if none else expr(n.value), line))
        elif isinstance(n, ast.Break):
            out.append(("break", line))
        elif isinstance(n, ast.Continue):
            out.append(("continue", line))
        elif isinstance(n, ast.Pass):
            pass
        elif isinstance(n, ast.Assert):
            out.append(("assert", expr(n.test), line))
        elif isinstance(n, ast.Raise):
            if n.exc is None:
                out.append(("raise", "raise:?", line))
                return
            e = n.exc.func if isinstance(n.exc, ast.Call) else n.exc
            name = e.id if isinstance(e, ast.Name) else e.attr if isinstance(e, ast.Attribute) else None
            if name is None:
                raise Skip("raise form")
            if isinstance(n.exc, ast.Call):
                args = [expr(a.value if isinstance(a, ast.Starred) else a) for a in n.exc.args]
                args += [expr(k.value) for k in n.exc.keywords]
                if args:
                    out.append(("expr", opq("exception arguments", args, False, False), line))
            out.append(("raise", "raise:" + name, line))
        elif isinstance(n, ast.Expr):
            if isinstance(n.value, ast.Constant):
                return
            out.append(("expr", expr(n.value), line))
        elif isinstance(n, (ast.Import, ast.ImportFrom)):
            names = [(a.asname or a.name).split(".")[0] for a in n.names]
            if "*" in names:
                raise Skip("star import inside a function")
            out.append(("bind", names, line, "import of " + ", ".join(names)))
        elif isinstance(n, (ast.FunctionDef, ast.ClassDef)):
            if any(isinstance(x, (ast.Nonlocal, ast.Global)) for x in ast.walk(n)):
                raise Skip("nested definition that rebinds outer names")
            out.append(("bind", [n.name], line, None))
        else:
            raise Skip("statement " + type(n).__name__)
    except Skip as e:
        out.append(("unsupported", str(e), line))


def block(nodes):
    out = []
    for n in nodes:
        stmt(n, out)
    return out


BLOCKED = (ast.Yield, ast.YieldFrom, ast.Await, ast.NamedExpr, ast.AsyncFor, ast.AsyncWith)


TESTED = (ast.If, ast.While, ast.IfExp, ast.Assert, ast.BoolOp, ast.UnaryOp, ast.Compare, ast.BinOp, ast.Return,
          ast.FormattedValue)


def only_tested(n, names):
    """Parameters this function never rebinds and only tests, compares, uses
    in arithmetic or returns: it never passes them on or reads through them."""
    keep = set(names)
    for parent in ast.walk(n):
        for child in ast.iter_child_nodes(parent):
            if isinstance(child, ast.Name) and child.id in keep:
                if not isinstance(child.ctx, ast.Load) or not isinstance(parent, TESTED):
                    keep.discard(child.id)
        if isinstance(parent, (ast.Global, ast.Nonlocal)):
            keep -= set(parent.names)
    return keep


INT_FROM_MATH = {"floor", "ceil", "gcd", "lcm", "isqrt", "comb", "perm", "factorial", "trunc"}


def float_names(n):
    """Names that may hold a float somewhere in the function: such a value is
    never treated as an int. Flow-insensitive, so it errs towards 'float'."""
    a = n.args
    names = {p.arg for p in a.posonlyargs + a.args + a.kwonlyargs
             if isinstance(p.annotation, ast.Name) and p.annotation.id == "float"}
    pos = a.posonlyargs + a.args
    for p, d in list(zip(pos[len(pos) - len(a.defaults):], a.defaults)) + list(zip(a.kwonlyargs, a.kw_defaults)):
        if isinstance(d, ast.Constant) and type(d.value) is float:
            names.add(p.arg)

    def is_float(e):
        if isinstance(e, ast.Constant):
            return type(e.value) is float
        if isinstance(e, ast.Name):
            return e.id in names
        if isinstance(e, ast.BinOp):
            return isinstance(e.op, ast.Div) or is_float(e.left) or is_float(e.right)
        if isinstance(e, ast.UnaryOp):
            return is_float(e.operand)
        if isinstance(e, ast.IfExp):
            return is_float(e.body) or is_float(e.orelse)
        if isinstance(e, ast.Call):
            f = e.func
            if isinstance(f, ast.Name):
                return f.id == "float" or (f.id in ("min", "max", "abs", "sum", "round") and
                                           any(is_float(x) for x in e.args) and not (f.id == "round" and len(e.args) == 1))
            return (isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name) and f.value.id == "math"
                    and f.attr not in INT_FROM_MATH)
        return False

    while True:
        before = len(names)
        for x in ast.walk(n):
            if isinstance(x, ast.Assign) and is_float(x.value):
                names |= {t.id for t in x.targets if isinstance(t, ast.Name)}
            elif isinstance(x, (ast.AugAssign, ast.AnnAssign)) and isinstance(x.target, ast.Name):
                if (x.value is not None and is_float(x.value)) or (
                        isinstance(x, ast.AugAssign) and isinstance(x.op, ast.Div)) or (
                        isinstance(x, ast.AnnAssign) and isinstance(x.annotation, ast.Name)
                        and x.annotation.id == "float"):
                    names.add(x.target.id)
        if len(names) == before:
            return names


def tuple_names(n, params):
    """Locals that only ever hold a tuple display of one length: every binding
    is ``name = (a, b, ...)``. Such a tuple is tracked component by component."""
    sizes, other = {}, set(params)
    for x in ast.walk(n):
        if isinstance(x, ast.Assign) and len(x.targets) == 1 and isinstance(x.targets[0], ast.Name) \
                and isinstance(x.value, ast.Tuple) and not any(isinstance(v, ast.Starred) for v in x.value.elts):
            sizes.setdefault(x.targets[0].id, set()).add(len(x.value.elts))
            x.targets[0]._tuple_binding = True
        elif isinstance(x, (ast.Global, ast.Nonlocal)):
            other |= set(x.names)
        elif isinstance(x, (ast.FunctionDef, ast.ClassDef, ast.Lambda)) and x is not n:
            other |= {y.id for y in ast.walk(x) if isinstance(y, ast.Name)}
            if not isinstance(x, ast.Lambda):
                other.add(x.name)
    for x in ast.walk(n):
        if isinstance(x, ast.Name) and not isinstance(x.ctx, ast.Load) and not getattr(x, "_tuple_binding", False):
            other.add(x.id)
        elif isinstance(x, ast.ExceptHandler) and x.name:
            other.add(x.name)
        elif isinstance(x, (ast.Import, ast.ImportFrom)):
            other |= {(a.asname or a.name).split(".")[0] for a in x.names}
    return {k: next(iter(v)) for k, v in sizes.items() if len(v) == 1 and k not in other}


READ_ONLY = {"len", "print", "sorted", "sum", "min", "max", "tuple", "set", "frozenset", "list", "any", "all",
             "enumerate", "zip", "str", "repr", "bool", "reversed"}


def private_dicts(n, params, kind=ast.Dict):
    """Locals bound once to a dict (or list) display and then only read,
    subscripted, tested for membership, measured, appended to or returned: no
    other code can reach such an object while the function runs."""
    made, uses = {}, {}
    for x in ast.walk(n):
        if isinstance(x, (ast.Assign, ast.AnnAssign)) and isinstance(x.value, kind) and not any(
                isinstance(v, ast.Starred) for v in getattr(x.value, "elts", [])):
            targets = x.targets if isinstance(x, ast.Assign) else [x.target]
            if len(targets) == 1 and isinstance(targets[0], ast.Name):
                made[targets[0].id] = made.get(targets[0].id, 0) + 1
                targets[0]._dict_binding = True
    bad = set(params)
    for parent in ast.walk(n):
        if isinstance(parent, ast.Call):
            parent.func._called = True
        if isinstance(parent, (ast.FunctionDef, ast.ClassDef, ast.Lambda)) and parent is not n:
            bad |= {y.id for y in ast.walk(parent) if isinstance(y, ast.Name)}
        if isinstance(parent, (ast.Global, ast.Nonlocal)):
            bad |= set(parent.names)
        for child in ast.iter_child_nodes(parent):
            if not isinstance(child, ast.Name) or child.id not in made:
                continue
            if not isinstance(child.ctx, ast.Load):
                if not getattr(child, "_dict_binding", False):
                    bad.add(child.id)
                continue
            ok = (isinstance(parent, ast.Subscript) and parent.value is child and not isinstance(parent.ctx, ast.Del)
                  and (isinstance(parent.ctx, ast.Load) or not isinstance(parent.slice, (ast.Slice, ast.Tuple)))) \
                or (isinstance(parent, ast.Call) and isinstance(parent.func, ast.Name) and parent.func.id in READ_ONLY
                    and child in parent.args) \
                or (isinstance(parent, ast.Call) and isinstance(parent.func, ast.Attribute)
                    and parent.func.attr == "join" and parent.args == [child]) \
                or (isinstance(parent, (ast.For, ast.comprehension)) and parent.iter is child) \
                or (kind is ast.List and isinstance(parent, ast.Attribute) and parent.attr == "append"
                    and getattr(parent, "_called", False)) \
                or (isinstance(parent, ast.Compare) and len(parent.ops) == 1 and parent.comparators[0] is child
                    and isinstance(parent.ops[0], (ast.In, ast.NotIn))) \
                or (isinstance(parent, ast.Call) and isinstance(parent.func, ast.Name) and parent.func.id == "len"
                    and parent.args == [child] and not parent.keywords) \
                or (isinstance(parent, ast.Attribute) and parent.attr == "get") \
                or isinstance(parent, (ast.Return, ast.FormattedValue)) \
                or (isinstance(parent, ast.Call) and isinstance(parent.func, ast.Name) and parent.func.id == "print"
                    and child in parent.args) \
                or (isinstance(parent, (ast.If, ast.While)) and parent.test is child) \
                or (isinstance(parent, ast.UnaryOp) and isinstance(parent.op, ast.Not))
            if not ok:
                bad.add(child.id)
    return sorted(k for k, c in made.items() if c == 1 and k not in bad)


def function(n, text, prefix=""):
    a = n.args
    reason = None
    for x in ast.walk(n):
        if isinstance(x, BLOCKED):
            reason = {"Yield": "generator", "YieldFrom": "generator", "NamedExpr": "assignment expression"}.get(
                type(x).__name__, "async construct")
            break
        if isinstance(x, ast.Lambda) and any(isinstance(y, ast.NamedExpr) for y in ast.walk(x)):
            reason = "assignment expression"
    body = [("unsupported", reason, n.lineno)] if reason else block(n.body)
    params = [(p.arg, ty(p.annotation)) for p in a.posonlyargs + a.args + a.kwonlyargs]
    params += [(p.arg, None) for p in (a.vararg, a.kwarg) if p is not None]
    stored = {x.id for x in ast.walk(n) if isinstance(x, ast.Name) and not isinstance(x.ctx, ast.Load)}
    stored |= {x.name for x in ast.walk(n) if isinstance(x, (ast.FunctionDef, ast.ClassDef)) and x is not n}
    return {"name": prefix + n.name, "params": params, "ret": ty(n.returns), "body": body, "line": n.lineno,
            "end_line": n.end_lineno, "source": ast.get_source_segment(text, n) or "",
            "decorated": bool(n.decorator_list) or bool(prefix) or bool(a.defaults or a.kw_defaults or a.vararg
                                                                         or a.kwarg or a.kwonlyargs),
            "locals": stored - {p for p, _ in params}, "floats": sorted(float_names(n)),
            "tuples": tuple_names(n, {p for p, _ in params}),
            "private": private_dicts(n, {p for p, _ in params}),
            "lists": private_dicts(n, {p for p, _ in params}, ast.List),
            "fixed": sorted(only_tested(n, {p for p, t in params if t is None} - stored))}


def parse(text):
    tree = ast.parse(text)
    funcs = []
    for n in tree.body:
        if isinstance(n, ast.FunctionDef):
            funcs.append(function(n, text))
        elif isinstance(n, ast.ClassDef):
            for m in n.body:
                if isinstance(m, ast.FunctionDef):
                    funcs.append(function(m, text, n.name + "."))
    return funcs
