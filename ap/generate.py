"""Validated contract lowering and standalone verifier inputs."""

import ast
import re

import z3

from .core import require
from .integers import formula

MAX = "(result == arg0 or result == arg1) and result >= arg0 and result >= arg1"
MIN = MAX.replace(">=", "<=")
DEFAULTS = {
    ("maximum", 2): MAX,
    ("max", 2): MAX,
    ("minimum", 2): MIN,
    ("min", 2): MIN,
    ("increment", 1): "result == arg0 + 1",
    ("decrement", 1): "result == arg0 - 1",
    ("absolute", 1): "result >= 0 and (result == arg0 or result == -arg0)",
    ("abs", 1): "result >= 0 and (result == arg0 or result == -arg0)",
    ("add", 2): "result == arg0 + arg1",
    ("subtract", 2): "result == arg0 - arg1",
    ("identity", 1): "result == arg0",
}


def validate(text, n):
    args = [z3.Int("a" + str(i)) for i in range(n)]
    r = z3.Int("r")
    prop = formula(text, args, r)
    # Require a feasible specification that actually constrains the return value.
    other = z3.Int("other")
    solver = z3.Solver()
    solver.set(timeout=500)
    solver.add(prop, z3.Not(z3.substitute(prop, (r, other))))
    require(
        solver.check() == z3.sat,
        "claim is contradictory, vacuous or independent of result",
    )
    return ast.parse(text, mode="eval").body


def emit(tree, names, language):
    py = language == ".py"
    env = {"result": "_" if py else r"\result"}
    env.update({f"arg{i}": k for i, k in enumerate(names)})

    def render(e):
        if isinstance(e, ast.Name):
            return env[e.id]
        if isinstance(e, ast.Constant):
            return str(e.value)
        if isinstance(e, ast.UnaryOp):
            return "(-" + render(e.operand) + ")"
        if isinstance(e, ast.BoolOp):
            conjunction = isinstance(e.op, ast.And)
            sep = (
                (" and " if conjunction else " or ")
                if py
                else (" && " if conjunction else " || ")
            )
            return "(" + sep.join(map(render, e.values)) + ")"
        if isinstance(e, ast.Compare):
            a, b, op = e.left, e.comparators[0], e.ops[0]
        else:
            a, b, op = e.left, e.right, e.op
        token = {
            ast.Lt: "<",
            ast.Gt: ">",
            ast.LtE: "<=",
            ast.GtE: ">=",
            ast.Eq: "==",
            ast.NotEq: "!=",
            ast.Add: "+",
            ast.Sub: "-",
        }[type(op)]
        return f"({render(a)} {token} {render(b)})"

    return render(tree)


def py_targets(src):
    try:
        mod = ast.parse(src)
    except SyntaxError:
        raise ValueError("Python parse failed") from None
    return [
        (f.name, [a.arg for a in f.args.args], f)
        for f in mod.body
        if isinstance(f, ast.FunctionDef)
    ]


def native_targets(src, suffix):
    # Scope is plain int functions. Refuse ambiguous lexing and existing annotations.
    if any(s in src for s in ("/*", "//", "#", "\\", '"', "'", "??", "%:", "@")):
        return []
    modifiers = (
        r"(?:(?:public|private|protected|static|final)\s+)*"
        if suffix == ".java"
        else r"(?:static\s+)?"
    )
    pat = (
        r"(?m)^[ \t]*"
        + modifiers
        + r"int\s+(\w+)\s*\((\s*int\s+\w+(?:\s*,\s*int\s+\w+)*\s*)\)\s*\{"
    )
    return [
        (m[1], [x.split()[-1] for x in m[2].split(",")], m.start())
        for m in re.finditer(pat, src, re.ASCII)
    ]


def wrapper(fn, n, condition):
    """Copy just an AST-checked pure function. Never import the project module."""
    a = fn.args
    require(
        not (
            fn.decorator_list
            or a.posonlyargs
            or a.kwonlyargs
            or a.defaults
            or a.vararg
            or a.kwarg
            or getattr(fn, "type_params", [])
        ),
        "complex Python signature",
    )
    require(
        all(
            t is None or isinstance(t, ast.Name) and t.id == "int"
            for t in [fn.returns] + [p.annotation for p in a.args]
        ),
        "requires bare int annotations",
    )
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    allowed = (
        ast.Return,
        ast.Assign,
        ast.If,
        ast.IfExp,
        ast.Name,
        ast.Load,
        ast.Store,
        ast.Constant,
        ast.UnaryOp,
        ast.USub,
        ast.UAdd,
        ast.Not,
        ast.BinOp,
        ast.Add,
        ast.Sub,
        ast.Mult,
        ast.Mod,
        ast.FloorDiv,
        ast.Compare,
        ast.Lt,
        ast.Gt,
        ast.LtE,
        ast.GtE,
        ast.Eq,
        ast.NotEq,
        ast.BoolOp,
        ast.And,
        ast.Or,
    )
    names = {p.arg for p in a.args}
    nodes = [node for line in body for node in ast.walk(line)]
    require(
        len(nodes) <= 300 and any(isinstance(x, ast.Return) for x in nodes),
        "unsupported function size or return",
    )
    for node in nodes:
        require(
            isinstance(node, allowed), "unsupported Python node " + type(node).__name__
        )
        if isinstance(node, ast.Assign):
            require(
                all(isinstance(t, ast.Name) for t in node.targets), "complex assignment"
            )
            names.update(t.id for t in node.targets)
        if isinstance(node, ast.Constant):
            require(
                type(node.value) is int and node.value.bit_length() <= 128,
                "non-integer literal",
            )
    require(
        all(node.id in names for node in nodes if isinstance(node, ast.Name)),
        "external reference",
    )
    require(fn.name not in ("ap_verify", "int"), "reserved name")
    # Generate normalized syntax, never interpolate arbitrary Python text.
    fn.body = body
    args = ", ".join(f"arg{i}: int" for i in range(n))
    inputs = ", ".join(f"arg{i}" for i in range(n))
    return (
        ast.unparse(fn)
        + f'\n\ndef ap_verify({args}) -> int:\n    """post: {condition}"""\n    return {fn.name}({inputs})\n'
    )


def harness(src, suffix, target, tree):
    symbol, names, loc = target
    if suffix == ".py":
        args = [f"arg{i}" for i in range(len(names))]
        return wrapper(loc, len(names), emit(tree, args, suffix))
    condition = emit(tree, names, suffix)
    annotation = (
        "/*@ ensures " + condition + "; */"
        if suffix == ".c"
        else "//@ ensures " + condition + ";"
    )
    return src[:loc] + annotation + "\n" + src[loc:]
