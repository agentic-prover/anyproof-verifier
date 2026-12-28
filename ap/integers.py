"""A shared symbolic backend for pure integer expressions only."""

import operator

import z3 as z

from .core import require

LO, HI = -(2**31), 2**31 - 1
OPS = {
    "+": operator.add,
    "-": operator.sub,
    "<": operator.lt,
    ">": operator.gt,
    "==": operator.eq,
    "<=": operator.le,
    ">=": operator.ge,
    "!=": operator.ne,
}


def fits(x):
    return z.And(x >= LO, x <= HI)


class Symbols:
    def __init__(self, names, c=False):
        require(1 <= len(names) <= 3 and len(set(names)) == len(names) and all(names))
        self.env = {n: z.Int("arg" + str(i)) for i, n in enumerate(names)}
        self.c = c
        self.safe = []
        self.count = 0

    def step(self):
        self.count += 1
        require(self.count <= 80)

    def combine(self, op, a, b, path):
        require(op in OPS and z.is_int(a) and z.is_int(b))
        value = OPS[op](a, b)
        if self.c:
            if z.is_bool(value):
                return z.If(value, 1, 0)
            self.safe.append(z.Implies(path, fits(value)))
        return value

    def finish(self, r, claims):
        require(z.is_int(r))
        args = list(self.env.values())

        def check(prop):
            s = z.Solver()
            s.set(timeout=150)
            if self.c:
                s.add(*map(fits, args))
            s.add(z.Not(prop))
            answer = s.check()
            obj = dict(
                status="proved"
                if answer == z.unsat
                else "refuted"
                if answer == z.sat
                else "unknown",
                solver="z3 " + z.get_version_string(),
                smt2=s.to_smt2(),
            )
            if answer == z.sat:
                m = s.model()
                obj["witness"] = {
                    k: m.eval(v, model_completion=True).as_long()
                    for k, v in self.env.items()
                }
                obj["model_result"] = m.eval(r, model_completion=True).as_long()
            return obj

        checks = {}
        info = dict(signature=list(self.env), checks=checks)
        if self.c:
            safety = check(z.And(*self.safe) if self.safe else z.BoolVal(True))
            safety.pop("model_result", None)
            checks["no signed overflow"] = dict(safety, required=True)
            if safety["status"] != "proved":
                return info
        props = {"result >= 0": r >= 0, "result in args": z.Or(*[r == a for a in args])}
        for i, a in enumerate(args):
            props[f"result >= arg{i}"] = r >= a
            props[f"result <= arg{i}"] = r <= a
        if len(args) == 2:
            a, b = args
            props.update(
                {
                    "maximum": r == z.If(a >= b, a, b),
                    "minimum": r == z.If(a <= b, a, b),
                    "sum": r == a + b,
                    "difference": r == a - b,
                }
            )
        if len(args) == 1:
            a = args[0]
            props.update(
                {
                    "absolute value": r == z.If(a >= 0, a, -a),
                    "increment": r == a + 1,
                    "identity": r == a,
                }
            )
        require(len(claims) <= 8)
        for claim in claims:
            props["ensure " + claim] = formula(claim, args, r)
        checks.update({k: check(p) for k, p in props.items()})
        return info


def formula(text, args, r):
    """Mathematical postconditions only. No eval, calls or program execution."""
    import ast

    require(
        len(text) <= 200 and text.isascii() and text.isprintable() and "#" not in text
    )
    env = {f"arg{i}": a for i, a in enumerate(args)}
    env["result"] = r

    def visit(e):
        if isinstance(e, ast.Name) and e.id in env:
            return env[e.id]
        if (
            isinstance(e, ast.Constant)
            and type(e.value) is int
            and e.value.bit_length() <= 128
        ):
            return z.IntVal(e.value)
        if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.USub):
            a = visit(e.operand)
            require(z.is_int(a))
            return -a
        if isinstance(e, ast.BinOp) and isinstance(e.op, (ast.Add, ast.Sub)):
            a, b = visit(e.left), visit(e.right)
            require(z.is_int(a) and z.is_int(b))
            return a + b if isinstance(e.op, ast.Add) else a - b
        if isinstance(e, ast.Compare) and len(e.ops) == 1:
            a, b = visit(e.left), visit(e.comparators[0])
            require(z.is_int(a) and z.is_int(b))
            op = {
                ast.Lt: "<",
                ast.Gt: ">",
                ast.LtE: "<=",
                ast.GtE: ">=",
                ast.Eq: "==",
                ast.NotEq: "!=",
            }[type(e.ops[0])]
            return OPS[op](a, b)
        if isinstance(e, ast.BoolOp):
            vs = list(map(visit, e.values))
            require(all(map(z.is_bool, vs)))
            return (z.And if isinstance(e.op, ast.And) else z.Or)(*vs)
        raise ValueError()

    try:
        prop = visit(ast.parse(text, mode="eval").body)
    except SyntaxError:
        raise ValueError() from None
    require(z.is_bool(prop))
    return prop
