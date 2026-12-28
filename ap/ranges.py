"""Infer a clamp contract from a public name and explicit bound parameters."""
import ast
import z3
from . import contracts

RULE = ("For three explicit Python integers, select the ValueError branch exactly "
        "when lower > upper. Otherwise return the closest value in [lower, upper].")
SCOPE = ("Extracted body with standard min and max. Excludes omitted arguments, "
         "subclasses, floats and exception message evaluation.")
ORIGIN = "name heuristic; confirm intent"


def expression(node, env):
    if isinstance(node, ast.Name) and node.id in env:
        return env[node.id]
    if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
            and node.func.id in ("min", "max") and len(node.args) == 2 and not node.keywords):
        a, b = (expression(n, env) for n in node.args)
        return z3.If(a < b if node.func.id == "min" else a > b, a, b)
    raise ValueError("unsupported range expression")


def rebinds(tree, names):
    """True when the file could give any of these names a meaning other than the builtin."""
    for n in ast.walk(tree):
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and n.name in names:
            return True
        if isinstance(n, ast.Name) and n.id in names and not isinstance(n.ctx, ast.Load):
            return True
        if isinstance(n, ast.arg) and n.arg in names:
            return True
        if isinstance(n, (ast.Import, ast.ImportFrom)):
            if any((a.asname or a.name).split(".")[0] in names or a.name == "*" for a in n.names):
                return True
        if isinstance(n, (ast.Global, ast.Nonlocal)) and names.intersection(n.names):
            return True
        if isinstance(n, ast.ExceptHandler) and n.name in names:
            return True
        if isinstance(n, (ast.MatchAs, ast.MatchStar)) and n.name in names:
            return True
        if isinstance(n, ast.MatchMapping) and n.rest in names:
            return True
        # builtins or globals reached indirectly cannot be ruled out syntactically
        if isinstance(n, ast.Name) and n.id in ("builtins", "__builtins__", "globals", "exec", "eval", "setattr", "vars"):
            return True
    return False


def translate(fn):
    params = fn.args
    names = [a.arg for a in params.posonlyargs + params.args]
    if (len(names) != 3 or names[1:] != ["lower", "upper"] or len(set(names)) != 3
            or names[0] not in ("x", "value", "val") or fn.decorator_list
            or params.vararg or params.kwarg or params.kwonlyargs):
        return
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    if len(body) != 2 or not isinstance(body[0], ast.If) or not isinstance(body[1], ast.Return):
        return
    guard, ret = body
    if guard.orelse or len(guard.body) != 1 or not isinstance(guard.body[0], ast.Raise):
        return
    exc = guard.body[0].exc
    if not (isinstance(exc, ast.Call) and isinstance(exc.func, ast.Name) and exc.func.id == "ValueError"):
        return
    test = guard.test
    if not isinstance(test, ast.Compare) or len(test.ops) != 1:
        return
    # Even an unreachable assignment expression can change Python name binding.
    if any(isinstance(n, (ast.NamedExpr, ast.Yield, ast.YieldFrom)) for n in ast.walk(fn)):
        return
    x, lo, hi = z3.Ints("x lower upper")
    env = dict(zip(names, (x, lo, hi)))
    ops = {ast.Lt: lambda a,b: a < b, ast.Gt: lambda a,b: a > b,
           ast.LtE: lambda a,b: a <= b, ast.GtE: lambda a,b: a >= b}
    if type(test.ops[0]) not in ops:
        return
    try:
        branch = ops[type(test.ops[0])](expression(test.left, env), expression(test.comparators[0], env))
        return (x, lo, hi), branch, expression(ret.value, env)
    except (ValueError, RecursionError):
        return


def infer(contract, raw):
    if contracts.digest(raw) != contract["sha256"]:
        return
    try:
        tree = ast.parse(raw)
    except (SyntaxError, ValueError, RecursionError):
        return
    if rebinds(tree, {"min", "max", "ValueError"}):
        # The model assumes the builtins. Any rebinding in the file voids it.
        return
    for fn in tree.body:
        if not isinstance(fn, ast.FunctionDef) or fn.name not in ("clamp", "clip", "clamp_value"):
            continue
        unit = contract["units"].get(fn.name)
        if (not unit or unit.get("waived") or len(unit["clauses"]) >= 40
                or unit["lines"] != [fn.lineno, fn.end_lineno]
                or sum(getattr(n, "name", None) == fn.name for n in tree.body) != 1):
            continue
        model = translate(fn)
        if model is None:
            continue
        (x, lo, hi), raises, actual = model
        expected = z3.If(x < lo, lo, z3.If(x > hi, hi, x))
        solver = z3.Solver()
        solver.set(timeout=150)
        solver.add(z3.Or(raises != (lo > hi), z3.And(lo <= hi, actual != expected)))
        verdict = solver.check()
        if verdict == z3.unsat:
            status, note = "proved", SCOPE
        elif verdict == z3.sat:
            m = solver.model()
            def show(test, value):
                return "ValueError branch" if z3.is_true(m.eval(test, model_completion=True)) else str(m.eval(value))
            args = ", ".join(str(m.eval(v, model_completion=True)) for v in (x, lo, hi))
            note = f"{fn.name}({args}) expected {show(lo > hi, expected)}, got {show(raises, actual)}. " + SCOPE
            status = "refuted"
        else:
            continue
        clause = contracts.add(unit, "ensures", RULE, ORIGIN)
        if (clause["origin"] not in (ORIGIN, "confirmed via CLI")
                or (clause.get("evidence") or {}).get("tool", "z3-range") != "z3-range"):
            continue
        contracts.attach(unit, clause, status, "z3-range", note)
        clause["evidence"]["module_digest"] = contract["sha256"]
