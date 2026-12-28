"""Check direct Python call boundaries without importing or invoking project code."""
import ast
import json
from importlib.util import resolve_name
import operator
import re

import z3

from .core import python_source
from . import contracts

OPS = {ast.Lt: operator.lt, ast.LtE: operator.le, ast.Gt: operator.gt,
       ast.GtE: operator.ge, ast.Eq: operator.eq, ast.NotEq: operator.ne}


def term(node, env):
    if isinstance(node, ast.Name) and node.id in env:
        return env[node.id]
    if isinstance(node, ast.Constant) and type(node.value) is int and node.value.bit_length() <= 128:
        return z3.IntVal(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -term(node.operand, env)
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub)):
        a, b = term(node.left, env), term(node.right, env)
        return a + b if isinstance(node.op, ast.Add) else a - b
    raise ValueError("requires integer names, constants, addition or subtraction")


def predicate(node, env):
    if isinstance(node, ast.IfExp):
        return z3.If(predicate(node.test, env), predicate(node.body, env), predicate(node.orelse, env))
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
        return z3.Not(predicate(node.operand, env))
    if isinstance(node, ast.BoolOp):
        combine = z3.And if isinstance(node.op, ast.And) else z3.Or
        return combine(*[predicate(v, env) for v in node.values])
    if isinstance(node, ast.Compare) and all(type(op) in OPS for op in node.ops):
        parts = [term(arg, env) for arg in [node.left, *node.comparators]]
        return z3.And(*[OPS[type(op)](a, b) for op, a, b in zip(node.ops, parts, parts[1:])])
    raise ValueError("requires integer comparisons")


def module_path(caller, node):
    """Compute a local from-import target without importing a package."""
    if not isinstance(node, ast.ImportFrom) or not node.module:
        return None
    package = caller.rpartition("/")[0].replace("/", ".")
    try:
        full = resolve_name("." * node.level + node.module, package)
    except ImportError:
        return None
    return full.replace(".", "/") + ".py"


def named_imports(raw, caller=""):
    """Map unambiguous, top-level from-imports to repository-relative modules."""
    try:
        tree = ast.parse(python_source(raw))
    except (SyntaxError, ValueError, RecursionError):
        return {}
    result = {}
    for node in tree.body:
        if target := module_path(caller, node):
            for item in node.names:
                if item.name != "*":
                    result[item.asname or item.name] = (target, item.name)
    return result


def discover_bounds(db, caller, calls, imports, uses):
    """Read a local range helper without importing it or creating a dependency contract."""
    from . import finite_certificate, ranges
    for local in sorted(set(calls).intersection(imports))[:8]:
        path, symbol = imports[local]
        if path == caller or symbol not in ("clamp", "clip", "clamp_value"):
            continue
        prior = next((u for u in uses if u.get("local_name") == local), None)
        if prior and (prior.get("requires") or prior["state"] in ("stale", "waived")):
            continue
        try:
            finite_certificate.check_module_path(db.root, path)
            source = db.root / db.relative(path)
            if not source.is_file() or source.stat().st_size > 65536:
                continue
            with source.open("rb") as stream:
                raw = stream.read(65537)
            if len(raw) > 65536:
                continue
            sha = contracts.digest(raw)
            saved = contracts.load(db, path)
            if saved:
                old = saved["units"].get(symbol, {})
                if (saved["sha256"] != sha or old.get("waived")
                        or any(cl["kind"] == "requires" for cl in old.get("clauses", []))):
                    continue
            tree = ast.parse(python_source(raw))
            targets = [f for f in tree.body if isinstance(f, ast.FunctionDef) and f.name == symbol]
            if len(targets) != 1 or not standard_bindings(tree, symbol):
                continue
            model = ranges.translate(targets[0])
            if model is None:
                continue
            (_, lower, upper), raises, _ = model
            solver = z3.Solver()
            solver.set(timeout=100)
            if solver.check(raises != (lower > upper)) != z3.unsat:
                continue
        except (OSError, ValueError, TypeError, KeyError, SyntaxError, RecursionError):
            continue
        if prior is None:
            prior = dict(path=path, unit=symbol, local_name=local, state="inferred")
            uses.append(prior)
        prior.update(normal_return_sha=sha, requires=["lower <= upper"],
                     face=contracts.digest((sha + symbol + "normal-return-v1").encode()))


def params(fn, typed=True):
    suspended = next((n for n in ast.walk(fn) if isinstance(n, (ast.Yield, ast.YieldFrom))), None)
    if suspended is not None:
        raise ValueError(f"Generator check at {fn.name} line {suspended.lineno}. "
                         "A yield in the function body makes calls return a generator even if that branch never runs.")
    args = fn.args
    parameters = args.posonlyargs + args.args + args.kwonlyargs
    if (fn.decorator_list or args.vararg or args.kwarg
            or len(parameters) > 8 or any(
                (typed or a.annotation is not None) and
                (not isinstance(a.annotation, ast.Name) or a.annotation.id != "int")
                for a in parameters)):
        raise ValueError("needs an undecorated function with integer parameters")
    return [arg.arg for arg in parameters]


def bind_call(call, target, env, evaluate=term):
    """Bind by parameter name, never by the spelling order of keywords."""
    names = params(target, typed=False)
    args = target.args
    count = len(args.posonlyargs) + len(args.args)
    if len(call.args) > count:
        raise ValueError("too many positional arguments")
    values = {name: evaluate(node, env) for name, node in zip(names, call.args)}
    for kw in call.keywords:
        if kw.arg not in names[len(args.posonlyargs):] or kw.arg in values:
            raise ValueError("unresolved, repeated or positional-only keyword")
        values[kw.arg] = evaluate(kw.value, env)
    defaults = dict(zip(names[count-len(args.defaults):count], args.defaults))
    defaults.update(zip(names[count:], args.kw_defaults))
    for name in names:
        if name not in values:
            if defaults.get(name) is None:
                raise ValueError("missing required input " + name)
            values[name] = term(defaults[name], {})
    return {name: values[name] for name in names}


def arguments(fn, body, call, target):
    original = {name: z3.Int(name) for name in params(fn)}
    if call.func.id in original:
        raise ValueError("call binding shadowed by a parameter")
    env = original.copy()
    branches = []
    for stmt in body[:-1]:
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            name = stmt.targets[0].id
            if name in env or name == call.func.id:
                raise ValueError("reassigned or shadowed local")
            env[name] = term(stmt.value, env)
        elif (isinstance(stmt, ast.If) and not stmt.orelse and len(stmt.body) == 1
              and isinstance(stmt.body[0], (ast.Return, ast.Raise))):
            initial = None
            if isinstance(stmt.body[0], ast.Return):
                try:
                    initial = term(stmt.body[0].value, env)
                except ValueError:
                    pass  # Reachability can still be checked independently.
            branches.append((predicate(stmt.test, env), initial))
        else:
            raise ValueError("control flow before this call is unsupported")
    return original, branches, bind_call(call, target, env)


def preconditions(unit, env):
    return [predicate(ast.parse(cl["text"], mode="eval").body, env)
            for cl in unit["clauses"] if cl["kind"] == "requires"]


def format_call(fn, values, named=False):
    """Keep a witness callable even when the declaration uses / or *."""
    args = fn.args
    params = args.posonlyargs + args.args + args.kwonlyargs
    first_keyword = len(args.posonlyargs) + (0 if named else len(args.args))
    parts = [str(v) if i < first_keyword else f"{p.arg}={v}"
             for i, (p, v) in enumerate(zip(params, values))]
    return fn.name + "(" + ", ".join(parts) + ")"


def guard_expression(test, env):
    """Render a small integer condition in the outer caller's vocabulary."""
    if z3.is_and(test) or z3.is_or(test):
        parts = [guard_expression(child, env) for child in test.children()]
        if len(parts) == 1:
            return parts[0]
        join = " and " if z3.is_and(test) else " or "
        return join.join("(" + part + ")" for part in parts)
    if z3.is_not(test):
        return "not (" + guard_expression(test.arg(0), env) + ")"
    relations = {z3.Z3_OP_LE: "<=", z3.Z3_OP_GE: ">=", z3.Z3_OP_LT: "<",
                 z3.Z3_OP_GT: ">", z3.Z3_OP_EQ: "==", z3.Z3_OP_DISTINCT: "!="}
    op = relations[test.decl().kind()]
    if test.num_args() != 2:
        raise ValueError("expected a comparison")
    diff = z3.simplify(test.arg(0) - test.arg(1))
    coefficients = {}
    constant = 0
    for part in (diff.children() if z3.is_add(diff) else [diff]):
        if z3.is_int_value(part):
            constant += part.as_long()
            continue
        scale = 1
        if z3.is_mul(part) and part.num_args() == 2 and z3.is_int_value(part.arg(0)):
            scale, part = part.arg(0).as_long(), part.arg(1)
        name = next((n for n, v in env.items() if z3.eq(part, v)), None)
        if name is None or name in coefficients or not scale:
            raise ValueError("unsupported operand")
        coefficients[name] = scale
    if not 1 <= len(coefficients) <= 2:
        raise ValueError("expected one variable or a difference")
    left = next((n for n, scale in coefficients.items() if scale > 0), next(iter(coefficients)))
    scale = coefficients.pop(left)
    if scale < 0:
        op = {"<": ">", ">": "<", "<=": ">=", ">=": "<=", "==": "==", "!=": "!="}[op]
        scale, constant = -scale, -constant
    if op in ("==", "!=") and constant % scale:
        raise ValueError("no integral equality")
    # Convert to inclusive integer bounds. Python // rounds toward minus infinity.
    if op in (">", ">="):
        bound = -((constant - int(op == ">")) // scale)
        op = ">="
    else:
        bound = (-constant - int(op == "<")) // scale
        if op == "<":
            op = "<="
    right = str(bound)
    if coefficients:
        name, coefficient = coefficients.popitem()
        if coefficient != -scale:
            raise ValueError("expected equally scaled operands")
        if (op, bound) in ((">=", 1), ("<=", -1)):
            op, bound = op[0], 0
        right = name + (f" + {bound}" if bound > 0 else f" - {-bound}" if bound < 0 else "")
    return f"{left} {op} {right}"


def guard_hint(row, caller, env, solver, obligations):
    """Offer advice only after checking feasibility and equivalence on the failing path."""
    try:
        if not obligations or len(obligations) > 12 or len(env) > 8:
            return
        check = z3.Solver()
        check.set(timeout=50)
        check.add(*solver.assertions())
        required = z3.And(*obligations)
        possible = check.check(required)
        hint = dict(caller=caller, scope="integer model at this call", applied=False)
        if possible == z3.unsat:
            if check.check() == z3.sat:
                row["guard_hint"] = dict(hint, condition=None)
            return
        if possible != z3.sat:
            return
        parts = []
        for rule in obligations:
            if len(obligations) > 1 and check.check(z3.Not(rule)) == z3.unsat:
                continue
            text = guard_expression(rule, env)
            if text not in parts:
                parts.append(text)
        if not parts:
            return
        text = " and ".join(f"({s})" if " or " in s and len(parts) > 1 else s for s in parts)
        if len(text) > 140 or not text.isascii():
            return
        rendered = predicate(ast.parse(text, mode="eval").body, env)
        if check.check(z3.Xor(rendered, required)) == z3.unsat:
            row["guard_hint"] = dict(hint, condition=text)
    except (KeyError, ValueError, TypeError, SyntaxError, RecursionError, OverflowError, z3.Z3Exception):
        # Advice is optional. Preserve the original failure even if formatting fails.
        return


def confirm_call(db, c, symbol, row, files, point, column):
    """Match a proposed model failure to the first violated call on the source path."""
    from . import finite_certificate as finite
    row["replay"] = "model_only"
    try:
        sources = finite.read_sources(db.root, files)
        if any(contracts.digest(raw) != files[path] for path, raw in sources):
            raise finite.Disagreement("Source changed during call checking.")
        # The entry contract may not have been written yet. Use its current
        # declarations and independently read those of every imported helper.
        entry = c["path"]
        declared = [(p, n, rules) for p, n, rules in finite.read_requirements(db.root, sources, entry)
                    if p != entry]
        for name, unit in c["units"].items():
            declared.append((entry, name, tuple(cl["text"] for cl in unit["clauses"] if cl["kind"] == "requires")))
        rules = tuple(cl["text"] for cl in c["units"][symbol]["clauses"] if cl["kind"] == "requires")
        witness = json.loads(finite.reconstruct(sources, entry, symbol, rules, None,
                                                tuple(sorted(declared)), tuple(point)))
        if (witness["target"] != row["target"] or witness["source"] != row.get("source", entry)
                or witness["line"] != row["line"] or witness["column"] != column
                or witness["note"] != row["note"] or witness["requirement"] != row["requirement"]
                or witness["via"] != row.get("via", [])):
            raise finite.Disagreement("Source reached a different call or different arguments.")
        row.update(replay="source_checked", call_witness=witness)
    except finite.Disagreement as exc:
        row.pop("guard_hint", None)
        row.update(status="review", replay="disagreement", note=str(exc) + " Counterexample withheld.")
    except (OSError, ValueError, TypeError, KeyError, SyntaxError, RecursionError, OverflowError):
        # Unsupported source constructs retain an explicitly model-only result.
        return


def prove(fn, body, unit, call, target, callee, row=None):
    env, branches, bindings = arguments(fn, body, call, target)
    solver = z3.Solver()
    solver.set(timeout=100)
    solver.add(*preconditions(unit, env))
    solver.add(*[z3.Not(guard) for guard, _ in branches])
    if solver.check() != z3.sat:
        raise ValueError("no feasible call established under the stated requirements")
    obligations = preconditions(callee, bindings)
    if not obligations:
        raise ValueError("callee requirements unavailable")
    verdict = solver.check(z3.Not(z3.And(*obligations)))
    if verdict == z3.unsat:
        return "proved", "Every reachable call in this integer model meets the declared input requirements."
    if verdict != z3.sat:
        raise ValueError("solver could not decide the call condition")
    model = solver.model()
    if row is not None:
        guard_hint(row, fn.name, env, solver, obligations)
        row["_point"] = [model.eval(x, model_completion=True).as_long() for x in env.values()]
    def describe(function, values):
        return format_call(function, (model.eval(v, model_completion=True) for v in values.values()), True)
    return "refuted", describe(fn, env) + " calls " + describe(target, bindings)


def table_call(tree, fn, body, local_name):
    """Find a single unconditional call at the start of a literal pytest case."""
    from . import examples
    rows = examples.parameter_rows(fn, *examples.pytest_names(tree))
    if not rows or not fn.decorator_list or local_name in rows[0][0]:
        raise ValueError("needs a literal pytest table and an unshadowed helper")
    if any(isinstance(n, (ast.Yield, ast.YieldFrom, ast.NamedExpr)) for n in ast.walk(fn)):
        raise ValueError("unsupported test control flow")
    binding = examples.result_binding(fn)
    if binding:
        return binding[1], rows
    if body and isinstance(body[0], ast.Assert):
        test = body[0].test
        if isinstance(test, ast.Compare) and len(test.ops) == 1:
            if isinstance(test.left, ast.Call):
                return test.left, rows
            if isinstance(test.comparators[0], ast.Call):
                term(test.left, {k: z3.IntVal(v) for k, v in rows[0][0].items()})
                return test.comparators[0], rows
    raise ValueError("needs a direct test assertion or initial result assignment")


def exact_integer_requirement(text, names):
    """Contract notation valid only after binding exact built-in integer arguments."""
    return any(text.strip() == f"type({name}) is int" for name in names)


def check_table(rows, call, target, callee):
    """Decide the preconditions for these literal inputs only, without running tests."""
    names = params(target, typed=False)
    joined = ", ".join(names[:-1]) + " and " + names[-1] if len(names) > 1 else ""
    types = {joined + " are signed integers", joined + " are integers"} if joined else set()
    conditions = []
    for clause in callee["clauses"]:
        if clause["kind"] != "requires":
            continue
        text = clause["text"].strip().removesuffix(".")
        if text not in types and not exact_integer_requirement(clause["text"], names):
            try:
                conditions.append(ast.parse(text, mode="eval").body)
            except SyntaxError:
                raise ValueError("state the input requirement as an integer comparison, such as size > 0") from None
    for values, location in rows:
        bindings = bind_call(call, target, {k: z3.IntVal(v) for k, v in values.items()})
        for condition in conditions:
            verdict = z3.simplify(predicate(condition, bindings))
            if z3.is_false(verdict):
                args = ", ".join(f"{k}={z3.simplify(v)}" for k, v in bindings.items())
                return "refuted", f"Test line {location} calls {target.name}({args}) outside its requirements."
            if not z3.is_true(verdict):
                raise ValueError("could not decide a table input")
    return "proved", (f"All {len(rows)} literal pytest rows meet the input requirements under static "
                      "bindings. Test execution and output assertions are separate checks.")


def assertion_calls(fn, body, name):
    """Only direct literal assertions. A partial list cannot establish coverage."""
    from . import examples
    if params(fn, typed=False) or not 1 <= len(body) <= 80:
        raise ValueError("needs a plain test without fixtures and at most 80 assertions")
    calls = []
    for stmt in body:
        if not isinstance(stmt, ast.Assert) or stmt.msg is not None:
            raise ValueError("needs direct literal assertions without setup or messages")
        test = stmt.test
        if not (isinstance(test, ast.Compare) and len(test.ops) == 1 and isinstance(test.ops[0], ast.Eq)):
            raise ValueError("needs a literal equality assertion")
        call, expected = test.left, test.comparators[0]
        if isinstance(expected, ast.Call):
            call, expected = expected, call
        examples.integer(expected)
        if not isinstance(call, ast.Call) or not isinstance(call.func, ast.Name):
            raise ValueError("needs a direct call")
        for value in [*call.args, *(k.value for k in call.keywords)]:
            examples.integer(value)
        if call.func.id == name:
            calls.append(call)
    if not calls or len(calls) != sum(isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
                                      and n.func.id == name for n in ast.walk(fn)):
        raise ValueError("unaccounted call in the test")
    return calls


def resolve_target(db, c, tree, use):
    """Resolve an unambiguous function against its current source snapshot."""
    symbol = use["unit"]
    local_name = use.get("local_name", symbol)
    imports = [node for node in tree.body if isinstance(node, ast.ImportFrom)
               and module_path(c["path"], node) == use["path"]
               and any(a.name == symbol and (a.asname or a.name) == local_name for a in node.names)]
    same = use["path"] == c["path"]
    if (not same and len(imports) != 1) or any(
            (isinstance(n, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar)) and n.name == local_name)
            or (isinstance(n, ast.MatchMapping) and n.rest == local_name)
            or (isinstance(n, ast.Name) and n.id == local_name and isinstance(n.ctx, (ast.Store, ast.Del)))
            or (isinstance(n, ast.alias) and (n.name == "*" or
                ((n.asname or n.name.split(".")[0]) == local_name and (same or n not in imports[0].names))))
            or (isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and n.name == local_name
                and not (same and n in tree.body and isinstance(n, ast.FunctionDef)))
            for n in ast.walk(tree)):
        raise ValueError("ambiguous or unsupported import binding")
    if not same:
        from . import finite_certificate
        finite_certificate.check_module_path(db.root, use["path"])
    source = db.root / db.relative(use["path"])
    stored = c if same else contracts.load(db, use["path"])
    with source.open("rb") as stream:
        data = stream.read(65537)
    inferred = use.get("normal_return_sha")
    expected = inferred or (stored or {}).get("sha256")
    if len(data) > 65536 or contracts.digest(data) != expected:
        raise ValueError("dependency changed, refresh its contract")
    module = ast.parse(python_source(data))
    matches = [n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == symbol]
    if len(matches) != 1:
        raise ValueError("no unique target definition")
    if not standard_bindings(module, symbol):
        raise ValueError("helper or built-in binding may have changed")
    return matches[0], stored, inferred, module


def example_rule(fn, unit, solver, env, result, samples, local_guards=False):
    """Use examples for a candidate only. Never guess an input restriction."""
    from . import examples
    points = examples.compare_examples(fn, unit, env, result, samples, solver)
    if unit.get("example_conflict"):
        return
    guess = examples.fit(points, list(env))
    if not guess:
        # Never guess bounds from examples. A statically bound guarded call can also
        # be checked directly by Lean under the declared input predicates.
        from . import finite_certificate as finite
        rules = [cl["text"] for cl in unit["clauses"] if cl["kind"] == "requires"]
        try:
            finite.domain(list(env), rules)
        except (finite.Unsupported, OverflowError):
            if not local_guards:
                return
        guess = examples.fit_threshold(points, list(env)) or examples.fit_relative(points, list(env))
        if not guess:
            return
    formula = examples.expression(ast.parse(guess, mode="eval").body, env)
    text = "result == " + guess
    answer = solver.check(result != formula)
    if answer != z3.unsat:
        # Recheck a previously inferred rule when the current examples still
        # support it. Never publish a new guess contradicted by the model.
        if answer == z3.sat and any(cl["kind"] == "ensures" and cl["origin"] == examples.ORIGIN
                                    and cl["text"] == text for cl in unit["clauses"]):
            return text
        return
    if len(unit["clauses"]) < 40 and not any(
            cl["kind"] == "ensures" and cl["origin"] != examples.ORIGIN for cl in unit["clauses"]):
        contracts.add(unit, "ensures", text, examples.ORIGIN)
    return text


def check_chain(db, c, tree, fn, unit, body, uses, samples):
    """Check each direct call under its enclosing path and restore the parent scope."""
    from . import examples
    original = {name: z3.FreshInt("arg") for name in params(fn)}
    solver = z3.Solver()
    solver.set(timeout=150)
    solver.add(*preconditions(unit, original))
    if solver.check() != z3.sat:
        raise ValueError("no feasible caller inputs established")
    rows = []
    calls = 0
    files = {c["path"]: c["sha256"]}
    helper_rules = {}

    class StopChain(Exception):
        pass

    def execute(current, module, function, body, uses, env, stack):
        key = (current["path"], function.name)
        if key in stack or len(stack) >= 8:
            raise ValueError("recursive or too deep call chain")
        stack = stack + (key,)
        if not body or not isinstance(body[-1], ast.Return):
            raise ValueError("needs a final return in " + function.name)
        helpers = {u.get("local_name", u["unit"]): u for u in uses}
        if ("result" in env or set(env) & helpers.keys() or len(helpers) != len(uses)
                or not standard_bindings(module, function.name)
                or sum(isinstance(n, ast.FunctionDef) and n.name == function.name for n in module.body) != 1):
            raise ValueError("ambiguous argument or helper binding")
        returns = []
        targets = {}

        def evaluate(node, scope):
            nonlocal calls
            if isinstance(node, ast.IfExp) and any(isinstance(n, ast.Call) for n in ast.walk(node)):
                guard = predicate(node.test, scope)
                arms = []
                for condition, arm in ((guard, node.body), (z3.Not(guard), node.orelse)):
                    solver.push()
                    try:
                        solver.add(condition)
                        arms.append(evaluate(arm, scope))
                    finally:
                        solver.pop()
                return z3.If(guard, *arms)
            # Expand eager arithmetic around calls in Python evaluation order.
            if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult)) and any(
                    isinstance(n, ast.Call) for n in ast.walk(node)):
                left = evaluate(node.left, scope)
                right = evaluate(node.right, scope)
                if isinstance(node.op, ast.Mult):
                    if not (z3.is_int_value(left) or z3.is_int_value(right)):
                        raise ValueError("nonlinear multiplication")
                    return left * right
                return left + right if isinstance(node.op, ast.Add) else left - right
            if not isinstance(node, ast.Call):
                return examples.expression(node, scope)
            if (len(stack) > 1 and len(body) == 1 and node is body[-1].value
                    and isinstance(node.func, ast.Name) and node.func.id in ("min", "max")
                    and not node.keywords and len(node.args) == 2
                    and all(isinstance(arg, ast.Name) and arg.id in scope for arg in node.args)):
                from . import affine_certificate
                with (db.root / db.relative(current["path"])).open("rb") as stream:
                    raw = stream.read(65537)
                if contracts.digest(raw) != current["sha256"]:
                    raise ValueError("helper changed during analysis")
                affine_certificate.source_expression(raw, function.name)
                a, b = (scope[arg.id] for arg in node.args)
                return z3.If(a <= b if node.func.id == "min" else a >= b, a, b)
            if not isinstance(node.func, ast.Name) or node.func.id not in helpers:
                raise ValueError("needs an explicit helper binding")
            name = node.func.id
            use = helpers[name]
            if name not in targets:
                targets[name] = resolve_target(db, current, module, use)
            target, stored, inferred, child_tree = targets[name]
            if inferred or not stored or not use["path"].endswith(".py"):
                raise ValueError("needs a current Python helper contract")
            if files.setdefault(stored["path"], stored["sha256"]) != stored["sha256"]:
                raise ValueError("dependency changed during analysis")
            calls += 1
            if calls > 24:
                raise ValueError("more than 24 expanded calls")
            params(target)
            callee = stored["units"][target.name]
            bindings = bind_call(node, target, scope, evaluate)
            requirements = [cl["text"] for cl in callee["clauses"] if cl["kind"] == "requires"]
            helper_rules[stored["path"], target.name] = tuple(requirements)
            if requirements:
                reachable = solver.check()
                if reachable == z3.unknown:
                    raise ValueError("could not decide whether the helper is reachable")
                obligations = preconditions(callee, bindings)
                answer = solver.check(z3.Not(z3.And(*obligations)))
                row = dict(source=current["path"], target=use["path"] + ":" + target.name, line=node.lineno,
                           requirement=" and ".join(requirements), scope="integer call chain")
                if len(stack) > 1:
                    row["via"] = [path + ":" + symbol for path, symbol in stack[1:]]
                if answer == z3.sat:
                    model = solver.model()
                    def show(function, args):
                        return format_call(function, (model.eval(v, model_completion=True)
                                                      for v in args.values()), True)
                    via = "".join(" via " + step for step in row.get("via", []))
                    row.update(status="refuted", note=show(fn, original) + via + " calls " + show(target, bindings))
                    guard_hint(row, fn.name, original, solver, obligations)
                    point = [model.eval(x, model_completion=True).as_long() for x in original.values()]
                    confirm_call(db, c, fn.name, row, files, point, node.col_offset)
                    rows.append(row)
                    raise StopChain
                if answer != z3.unsat:
                    raise ValueError("could not decide the call condition")
                if reachable == z3.sat:
                    row.update(status="proved", note="Every reachable call meets the input requirements under static integer bindings.")
                    rows.append(row)
            statements = target.body[1:] if ast.get_docstring(target) is not None else target.body
            links = list(callee.get("uses", []))
            for local in callee.get("depends", []):
                if local in stored["units"] and stored["units"][local]["kind"] == "function":
                    links.append(dict(path=stored["path"], unit=local))
            return execute(stored, child_tree, target, statements, links, bindings, stack)

        # Guards restrict subsequent calls inside this frame only. Restore the
        # enclosing path before using the total result, including early exits.
        solver.push()
        try:
            for stmt in body[:-1]:
                if (isinstance(stmt, ast.Assign) and len(stmt.targets) == 1
                        and isinstance(stmt.targets[0], ast.Name) and stmt.targets[0].id not in env
                        and stmt.targets[0].id not in helpers):
                    env[stmt.targets[0].id] = evaluate(stmt.value, env)
                elif (isinstance(stmt, ast.If) and not stmt.orelse and len(stmt.body) == 1
                      and isinstance(stmt.body[0], ast.Return)):
                    guard = predicate(stmt.test, env)
                    solver.push()
                    try:
                        solver.add(guard)
                        returns.append((guard, evaluate(stmt.body[0].value, env)))
                    finally:
                        solver.pop()
                    solver.add(z3.Not(guard))
                    if solver.check() != z3.sat:
                        raise ValueError("no feasible path after the guard")
                else:
                    raise ValueError("unsupported step before a call")
            result = evaluate(body[-1].value, env)
        finally:
            solver.pop()
        for guard, value in reversed(returns):
            result = z3.If(guard, value, result)
        return result

    try:
        result = execute(c, tree, fn, body, uses, original.copy(), ())
    except StopChain:
        return rows
    if not calls:
        raise ValueError("no linked call")
    local_guards = any(helper_rules.values()) or any(cl["kind"] == "requires" for cl in unit["clauses"])
    if local_guards and len(files) > 1 and samples:
        from . import finite_certificate, kernel
        try:
            sources = dict(finite_certificate.read_sources(db.root, files))
            kernel.link_modules(sources[c["path"]], c["path"], sources)
        except (ValueError, OSError, SyntaxError, KeyError, TypeError, IndexError, RecursionError, OverflowError):
            local_guards = False
    proposal = example_rule(fn, unit, solver, original, result, samples, local_guards)
    # A sum can recover an input. Publish a new identity only with
    # independent evidence for both helpers, the argument bindings and the sum.
    candidate = None
    if (not unit.get("example_conflict") and calls == 2 and len(files) == 3 and len(original) == 2
            and z3.is_add(result) and result.num_args() == 2 and len(unit["clauses"]) < 40
            and not any(cl["kind"] == "ensures" for cl in unit["clauses"])):
        unrestricted = z3.Solver()
        unrestricted.set(timeout=150)
        for name, arg in original.items():
            if unrestricted.check(result != arg) == z3.unsat:
                candidate = contracts.add(unit, "ensures", "result == " + name,
                                          "sum of helper outputs; confirm intent")
                break
    phrases = operational_phrases(original)
    for clause in unit["clauses"]:
        kind = clause["kind"]
        text = " ".join(clause["text"].lower().split()).removesuffix(".")
        if (operational_match(phrases, kind, text)
                and (clause.get("evidence") or {}).get("tool") in (None, "z3-compose")):
            contracts.attach(unit, clause, "proved", "z3-compose",
                             "Rechecked all steps as total integer operations and local bindings. "
                             "Exact built-in integers and static bindings. Excludes imports, "
                             "resource exhaustion and external interrupts.")
            clause["evidence"]["module_digest"] = c["sha256"]
    counterexamples = {}
    encoded = check_output(fn, unit, c["sha256"], solver, original, result,
                 "Rechecked integer helper bodies and call requirements under static bindings.", proposal, counterexamples)
    certify_outputs(db, c, fn.name, unit, files, rows, helper_rules, original, encoded, counterexamples)
    from . import finite_certificate
    for cl in list(unit["clauses"]):
        if cl["origin"] != "sum of helper outputs; confirm intent":
            continue
        ev = cl.get("evidence") or {}
        if (ev.get("certificate") or {}).get("format") != finite_certificate.PAIR_FORMAT:
            if cl is candidate:
                unit["clauses"].remove(cl)
                unit["next"] -= 1
            elif ev.get("status") == "proved":
                ev["fingerprint"] = "missing-paired-replay"
    return rows


def export_equality(prop, env, parameters):
    """Serialize the actual unsimplified query operands using positional variable identities."""
    from .finite_certificate import Disagreement
    budget = 1024
    def export(node):
        nonlocal budget
        budget -= 1
        if budget < 0 or not z3.is_int(node):
            raise Disagreement("Integer encoding exceeded the supported proof scope. Proof withheld.")
        if z3.is_int_value(node):
            return ["const", node.as_long()]
        for i, var in enumerate(env.values()):
            if z3.eq(var, node):
                return ["arg", i]
        op = node.decl().kind()
        if op == z3.Z3_OP_UMINUS and node.num_args() == 1:
            return ["sub", ["const", 0], export(node.arg(0))]
        tags = {z3.Z3_OP_ADD: "add", z3.Z3_OP_SUB: "sub", z3.Z3_OP_MUL: "mul"}
        if op not in tags or node.num_args() != 2:
            raise Disagreement("Unexpected operator in the affine model. Proof withheld.")
        return [tags[op], export(node.arg(0)), export(node.arg(1))]
    if list(env) != parameters or not z3.is_eq(prop) or prop.num_args() != 2:
        raise Disagreement("Unexpected parameter order or encoded equality. Proof withheld.")
    return [export(prop.arg(0)), export(prop.arg(1))]


def certify_outputs(db, c, symbol, unit, files, rows, helper_rules, env, encoded, counterexamples):
    """Check a composed property at source level without assuming the model is correct."""
    from . import finite_certificate as finite
    assumptions = tuple(cl["text"] for cl in unit["clauses"] if cl["kind"] == "requires")
    sources = None
    for clause in unit["clauses"]:
        ev = clause.get("evidence") or {}
        counterexample = counterexamples.get(clause["id"])
        if (clause["kind"] != "ensures" or ev.get("tool") != "z3-compose"
                or (ev.get("status") != "proved" and counterexample is None)
                or ev.get("fingerprint") != unit["fingerprint"]):
            continue
        try:
            if sources is None:
                candidate = finite.read_sources(db.root, files)
                if any(contracts.digest(raw) != files[path] for path, raw in candidate):
                    raise finite.Disagreement("Source changed during verification. Proof withheld.")
                requirements = finite.read_requirements(db.root, candidate, c["path"])
                observed = {(path, name): rules for path, name, rules in requirements}
                if any(key not in observed and key[0] == c["path"] for key in helper_rules):
                    return  # Local contracts have not been stored on this first inspection.
                if any(observed.get(key) != rules for key, rules in helper_rules.items()):
                    raise finite.Disagreement("Helper requirements changed during verification. Proof withheld.")
                sources = candidate
            if counterexample is not None:
                point, actual = counterexample
                witness = json.loads(finite.reconstruct(sources, c["path"], symbol, assumptions,
                                                        clause["text"], requirements, point))
                if witness["actual"] != actual or witness["parameters"] != list(env):
                    raise finite.Disagreement("Composed counterexample mismatch. Refutation withheld.")
                note = finite.verify_witness(db.root, c["path"], symbol, assumptions, clause["text"], witness)
                ev.update(status="refuted", witness=witness, note=note[:300])
                continue
            try:
                artifact = json.loads(finite.reconstruct(sources, c["path"], symbol, assumptions,
                                                         clause["text"], requirements))
            except finite.Unsupported:
                # This is a request, never a replay receipt. Only the kernel can
                # establish the claim, using fresh code and helper requirements.
                if helper_rules:
                    from . import kernel
                    modules = dict(sources)
                    ev["kernel_request"] = kernel.local_obligation(modules[c["path"]], c["path"], symbol,
                                                                  requirements, modules)
                    ev["note"] = "Model result only. Use certify_contract to check all permitted inputs in Lean."
                continue
            if artifact["format"] == finite.PAIR_FORMAT:
                from . import examples
                try:
                    prop = encoded[clause["id"]]
                    if (list(env) != artifact["parameters"] or not z3.is_eq(prop)
                            or prop.arg(0).decl().kind() != z3.Z3_OP_ADD or prop.arg(0).num_args() != 2):
                        raise ValueError("Unexpected sum encoding")
                    parts = [examples.encoded_decision(arg, env) for arg in prop.arg(0).children()]
                    artifact["encoding"] = [["add", *parts], examples.encoded_decision(prop.arg(1), env)]
                    finite.verify(db.root, c["path"], symbol, assumptions, clause["text"], artifact)
                except (ValueError, TypeError, KeyError, RecursionError, z3.Z3Exception) as exc:
                    raise finite.Disagreement("Paired translation mismatch. Proof withheld.") from exc
            if artifact["format"] == finite.LINEAR_FORMAT:
                try:
                    artifact["encoding"] = export_equality(encoded[clause["id"]], env, artifact["parameters"])
                    finite.verify(db.root, c["path"], symbol, assumptions, clause["text"], artifact)
                except (ValueError, TypeError, KeyError, RecursionError, z3.Z3Exception) as exc:
                    raise finite.Disagreement("Composed translation mismatch. Proof withheld.") from exc
            ev["certificate"] = contracts.CompositionReceipt(db.root, c["path"], symbol, assumptions,
                                                            clause["text"], artifact)
        except finite.Disagreement as exc:
            unit["translation_issue"] = str(exc)
            for other in unit["clauses"]:
                if (other.get("evidence") or {}).get("tool") == "z3-compose":
                    other.pop("evidence")
            for row in rows:
                row.update(status="review", note=str(exc))
            return
        except (OSError, SyntaxError, ValueError, TypeError, KeyError, RecursionError, OverflowError):
            # An unsupported subset carries no independent certificate.
            continue


def inspect(db, c, raw, trace=None):
    """Only use explicit imports and the exact current source of a contracted dependency."""
    if not c["path"].endswith(".py") or len(raw) > 65536 or contracts.digest(raw) != c["sha256"]:
        return
    try:
        tree = ast.parse(python_source(raw))
    except (SyntaxError, ValueError, RecursionError):
        return
    from . import examples
    collected = examples.collect(db, c["path"], tree, c, trace) if contracts.role(c["path"]) == "code" else {}
    for fn in tree.body:
        if not isinstance(fn, ast.FunctionDef):
            continue
        unit = c["units"].get(fn.name)
        if not unit:
            continue
        unit.pop("boundaries", None)
        for clause in unit["clauses"]:
            evidence = clause.get("evidence") or {}
            if evidence.get("tool") == "z3-compose":
                evidence["fingerprint"] = "stale-composition"
        body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
        uses = list(unit.get("uses", []))
        from . import finite_certificate
        for use in uses:
            if use["path"].endswith(".py") and use["path"] != c["path"]:
                try:
                    finite_certificate.check_module_path(db.root, use["path"])
                except (ValueError, OSError, RuntimeError) as exc:
                    use["state"] = "stale"
                    use.pop("claim_results", None)
                    unit["translation_issue"] = str(exc)[:240]
        if unit.get("translation_issue"):
            continue
        local = {n.func.id for n in ast.walk(fn) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)}
        for name in sorted(local & c["units"].keys()):
            target = c["units"][name]
            requires = [cl["text"] for cl in target["clauses"] if cl["kind"] == "requires"]
            if requires and name != fn.name and target["kind"] == "function":
                uses.append(dict(path=c["path"], unit=name, requires=requires))
        linked = {u.get("local_name", u["unit"]) for u in uses} | c["units"].keys()
        calls = [n for stmt in body for n in ast.walk(stmt) if isinstance(n, ast.Call)
                 and isinstance(n.func, ast.Name) and n.func.id in linked]
        from . import list_caller
        if len(uses) == 1 and list_caller.candidate(uses[0]):
            use = uses[0]
            try:
                edge = list_caller.inspect(db, c, fn.name, use)
            except (ValueError, OSError, SyntaxError, KeyError, RuntimeError, TypeError,
                    AttributeError, OverflowError) as exc:
                edge = dict(target=use["path"]+":"+use["unit"], status="review",
                            requirement=use["requires"][0], note="List input unchecked. "+str(exc)[:160])
            unit["boundaries"] = [edge]
            continue
        samples = collected.get(fn.name, []) + list(examples.doc_examples(fn, unit)) if calls else []
        output = any(cl["kind"] == "ensures" for cl in unit["clauses"])
        guarded_call = len(calls) == 1 and any(isinstance(n, (ast.IfExp, ast.If))
                                                 for stmt in body for n in ast.walk(stmt))
        single = len(calls) == 1 and (samples or output or guarded_call)
        if ((single or 2 <= len(calls) <= 8) and body and isinstance(body[-1], ast.Return)
                and contracts.role(c["path"]) == "code" and (samples or output or len(calls) == 2 or any(u.get("requires") for u in uses))
                and not unit.get("waived")):
            chain_uses = list(uses)
            for name in sorted(local & c["units"].keys()):
                if name != fn.name and not any(u.get("local_name", u["unit"]) == name for u in uses):
                    chain_uses.append(dict(path=c["path"], unit=name))
            try:
                unit["boundaries"] = check_chain(db, c, tree, fn, unit, body, chain_uses, samples)
                continue
            except (ValueError, OSError, SyntaxError, KeyError, RecursionError, TypeError, z3.Z3Exception) as exc:
                # A direct call can still have a checkable input condition
                # even when the helper body cannot supply a symbolic result.
                if not single:
                    first_call = {}
                    for call in sorted(calls, key=lambda node: node.lineno):
                        first_call.setdefault(call.func.id, call.lineno)
                    unit["boundaries"] = [
                        dict(target=u["path"] + ":" + u["unit"], requirement=" and ".join(u["requires"]),
                             line=first_call.get(u.get("local_name", u["unit"]), fn.lineno),
                             status="review", note="Call chain unchecked. " + str(exc)[:170])
                        for u in uses if u.get("requires")]
                    continue
        for use in uses:
            if not use.get("requires") or not use["path"].endswith(".py"):
                continue
            symbol = use["unit"]
            local_name = use.get("local_name", symbol)
            row = dict(target=use["path"] + ":" + symbol, status="review",
                       requirement=" and ".join(use["requires"]))
            unit.setdefault("boundaries", []).append(row)
            try:
                rows = None
                if contracts.role(c["path"]) == "test" and fn.name.startswith("test_") and not fn.decorator_list and any(
                        isinstance(stmt, ast.Assert) for stmt in body):
                    row["line"] = fn.lineno
                    direct = assertion_calls(fn, body, local_name)
                    target, stored, inferred, _ = resolve_target(db, c, tree, use)
                    if inferred:
                        raise ValueError("needs a declared helper contract")
                    callee = stored["units"][symbol]
                    row["requirement"] = " and ".join(cl["text"] for cl in callee["clauses"] if cl["kind"] == "requires")
                    row.update(scope="literal assertion inputs", lines=[call.lineno for call in direct])
                    for call in direct:
                        row["line"] = call.lineno
                        status, note = check_table([({}, call.lineno)], call, target, callee)
                        if status != "proved":
                            row.update(status=status, note=note)
                            break
                    else:
                        row.update(status="proved", line=direct[0].lineno,
                                   note=f"Checked input requirements for {len(direct)} literal assertion calls. "
                                        "This does not establish the outputs or run tests.")
                    continue
                if contracts.role(c["path"]) == "test" and fn.name.startswith("test_") and fn.decorator_list:
                    call, rows = table_call(tree, fn, body, local_name)
                else:
                    if not body or not isinstance(body[-1], ast.Return):
                        raise ValueError("needs a direct return call")
                    call = body[-1].value
                    steps = body
                    if (isinstance(call, ast.Name) and len(body) >= 2 and isinstance(body[-2], ast.Assign)
                            and len(body[-2].targets) == 1 and isinstance(body[-2].targets[0], ast.Name)
                            and body[-2].targets[0].id == call.id):
                        call = body[-2].value
                        steps = body[:-2] + [body[-1]]
                if not (isinstance(call, ast.Call) and isinstance(call.func, ast.Name) and call.func.id == local_name):
                    raise ValueError("needs a direct named call")
                row["line"] = call.lineno
                if sum(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == local_name
                       for n in ast.walk(fn)) != 1:
                    raise ValueError("multiple calls require individual path analysis")
                target, stored, inferred, _ = resolve_target(db, c, tree, use)
                if inferred:
                    row["origin"] = "normal return condition derived from the helper guard"
                    callee = dict(clauses=[dict(kind="requires", text="lower <= upper")])
                else:
                    callee = stored["units"][symbol]
                row["requirement"] = " and ".join(cl["text"] for cl in callee["clauses"] if cl["kind"] == "requires")
                if rows is not None:
                    row["status"], row["note"] = check_table(rows, call, target, callee)
                    row["scope"] = "literal pytest inputs"
                    row["rows"] = len(rows)
                    continue
                row["status"], row["note"] = prove(fn, steps, unit, call, target, callee, row)
                point = row.pop("_point", None)
                if point is not None and not inferred:
                    files = {c["path"]: c["sha256"], stored["path"]: stored["sha256"]}
                    confirm_call(db, c, fn.name, row, files, point, call.col_offset)
                if inferred:
                    row["note"] = "Derived from the helper guard for normal return. " + row["note"].replace(
                        "declared input requirements", "normal return condition")
                if row["status"] == "proved":
                    guarantees(fn, steps, unit, call, target, c["sha256"])
            except (ValueError, OSError, SyntaxError, KeyError, RecursionError, TypeError) as exc:
                row["note"] = "Compatibility unchecked. " + str(exc)[:170]


def standard_bindings(module, symbol, builtins=()):
    """Decline composed guarantees when a helper or required built-in is visibly rebound."""
    names = {symbol, *builtins}
    if symbol in ("clamp", "clip", "clamp_value"):
        names.update(("min", "max", "ValueError"))
    for node in ast.walk(module):
        if isinstance(node, ast.Name) and node.id in names and isinstance(node.ctx, (ast.Store, ast.Del)):
            return False
        if isinstance(node, ast.alias) and (node.name == "*" or
                (node.asname or node.name.split(".")[0]) in names):
            return False
        if isinstance(node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)) and node.name in names:
            if not (isinstance(node, ast.FunctionDef) and node.name == symbol and node in module.body):
                return False
        if isinstance(node, ast.MatchMapping) and node.rest in names:
            return False
        if isinstance(node, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar)) and node.name in names:
            return False
    return True


def infer_index(fn, unit, env, solver):
    """Propose nearest-index rules from public roles independently of the call arguments."""
    if fn.name not in ("clamp_index", "clip_index") or unit.get("waived") or len(env) != 2:
        return
    index = next((k for k in env if k in ("index", "idx", "i")), None)
    count = next((k for k in env if k in ("count", "length", "size", "n")), None)
    if not index or not count:
        return
    # The empty-input policy belongs to the application. Only infer nonempty cases.
    i, n = env[index], env[count]
    if solver.check(n > 0) != z3.sat:
        return
    guard = f"{count} == 0" if solver.check(n < 0) == z3.unsat else f"{count} <= 0"
    proposals = [
        (n > 0, f"{guard} or 0 <= result < {count}"),
        (z3.And(i >= 0, i < n), f"{index} < 0 or {index} >= {count} or result == {index}"),
        (z3.And(n > 0, i < 0), f"{guard} or {index} >= 0 or result == 0"),
        (z3.And(n > 0, i >= n), f"{guard} or {index} < {count} or result == {count} - 1"),
    ]
    # Compare specifications with an unconstrained result. Substituting the actual
    # implementation here would collapse all true properties into one.
    scope = dict(env, result=z3.FreshInt("output"))
    existing = []
    for clause in unit["clauses"]:
        if clause["kind"] == "ensures":
            try:
                existing.append(predicate(ast.parse(clause["text"], mode="eval").body, scope))
            except (SyntaxError, ValueError, RecursionError):
                continue
    for domain, text in proposals:
        if len(unit["clauses"]) >= 40 or solver.check(domain) != z3.sat:
            continue
        rule = predicate(ast.parse(text, mode="eval").body, scope)
        if any(solver.check(z3.Xor(rule, old)) == z3.unsat for old in existing):
            continue
        contracts.add(unit, "ensures", text, "name heuristic; confirm intent")
        existing.append(rule)


def operational_phrases(env):
    """Exact supported intent phrases. The caller must establish the relevant proof."""
    names = " and ".join(env)
    return {
        "effects": {"no side effects", "no mutation of arguments, no state written, no i/o",
                    "no mutation of arguments", "no i/o", "does not mutate arguments",
                    "no mutation or i/o", "pure: no mutation, state write or i/o",
                    "no mutation, state write or i/o",
                    "no state changes or i/o", "pure"},
        "raises": {"no exceptions", "no exceptions for integer inputs", "never raises",
                   "nothing", "nothing for integer inputs", "none for integer inputs",
                   f"nothing for any integer {names}"},
    }


def operational_match(phrases, kind, text):
    """A leading negation must cover every item in a closed list of effects."""
    if text in phrases.get(kind, ()):
        return True
    if kind != "effects" or not text.startswith("does not "):
        return False
    items = re.split(r", or |, | or ", text[len("does not "):])
    supported = {"modify arguments", "modify its arguments", "mutate arguments", "mutate its arguments",
                 "perform i/o", "write state", "change state", "change any state",
                 "modify global state", "write global state"}
    return 1 <= len(items) <= 4 and all(item in supported for item in items)


def operational_rules(unit, env, branches, lo, hi, module_hash):
    """Only reached for the closed arithmetic subset and a reverified clamp body."""
    if not any(cl["kind"] in ("effects", "raises") for cl in unit["clauses"]):
        return
    # "Any integer input" must hold even outside a caller's declared requirements.
    total = z3.Solver()
    total.set(timeout=150)
    if total.check(lo > hi, *[z3.Not(test) for test, _ in branches]) != z3.unsat:
        return
    phrases = operational_phrases(env)
    for clause in unit["clauses"]:
        kind = clause["kind"]
        if kind not in phrases or (clause.get("evidence") or {}).get("tool") not in (None, "z3-compose"):
            continue
        text = " ".join(clause["text"].lower().split()).removesuffix(".")
        if not operational_match(phrases, kind, text):
            continue
        reason = ("Only local bindings, integer arithmetic, comparisons and pure min/max are reachable."
                  if kind == "effects" else
                  "All reachable bounds are ordered for every integer input. The raising branch is unreachable.")
        contracts.attach(unit, clause, "proved", "z3-compose", reason +
                         " Function bodies only, exact built-in integers and static standard bindings. "
                         "Excludes imports, resource exhaustion and external interrupts.")
        clause["evidence"]["module_digest"] = module_hash


def guarantees(fn, body, unit, call, target, module_hash):
    """Compose a rechecked nearest-point guarantee with guarded caller returns."""
    from . import ranges
    if target.name not in ("clamp", "clip", "clamp_value"):
        return
    model = ranges.translate(target)
    if model is None:
        return
    (value, low, high), raises, returned = model
    nearest = z3.If(value < low, low, z3.If(value > high, high, value))
    proof = z3.Solver()
    proof.set(timeout=150)
    proof.add(z3.Or(raises != (low > high), z3.And(low <= high, returned != nearest)))
    if proof.check() != z3.unsat:
        return
    env, branches, bindings = arguments(fn, body, call, target)
    if "result" in env or any(value is None for _, value in branches):
        return
    x, lo, hi = bindings.values()
    conditions = preconditions(unit, env)
    solver = z3.Solver()
    solver.set(timeout=150)
    solver.add(*conditions)
    if solver.check(lo > hi, *[z3.Not(test) for test, _ in branches]) != z3.unsat:
        return
    operational_rules(unit, env, branches, lo, hi, module_hash)
    infer_index(fn, unit, env, solver)
    result = z3.If(x < lo, lo, z3.If(x > hi, hi, x))
    for test, initial in reversed(branches):
        result = z3.If(test, initial, result)
    check_output(fn, unit, module_hash, solver, env, result,
                 f"Composed with {target.name} after proving its input range and nearest-value rule. Explicit integers, standard built-ins and static bindings.")


def check_output(fn, unit, module_hash, solver, env, result, explanation, proposal=None, counterexamples=None):
    from . import examples
    encoded = {}
    def property_for(expr, value):
        if (isinstance(expr, ast.Compare) and len(expr.ops) == 1 and isinstance(expr.ops[0], ast.Eq)
                and isinstance(expr.left, ast.Name) and expr.left.id == "result"):
            return value == examples.expression(expr.comparators[0], dict(env, result=value))
        return predicate(expr, dict(env, result=value))

    for clause in unit["clauses"]:
        if clause["origin"] == examples.ORIGIN and clause["text"] != proposal:
            continue
        previous = clause.get("evidence") or {}
        if clause["kind"] != "ensures" or previous.get("tool") not in (None, "z3-compose"):
            continue
        try:
            expr = ast.parse(clause["text"], mode="eval").body
            prop = property_for(expr, result)
            if any(isinstance(node, ast.Name) and node.id == "result" for node in ast.walk(expr)):
                arbitrary = property_for(expr, z3.FreshInt("output"))
                if solver.check(z3.Not(arbitrary)) == z3.unsat:
                    contracts.attach(unit, clause, "review_required", "z3-compose",
                                     "Any return value satisfies this rule under the current assumptions. "
                                     "Review the input conditions and whether this case is reachable.")
                    clause["evidence"]["module_digest"] = module_hash
                    continue
        except (SyntaxError, ValueError, RecursionError):
            continue
        encoded[clause["id"]] = prop
        answer = solver.check(z3.Not(prop))
        if answer == z3.unsat:
            status = "proved"
            note = explanation
        elif answer == z3.sat:
            witness = solver.model()
            call = format_call(fn, (witness.eval(v, model_completion=True) for v in env.values()), True)
            status = "refuted"
            actual = witness.eval(result, model_completion=True)
            note = f"{call} returned {actual} under the integer model."
            if counterexamples is not None:
                status = "review_required"
                note = "Could not independently replay the composed counterexample. Check with a native test."
                point = tuple(witness.eval(v, model_completion=True).as_long() for v in env.values())
                counterexamples[clause["id"]] = (point, actual.as_long())
        else:
            continue
        contracts.attach(unit, clause, status, "z3-compose", note)
        clause["evidence"]["module_digest"] = module_hash
    return encoded
