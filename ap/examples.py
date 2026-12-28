"""Learn candidate integer laws from literal examples. Never import or run a project."""
import ast
from collections import Counter
from copy import copy
import doctest
from pathlib import Path

import z3

from .core import python_source
from . import affine_certificate as certificate, composition, contracts

ORIGIN = "integer examples; confirm intent"
TOOL = "z3-examples"
LIMIT = 65536


def integer(node):
    sign = 1
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        node, sign = node.operand, -1
    if isinstance(node, ast.Constant) and type(node.value) is int and node.value.bit_length() <= 192:
        return sign * node.value
    if (isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow)
            and isinstance(node.left, ast.Constant) and type(node.left.value) is int
            and isinstance(node.right, ast.Constant) and type(node.right.value) is int
            and 0 <= node.right.value <= 192 and node.left.value.bit_length() <= 16):
        value = node.left.value ** node.right.value
        if value.bit_length() <= 192:
            return sign * value
    raise ValueError("not a small integer literal")


def candidates(name):
    p = Path(name)
    test = "test_" + p.name
    return {str(parent / test) for parent in (Path("tests"), Path("tests") / p.parent,
                                              p.parent, p.parent / "tests")}


def read_bytes(db, path):
    try:
        file = db.root / db.relative(path)
        if file.is_file() and file.stat().st_size <= LIMIT:
            with file.open("rb") as stream:
                raw = stream.read(LIMIT + 1)
            if len(raw) <= LIMIT:
                return raw
    except (OSError, ValueError, RecursionError):
        pass


def parse_test(raw):
    try:
        if raw is not None:
            return ast.parse(python_source(raw))
    except (SyntaxError, ValueError, RecursionError):
        pass


def read_test(db, path):
    return parse_test(read_bytes(db, path))


def input_snapshot(db, name):
    """Capture eligible files once. Hash the same bytes that feed the static parser."""
    return {path: raw for path in sorted(candidates(name))
            if (raw := read_bytes(db, path)) is not None}


def input_issue(db, contract, hashes=None):
    name = contract["path"]
    if not name.endswith(".py") or contracts.role(name) != "code":
        return
    saved = contract.get("example_inputs")
    if saved is None and (db.root / db.relative(name)).stat().st_size > LIMIT:
        return  # External inference is disabled for large source modules.
    if hashes is None:
        hashes = {p: contracts.digest(raw) for p, raw in input_snapshot(db, name).items()}
    if saved is None:
        if hashes or any(unit.get("example_conflict") or any(
                cl["origin"] == ORIGIN or (cl.get("evidence") or {}).get("tool") == TOOL
                for cl in unit["clauses"]) for unit in contract["units"].values()):
            return "External example inputs were not recorded. Refresh this older contract."
        return
    if not isinstance(saved, dict) or not set(saved).issubset(candidates(name)):
        return "Invalid example input record. Refresh this contract."
    changed = sorted(p for p in saved.keys() | hashes.keys() if saved.get(p) != hashes.get(p))
    if changed:
        return "Example inputs changed since analysis. Review " + ", ".join(changed) + "."


def ensure_current(db, contract):
    if "example_inputs" in contract and (issue := input_issue(db, contract)):
        raise ValueError(issue + " Refresh the contract and retry.")


def affected(db, changed):
    """Follow test-only edits including deletion of a previously used example file."""
    tests = {n for n in changed if Path(n).name.startswith("test_") and n.endswith(".py")}
    if not tests:
        return set()
    result = set()
    for path in sorted(tests)[:40]:
        tree = read_test(db, path)
        for node in tree.body if tree else ():
            if name := composition.module_path(path, node):
                if path in candidates(name) and (db.root/name).is_file():
                    result.add(name)
    for name in contracts.paths(db):
        if name.endswith(".py") and candidates(name) & tests:
            result.add(name)
    return result


def pytest_names(tree):
    """Recognize pytest imports without resolving attributes on live objects."""
    marks, params = set(), set()
    for stmt in tree.body:
        if not isinstance(stmt, (ast.Import, ast.ImportFrom)):
            continue
        for item in stmt.names:
            alias = item.asname or item.name
            if isinstance(stmt, ast.Import) and item.name == "pytest" and unambiguous(tree, alias):
                marks.add(alias + ".mark.parametrize")
                params.add(alias + ".param")
            elif (isinstance(stmt, ast.ImportFrom) and not stmt.level and stmt.module == "pytest"
                  and item.name in ("mark", "param") and unambiguous(tree, alias)):
                if item.name == "mark":
                    marks.add(alias + ".parametrize")
                else:
                    params.add(alias)
    return marks, params


def dotted(node):
    parts = []
    while isinstance(node, ast.Attribute) and len(parts) < 3:
        parts.append(node.attr)
        node = node.value
    if isinstance(node, ast.Name):
        return ".".join([node.id, *reversed(parts)])


def test_functions(tree):
    """Read plain tests and direct unittest methods without loading the test module."""
    bases = set()
    for node in tree.body:
        if not isinstance(node, (ast.Import, ast.ImportFrom)):
            continue
        for item in node.names:
            key = item.asname or item.name
            if isinstance(node, ast.Import) and item.name == "unittest" and unambiguous(tree, key):
                bases.add(key + ".TestCase")
            elif (isinstance(node, ast.ImportFrom) and not node.level and node.module == "unittest"
                  and item.name == "TestCase" and unambiguous(tree, key)):
                bases.add(key)
    names = Counter(getattr(n, "name", None) for n in tree.body)
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name.startswith("test_") and names[node.name] == 1:
            yield node
        if (not isinstance(node, ast.ClassDef) or len(node.bases) != 1
                or dotted(node.bases[0]) not in bases):
            continue
        methods = Counter(getattr(n, "name", None) for n in node.body)
        plain = names[node.name] == 1 and not node.decorator_list and not node.keywords and all(
            isinstance(m, ast.FunctionDef) and m.name.startswith("test")
            or isinstance(m, ast.Expr) and isinstance(m.value, ast.Constant)
            and isinstance(m.value.value, str) for m in node.body)
        for method in node.body:
            if not isinstance(method, ast.FunctionDef) or not method.name.startswith("test"):
                continue
            fn = copy(method)
            fn.name = node.name + "." + method.name
            fn.body = []
            args = method.args
            safe = (plain and methods[method.name] == 1 and not method.decorator_list and len(args.args) == 1
                    and not args.posonlyargs and not args.kwonlyargs and not args.defaults
                    and not args.vararg and not args.kwarg)
            receiver = args.args[0].arg if args.args else ""
            for stmt in method.body:
                call = stmt.value if isinstance(stmt, ast.Expr) else None
                if (isinstance(call, ast.Call) and isinstance(call.func, ast.Attribute)
                        and isinstance(call.func.value, ast.Name) and call.func.value.id == receiver
                        and call.func.attr == "assertEqual" and len(call.args) == 2 and not call.keywords):
                    expr = ast.Compare(left=call.args[0], ops=[ast.Eq()], comparators=[call.args[1]])
                    stmt = ast.copy_location(ast.Assert(test=expr, msg=None), stmt)
                fn.body.append(stmt)
            if safe and not any(isinstance(n, ast.Name) and n.id == receiver for n in ast.walk(fn)):
                fn.args = copy(args)
                fn.args.args = []
            else:
                # Still report unchecked assertions for decorated or customized methods.
                fn.decorator_list = [ast.Constant(value=None)]
            yield fn


def result_binding(fn):
    """Accept one initial call assigned to a fresh name before straight-line assertions."""
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    if len(body) < 2 or not isinstance(body[0], ast.Assign):
        return None
    first = body[0]
    if (len(first.targets) != 1 or not isinstance(first.targets[0], ast.Name)
            or not isinstance(first.value, ast.Call)
            or not all(isinstance(stmt, ast.Assert) for stmt in body[1:])):
        return None
    key = first.targets[0].id
    if any(isinstance(n, ast.Name) and n.id == key for n in ast.walk(first.value)):
        return None
    if any(isinstance(n, (ast.NamedExpr, ast.Yield, ast.YieldFrom)) for n in ast.walk(fn)):
        return None
    return key, first.value


def parameter_rows(fn, marks, params):
    """Bind a static pytest table by column name. Ignore unsupported tables as a unit."""
    args = fn.args
    if args.posonlyargs or args.vararg or args.kwarg or args.defaults or any(args.kw_defaults):
        return []
    actual = [a.arg for a in args.args + args.kwonlyargs]
    if not fn.decorator_list:
        body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
        if actual or (not all(isinstance(stmt, ast.Assert) for stmt in body) and not result_binding(fn)):
            return []
        return [({}, None)]
    if len(fn.decorator_list) != 1:
        return []
    call = fn.decorator_list[0]
    if not isinstance(call, ast.Call) or dotted(call.func) not in marks or len(call.args) > 2:
        return []
    options = dict(zip(("argnames", "argvalues"), call.args))
    for kw in call.keywords:
        if kw.arg not in ("argnames", "argvalues", "ids") or kw.arg in options:
            return []
        options[kw.arg] = kw.value
    keys, rows = options.get("argnames"), options.get("argvalues")
    if not isinstance(rows, (ast.List, ast.Tuple)) or not 1 <= len(rows.elts) <= 80:
        return []
    ids = options.get("ids")
    if ids is not None and (not isinstance(ids, (ast.List, ast.Tuple))
            or len(ids.elts) != len(rows.elts) or not all(
                isinstance(x, ast.Constant) and type(x.value) is str for x in ids.elts)):
        return []
    single = False
    if isinstance(keys, ast.Constant) and type(keys.value) is str:
        names = [name.strip() for name in keys.value.split(",") if name.strip()]
        single = len(names) == 1
    elif isinstance(keys, (ast.List, ast.Tuple)) and all(
            isinstance(x, ast.Constant) and type(x.value) is str for x in keys.elts):
        names = [x.value for x in keys.elts]
    else:
        return []
    if not 1 <= len(names) <= 4 or len(set(names)) != len(names) or sorted(actual) != sorted(names):
        return []
    if any(isinstance(n, ast.Name) and n.id in names and not isinstance(n.ctx, ast.Load)
           for n in ast.walk(fn)):
        return []
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    if not all(isinstance(stmt, ast.Assert) for stmt in body) and not result_binding(fn):
        return []
    bound = []
    for index, row in enumerate(rows.elts, 1):
        if isinstance(row, ast.Call) and dotted(row.func) in params:
            if len(row.keywords) > 1 or any(kw.arg != "id" or not isinstance(kw.value, ast.Constant)
                    or type(kw.value.value) is not str for kw in row.keywords):
                return []
            values = row.args
        elif single:
            values = [row]
        elif isinstance(row, (ast.Tuple, ast.List)):
            values = row.elts
        else:
            return []
        if len(values) != len(names):
            return []
        try:
            bound.append((dict(zip(names, map(integer, values))), f"{row.lineno} (row {index})"))
        except ValueError:
            return []
    return bound


def resolve(node, env):
    if isinstance(node, ast.Name) and node.id in env:
        return env[node.id]
    return integer(node)


def sample_arguments(call, fn, env):
    """Only use valid calls, in declaration order, including omitted integer defaults."""
    if not fn or len(call.args) + len(call.keywords) > 3:
        raise ValueError("unsupported example signature")
    bound = composition.bind_call(call, fn, env, lambda node, scope: resolve(node, scope))
    values = []
    for argument in bound.values():
        if type(argument) is int:
            values.append(argument)
        else:
            literal = z3.simplify(argument)
            if not z3.is_int_value(literal):
                raise ValueError("nonliteral default")
            values.append(literal.as_long())
    return tuple(values)


class AssertionOrigin(str):
    """A printable source location with an optional, transient comparison collector."""


def collect(db, name, source=None, contract=None, trace=None):
    if source is None:
        source = read_test(db, name)
    functions = {}
    for statement in source.body if source else ():
        if isinstance(statement, ast.FunctionDef):
            functions[statement.name] = statement if statement.name not in functions else None
    out = {}
    snapshot = input_snapshot(db, name)
    if contract is not None:
        hashes = {p: contracts.digest(raw) for p, raw in snapshot.items()}
        contract.setdefault("example_inputs", hashes)
        if issue := input_issue(db, contract, hashes):
            raise ValueError(issue + " Refresh the contract and retry.")
    for path, raw in snapshot.items():
        tree = parse_test(raw)
        if tree is None:
            continue
        aliases = {}
        safe_aliases = {}
        for node in tree.body:
            if composition.module_path(path, node) == name:
                for item in node.names:
                    aliases[item.asname or item.name] = item.name
        if not aliases:
            continue
        marks, params = pytest_names(tree)
        for fn in test_functions(tree):
            bindings = parameter_rows(fn, marks, params)
            if not bindings:
                continue
            binding = result_binding(fn)
            for stmt in fn.body:
                if not isinstance(stmt, ast.Assert):
                    continue
                test = stmt.test
                if not (isinstance(test, ast.Compare) and len(test.ops) == 1
                        and isinstance(test.ops[0], ast.Eq)):
                    continue
                call, expected = test.left, test.comparators[0]
                if binding:
                    key, value = binding
                    if isinstance(call, ast.Name) and call.id == key:
                        call = value
                    if isinstance(expected, ast.Name) and expected.id == key:
                        expected = value
                if isinstance(expected, ast.Call):
                    call, expected = expected, call
                if not (isinstance(call, ast.Call) and isinstance(call.func, ast.Name)
                        and call.func.id in aliases):
                    continue
                key = call.func.id
                if key not in safe_aliases:
                    safe_aliases[key] = unambiguous(tree, key)
                if not safe_aliases[key]:
                    continue
                if key in bindings[0][0] or len(call.args) > 3:
                    continue
                for env, location in bindings:
                    if len(out.get(aliases[key], [])) > 80:
                        break
                    try:
                        values = sample_arguments(call, functions.get(aliases[key]), env)
                        origin = f"{path}:{location or stmt.lineno}"
                        if trace is not None:
                            origin = AssertionOrigin(origin)
                            origin.trace = trace
                            origin.site = (path, fn.name, stmt.lineno, stmt.col_offset, location)
                        entry = (values, resolve(expected, env), origin)
                    except ValueError:
                        continue
                    out.setdefault(aliases[key], []).append(entry)
    return out


def unambiguous(tree, key):
    imports = 0
    for n in ast.walk(tree):
        if isinstance(n, ast.alias):
            if n.name == "*":
                return False
            imports += (n.asname or n.name.split(".")[0]) == key
        if (isinstance(n, ast.Name) and n.id == key and not isinstance(n.ctx, ast.Load)
                or isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.ExceptHandler,
                                  ast.MatchAs, ast.MatchStar)) and n.name == key
                or isinstance(n, ast.MatchMapping) and n.rest == key):
            return False
    return imports == 1


def doc_examples(fn, unit=None):
    """Read independent calls only. Expected doctest output is text, never an expression."""
    doc = ast.get_docstring(fn, clean=False) or ""
    if unit is not None:
        unit.pop("docstring_check", None)
    if ">>>" not in doc:
        return
    try:
        cases = doctest.DocTestParser().get_examples(doc)
    except ValueError:
        if unit is not None:
            unit["docstring_check"] = dict(parse_error=True)
        return
    if cases and unit is not None:
        unit["docstring_check"] = dict(total=len(cases), matched=0, mismatched=0, unchecked=len(cases))
    for i, case in enumerate(cases[:40], 1):
        if case.options.get(doctest.SKIP):
            continue
        try:
            call = ast.parse(case.source.strip(), mode="eval").body
            if not (isinstance(call, ast.Call) and isinstance(call.func, ast.Name)
                    and call.func.id == fn.name):
                break
            if any(isinstance(n, (ast.NamedExpr, ast.Call, ast.Attribute, ast.Subscript))
                   for n in ast.walk(call) if n is not call):
                break
        except (SyntaxError, ValueError, RecursionError):
            # Setup statements may change bindings for every subsequent call.
            break
        if case.options or "#" in case.source or case.exc_msg:
            continue
        try:
            expected = int(case.want)
            if expected.bit_length() > 192 or case.want != str(expected) + "\n":
                continue
            yield sample_arguments(call, fn, {}), expected, f"docstring:{i}"
        except (ValueError, SyntaxError, RecursionError):
            continue


def input_conditions(unit, env):
    """All modeled arguments are exact integers. Never accept a prefix of a restriction."""
    declarations = {f"{name} is an {kind}" for name in env
                    for kind in ("integer", "exact built-in integer")}
    conditions = [cl for cl in unit["clauses"] if cl["kind"] == "requires"
                  and cl["text"].strip().removesuffix(".") not in declarations
                  and not composition.exact_integer_requirement(cl["text"], env)]
    return composition.preconditions(dict(clauses=conditions), env)


def compare_examples(fn, unit, env, result, samples, solver=None):
    """Count only literal outcomes evaluated in the supported integer model."""
    points = []
    if not samples or not 1 <= len(env) <= 3:
        return points
    if len(samples) > 80:
        unit["example_review"] = "Only the first 80 literal examples were considered. Review the remaining cases."
    composed = solver is not None
    if not composed and any(cl["kind"] == "requires" for cl in unit["clauses"]):
        solver = z3.Solver()
        solver.set(timeout=125)
        try:
            solver.add(*input_conditions(unit, env))
        except (ValueError, SyntaxError, RecursionError, z3.Z3Exception):
            unit["example_review"] = ("Literal examples unchecked. An input requirement could not be "
                                      "interpreted. Use an integer comparison or type(parameter) is int.")
            return points
    for args, expected, origin in samples[:80]:
        if len(args) != len(env):
            continue
        binding = [(value, z3.IntVal(arg)) for value, arg in zip(env.values(), args)]
        if solver is not None:
            allowed = solver.check(*[x == y for x, y in binding])
            if allowed == z3.unknown:
                unit["example_review"] = "Could not decide whether an example satisfies the input requirements."
                continue
            if allowed != z3.sat:
                continue
        got = z3.simplify(z3.substitute(result, *binding))
        if not z3.is_int_value(got):
            continue
        same = got.as_long() == expected
        if isinstance(origin, AssertionOrigin):
            origin.trace[origin.site] = dict(line=origin.site[2], location=str(origin),
                                           call=composition.format_call(fn, args),
                                           expected=expected, modeled=got.as_long(), matched=same,
                                           symbol=fn.name)
        if origin.startswith("docstring:") and "docstring_check" in unit:
            report = unit["docstring_check"]
            report["matched" if same else "mismatched"] += 1
            report["unchecked"] -= 1
        if not same:
            model = "composed integer" if composed else "integer"
            unit.setdefault("example_conflict", f"{origin} expects {composition.format_call(fn, args)} "
                            f"to return {expected}. The {model} model returns {got}.")
        points.append((args, expected, origin))
    # Preserve contradictions in the inspected prefix without fitting a partial data set.
    return points if len(samples) <= 80 and not unit.get("example_review") else []


def expression(node, env):
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult)):
        a, b = expression(node.left, env), expression(node.right, env)
        if isinstance(node.op, ast.Mult):
            if not (z3.is_int_value(a) or z3.is_int_value(b)):
                raise ValueError("nonlinear multiplication")
            return a * b
        return a + b if isinstance(node.op, ast.Add) else a - b
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return z3.simplify(-expression(node.operand, env))
    if isinstance(node, ast.IfExp):
        return z3.If(composition.predicate(node.test, env),
                     expression(node.body, env), expression(node.orelse, env))
    if isinstance(node, ast.Name) and node.id in env:
        return env[node.id]
    return z3.IntVal(integer(node))


def fit(points, names):
    """Require one unique affine candidate and at least one extra distinct input."""
    if len({args for args, _, _ in points}) < len(names) + 2:
        return
    coeff = [z3.FreshInt("factor") for _ in range(len(names) + 1)]
    solver = z3.Solver()
    solver.set(timeout=100)
    for args, expected, _ in points:
        solver.add(sum(a * b for a, b in zip(coeff, args)) + coeff[-1] == expected)
    if solver.check() != z3.sat:
        return
    values = [solver.model().eval(x, model_completion=True).as_long() for x in coeff]
    if not any(values[:-1]) or solver.check(z3.Or(*[x != y for x, y in zip(coeff, values)])) != z3.unsat:
        return
    return format_affine(names, values)


def format_affine(names, values):
    terms = []
    for key, val in zip([*names, None], values):
        if val:
            term = str(abs(val)) if key is None else key if abs(val) == 1 else f"{key} * {abs(val)}"
            terms.append((" - " if val < 0 else " + ") + term)
    if not terms:
        return "0"
    sign = "-" if terms[0].startswith(" -") else ""
    return sign + "".join(terms)[3:]


def fit_threshold(points, names):
    """Infer two integer lines from examples alone, with an observed transition."""
    if len(names) != 1 or not points or len(points) > 80:
        return
    rows = {}
    for args, expected, _ in points:
        x, = args
        if rows.setdefault(x, expected) != expected:
            return
    if len(rows) < 5:
        return
    parts = threshold_parts(rows)
    if parts:
        cutoff, left, right = parts
        rule = (f"({format_affine(names, left)} if {names[0]} <= {cutoff} "
                f"else {format_affine(names, right)})")
        if len(rule) <= 190:
            return rule


def threshold_parts(rows, prefer_zero=False):
    ordered = sorted(rows.items())

    def line(a, b):
        slope, rem = divmod(b[1] - a[1], b[0] - a[0])
        offset = a[1] - slope * a[0]
        if not rem and max(slope.bit_length(), offset.bit_length()) <= 192:
            return slope, offset

    left = line(*ordered[:2])
    right = line(*ordered[-2:])
    if not left or not right or left == right:
        return
    splits = range(2, len(ordered) - 1)
    if prefer_zero:
        splits = sorted(splits, key=lambda i: abs(ordered[i-1][0]))
    for i in splits:
        cutoff = ordered[i-1][0]
        if ordered[i][0] != cutoff + 1:
            continue
        if all(m*x + b == y for part, (m, b) in ((ordered[:i], left), (ordered[i:], right))
               for x, y in part):
            return cutoff, left, right


def fit_relative(points, names):
    """Fit output = weight*y + f(x-y) from literal observations alone."""
    if len(names) != 2 or not 6 <= len(points) <= 80:
        return
    observed = {}
    weight = None
    for (x, y), value, _ in points:
        base, previous = observed.setdefault(x-y, (y, value))
        if base != y:
            shift, remainder = divmod(value - previous, y - base)
            if remainder or (weight is not None and weight != shift):
                return
            weight = shift
    if weight is None or len(observed) < 5:
        return
    rows = {}
    for (x, y), value, _ in points:
        residual = value - weight*y
        if rows.setdefault(x-y, residual) != residual:
            return
    parts = threshold_parts(rows, prefer_zero=True)
    if not parts:
        return
    cutoff, left, right = parts
    if max(abs(cutoff), abs(weight-left[0]), abs(weight-right[0])).bit_length() > 128:
        return
    def render(line):
        m, b = line
        return format_affine(names, (m, weight-m, b))
    boundary = format_affine(names[1:], (1, cutoff))
    rule = f"({render(left)} if {names[0]} <= {boundary} else {render(right)})"
    if len(rule) <= 190:
        return rule


class TranslationFailure(ValueError):
    pass


def check_affine_model(fn, raw, env, result):
    """Validate the actual Z3 output expression over the full input domain."""
    try:
        names, reference = certificate.source_form(raw, fn.name)
    except certificate.Unsupported:
        return None
    if names != list(env):
        raise TranslationFailure("Parameter order differs from the source. Proof withheld.")
    variables = list(env.values())
    def value_at(active):
        pairs = [(v, z3.IntVal(int(i == active))) for i, v in enumerate(variables)]
        value = z3.simplify(z3.substitute(result, *pairs))
        if not z3.is_int_value(value):
            raise TranslationFailure("Could not reconstruct the integer model. Proof withheld.")
        return value.as_long()
    offset = value_at(-1)
    vector = [value_at(i) - offset for i in range(len(names))] + [offset]
    if vector != reference:
        raise TranslationFailure("Translation mismatch for " + fn.name + ". Proof withheld.")
    normalized = sum(k * var for k, var in zip(vector, variables)) + offset
    solver = z3.Solver()
    solver.set(timeout=150)
    verdict = solver.check(result != normalized)
    if verdict != z3.unsat:
        reason = "Translation mismatch" if verdict == z3.sat else "Translation validation inconclusive"
        raise TranslationFailure(reason + " for " + fn.name + ". Proof withheld.")
    return dict(format=certificate.FORMAT, sha256=contracts.digest(raw), symbol=fn.name,
                parameters=names, coefficients=vector, scope=certificate.SCOPE)


def encoded_decision(result, env):
    """Read the actual solver term using parameter identities, independently of Python ASTs."""
    from .finite_certificate import encoded_form
    def vector(term):
        tree, _ = composition.export_equality(term == term, env, list(env))
        return list(encoded_form(tree, len(env)))
    if result.decl().kind() != z3.Z3_OP_ITE:
        return ["int", vector(result)]
    guard, yes, no = result.children()
    if z3.is_and(guard) and guard.num_args() == 1:
        guard = guard.arg(0)
    op = guard.decl().kind()
    tags = {z3.Z3_OP_LT: "lt", z3.Z3_OP_LE: "le", z3.Z3_OP_GT: "lt", z3.Z3_OP_GE: "le",
            z3.Z3_OP_EQ: "eq", z3.Z3_OP_DISTINCT: "ne"}
    if op not in tags or guard.num_args() != 2:
        raise ValueError("Unexpected guard encoding")
    left, right = map(vector, guard.children())
    if op in (z3.Z3_OP_GT, z3.Z3_OP_GE):
        left, right = right, left
    if tags[op] in ("eq", "ne"):
        left, right = sorted([left, right])
    return ["if", [tags[op], left, right], encoded_decision(yes, env), encoded_decision(no, env)]


def validated_decision(fn, raw, env, result, claim=None):
    try:
        names, node = certificate.source_expression(raw, fn.name)
        if claim is not None:
            node = certificate.claim_expression(claim)
        reference = certificate.decision(node, names)
    except certificate.Unsupported:
        return None
    reason = "Claim translation mismatch" if claim is not None else "Translation mismatch"
    try:
        encoding = encoded_decision(result, env)
        if names != list(env) or encoding != reference:
            raise ValueError("Guard or arithmetic differs from source")
        return encoding
    except (ValueError, TypeError, KeyError, RecursionError, z3.Z3Exception) as exc:
        raise TranslationFailure(reason + " for " + fn.name + ". Proof withheld.") from exc


def scoped_proof(fn, raw, unit, clause, env, result, expected, conditions, solver, sha):
    """Accept a restricted proof only after solver-free replay of all three translations."""
    if solver.check(*conditions) != z3.sat:
        return "Input requirements are contradictory or could not be shown feasible. Review them."
    model = solver.model()
    point = [model.eval(v, model_completion=True).as_long() for v in env.values()]
    rules = [cl["text"] for cl in unit["clauses"] if cl["kind"] == "requires"]

    def comparisons(condition):
        if z3.is_and(condition):
            for child in condition.children():
                yield from comparisons(child)
        else:
            yield encoded_decision(z3.If(condition, 1, 0), env)[1]

    try:
        artifact = dict(format=certificate.SCOPED, sha256=sha, symbol=fn.name, claim=clause["text"],
                        parameters=list(env), encoding=encoded_decision(result, env),
                        claim_encoding=encoded_decision(expected, env), requires=rules,
                        guards=[g for condition in conditions for g in comparisons(condition)],
                        feasible_input=point, scope=certificate.SCOPE)
    except (ValueError, TypeError, RecursionError, z3.Z3Exception):
        return "Could not validate the restricted encoding. Review the input requirements."
    try:
        checked = contracts.ReplayedCertificate(raw, fn.name, clause["text"], artifact, rules)
    except (certificate.Unsupported, SyntaxError, RecursionError):
        return "Independent replay could not establish this rule under the input requirements."
    except ValueError as exc:
        raise TranslationFailure("Restricted translation mismatch. Proof withheld.") from exc
    contracts.attach(unit, clause, "proved", TOOL,
                     "Proved only for exact integers satisfying the input requirements. "
                     "Independent replay checked the requirements, both expressions and a feasible input.")
    clause["evidence"].update(module_digest=sha, certificate=checked)
    return None


def attach_formula(fn, raw, unit, clause, note, model, sha):
    artifact = None
    if model is not None:
        try:
            artifact = contracts.ReplayedCertificate(raw, fn.name, clause["text"],
                                                    dict(model, claim=clause["text"]))
        except certificate.Unsupported:
            pass
        except ValueError as exc:
            raise TranslationFailure("Claim translation mismatch. Proof withheld.") from exc
    contracts.attach(unit, clause, "proved", TOOL, note)
    evidence = clause["evidence"]
    evidence["module_digest"] = sha
    if artifact:
        evidence["certificate"] = artifact


def analyze(fn, unit, points, constants, sha, raw, request=None):
    names = composition.params(fn)
    if not 1 <= len(names) <= 3 or "result" in names or len(set(names)) != len(names):
        return
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    if not body or not isinstance(body[-1], ast.Return):
        return
    env = {name: z3.FreshInt("input") for name in names}
    values = {**constants, **env}
    expanded = body[-1].value
    if len(body) > 1:
        # The checker independently substitutes locals. Build the solver model
        # in execution order, keeping local names out of the contract namespace.
        _, expanded = certificate.source_expression(raw, fn.name)
        values = dict(env)
        for stmt in body[:-1]:
            if not (isinstance(stmt, ast.Assign) and len(stmt.targets) == 1
                    and isinstance(stmt.targets[0], ast.Name) and stmt.targets[0].id not in values):
                return
            values[stmt.targets[0].id] = expression(stmt.value, values)
    node = body[-1].value
    if isinstance(node, ast.Call):
        if not (isinstance(node.func, ast.Name) and node.func.id in ("min", "max")
                and not node.keywords and len(node.args) == 2
                and all(isinstance(a, ast.Name) and a.id in env for a in node.args)):
            return
        a, b = (env[arg.id] for arg in node.args)
        result = z3.If(a <= b if node.func.id == "min" else a >= b, a, b)
    else:
        result = expression(node, values)
    model_form = check_affine_model(fn, raw, env, result)
    type_requested = any(cl["kind"] == "ensures" and cl["text"] == certificate.TYPE_CLAIM
                         for cl in unit["clauses"])
    branch = None
    if isinstance(expanded, (ast.IfExp, ast.Call)) or type_requested:
        branch = validated_decision(fn, raw, env, result)
        if isinstance(node, ast.Call) and branch is None:
            return
    def decision_model(expected):
        return dict(format=certificate.BRANCH, sha256=sha, symbol=fn.name, parameters=names,
                    encoding=branch, claim_encoding=expected, return_type="int", scope=certificate.SCOPE)
    # expression() has accepted every reachable branch as a closed combination
    # of integer literals, fixed names, comparisons and total arithmetic.
    phrases = composition.operational_phrases(env)
    for clause in unit["clauses"]:
        text = " ".join(clause["text"].lower().split()).removesuffix(".")
        if (composition.operational_match(phrases, clause["kind"], text)
                and (clause.get("evidence") or {}).get("tool") in (None, "integer-body")):
            contracts.attach(unit, clause, "proved", "integer-body",
                             "Return and local expressions use only total integer operations. "
                             "Assumes exact built-in integers and static bindings. Excludes imports, "
                             "resource exhaustion and external interrupts.")
            clause["evidence"]["module_digest"] = sha
    points = compare_examples(fn, unit, env, result, points)
    guess = fit(points, names)
    threshold = None
    if guess is None and branch is not None and branch[0] == "if" and not unit.get("example_conflict"):
        threshold = fit_threshold(points, names) or fit_relative(points, names)
        guess = threshold
    proposed = restricted = None
    proposal_model = model_form
    if guess:
        expected = expression(ast.parse(guess, mode="eval").body, env)
        solver = z3.Solver()
        solver.set(timeout=125)
        verdict = solver.check(result != expected)
        if verdict == z3.unsat:
            proposed = "result == " + guess
            if threshold:
                checked = validated_decision(fn, raw, env, expected, proposed)
                if checked is None:
                    proposed = None
                else:
                    try:
                        if not certificate.equivalent_decisions(branch, checked):
                            raise TranslationFailure("Independent threshold check disagrees with the solver. Proof withheld.")
                        proposal_model = decision_model(checked)
                    except certificate.Unsupported:
                        proposed = None
        elif (verdict == z3.sat and not unit.get("example_conflict")
              and any(c["kind"] == "requires" for c in unit["clauses"])):
            # Examples suggest the formula, never the restrictions. Keep the
            # candidate private until a separate checker establishes it.
            restricted = "result == " + guess
            candidate_value = expected
    # Existing developer formulas can express the same rule in another order.
    # Prove them independently before considering an additional inferred clause.
    equivalent = False
    for clause in unit["clauses"]:
        if clause["kind"] != "ensures" or (clause.get("evidence") or {}).get("tool") not in (None, TOOL):
            continue
        if clause["text"] == certificate.TYPE_CLAIM and branch is not None:
            attach_formula(fn, raw, unit, clause,
                           "Every supported return branch produces an exact built-in int for exact integer inputs.",
                           decision_model(["type", "int"]), sha)
            continue
        if clause["origin"] == ORIGIN and clause["text"] not in (proposed, restricted):
            continue
        try:
            test = ast.parse(clause["text"], mode="eval").body
            if not (isinstance(test, ast.Compare) and len(test.ops) == 1 and isinstance(test.ops[0], ast.Eq)
                    and isinstance(test.left, ast.Name) and test.left.id == "result"):
                continue
            inputs = env
            if clause is request:
                # The planner documents argN as positional. Never mix the two namespaces.
                positional = {f"arg{i}": value for i, value in enumerate(env.values())}
                if any(isinstance(n, ast.Name) and n.id in positional for n in ast.walk(test)):
                    if any(k in env and k != original for k, original in zip(positional, env)):
                        continue
                    inputs = positional
            expected = expression(test.comparators[0], inputs)
        except (SyntaxError, ValueError, RecursionError):
            continue
        solver = z3.Solver()
        solver.set(timeout=125)
        formula_model = model_form
        if inputs is env and ((branch is not None and branch[0] == "if")
                              or isinstance(test.comparators[0], ast.IfExp)):
            checked = validated_decision(fn, raw, env, expected, clause["text"])
            if checked is not None and branch is not None and (checked == branch or len(names) <= 2):
                formula_model = decision_model(checked)
        witness = None
        verdict = solver.check(result != expected)
        if verdict == z3.unsat:
            status = "proved"
            equivalent = True
            note = proof_note(points)
        elif verdict == z3.sat and (clause is request or clause["origin"] in ("confirmed via CLI", "agent")
                                   or clause["origin"] == ORIGIN and clause["text"] == restricted):
            # A universal equality can be disproved outside the allowed domain.
            # Only show a witness after solving again with every declared condition.
            try:
                conditions = input_conditions(unit, env)
                scoped = solver.check(result != expected, *conditions)
            except (ValueError, SyntaxError, RecursionError, z3.Z3Exception):
                scoped = z3.unknown
            if scoped == z3.sat:
                model = solver.model()
                values = [model.eval(x, model_completion=True).as_long() for x in env.values()]
                witness = dict(format=certificate.WITNESS, sha256=sha, symbol=fn.name,
                               claim=clause["text"], parameters=names, inputs=values,
                               requires=[c["text"] for c in unit["clauses"] if c["kind"] == "requires"],
                               expected=model.eval(expected).as_long(), actual=model.eval(result).as_long(),
                               scope=certificate.SCOPE)
                try:
                    note = certificate.verify_witness(raw, fn.name, clause["text"], witness["requires"], witness)
                except (certificate.Unsupported, SyntaxError, RecursionError):
                    witness = None
                    status = "review_required"
                    note = "Could not replay the candidate counterexample. Check with a native test."
                except ValueError as exc:
                    raise TranslationFailure("Counterexample witness mismatch. Refutation withheld.") from exc
                else:
                    status = "refuted"
                    if clause["origin"] == ORIGIN:
                        note += " This rule came from examples. Review the intended behavior."
            elif scoped == z3.unsat and inputs is env:
                note = scoped_proof(fn, raw, unit, clause, env, result, expected, conditions, solver, sha)
                if note is None:
                    equivalent = True
                    if clause["origin"] == ORIGIN:
                        clause["evidence"]["note"] += example_note(points)
                    continue
                status = "review_required"
            else:
                status = "review_required"
                note = ("The formulas differ only outside the input requirements. Review the domain "
                        "before relying on this claim." if scoped == z3.unsat else
                        "Could not establish a counterexample within the input requirements. "
                        "Check the conditions or use a native test.")
        else:
            continue
        if status == "proved":
            attach_formula(fn, raw, unit, clause, note, formula_model, sha)
        else:
            contracts.attach(unit, clause, status, TOOL, note)
            clause["evidence"]["module_digest"] = sha
            if witness is not None:
                clause["evidence"]["witness"] = witness
    if (restricted and not equivalent and len(unit["clauses"]) < 40
            and not any(c["kind"] == "ensures" and c["text"] == restricted for c in unit["clauses"])):
        conditions = input_conditions(unit, env)
        solver = z3.Solver()
        solver.set(timeout=125)
        if solver.check(result != candidate_value, *conditions) == z3.unsat:
            staged = dict(unit, clauses=list(unit["clauses"]))
            candidate = contracts.add(staged, "ensures", restricted, ORIGIN)
            if scoped_proof(fn, raw, staged, candidate, env, result, candidate_value,
                            conditions, solver, sha) is None:
                candidate["evidence"]["note"] += example_note(points)
                unit["clauses"].append(candidate)
                unit["next"] = staged["next"]
    if proposed and not equivalent and len(unit["clauses"]) < 40 and not any(c["kind"] == "ensures" and c["text"] == proposed
                                               for c in unit["clauses"]):
        clause = contracts.add(unit, "ensures", proposed, ORIGIN)
        attach_formula(fn, raw, unit, clause, proof_note(points), proposal_model, sha)


def proof_note(points):
    return "Proved for all exact integer inputs under static bindings." + example_note(points)


def example_note(points):
    count = len({args for args, _, _ in points})
    note = ""
    if count:
        sources = sorted({where.rsplit(":", 1)[0] for _, _, where in points})
        note += f" Inspected {count} distinct inputs from {', '.join(sources)} without running tests."
    return note


def named_equality(text):
    """Route named result equalities to the integer checker. Leave argN to its adapter."""
    if not text.isascii() or not text.isprintable() or "#" in text or len(text) > 500:
        return False
    try:
        node = ast.parse(text, mode="eval").body
    except (SyntaxError, ValueError, RecursionError):
        return False
    if not (isinstance(node, ast.Compare) and len(node.ops) == 1 and isinstance(node.ops[0], ast.Eq)
            and isinstance(node.left, ast.Name) and node.left.id == "result"):
        return False
    names = {v.id for v in ast.walk(node.comparators[0]) if isinstance(v, ast.Name)}
    return bool(names) and not any(k == "result" or k.startswith("arg") and k[3:].isdigit() for k in names)


def infer(db, contract, raw, request=None, trace=None):
    name = contract["path"]
    if len(raw) > LIMIT or contracts.digest(raw) != contract["sha256"] or contracts.role(name) != "code":
        return
    try:
        tree = ast.parse(python_source(raw))
    except (SyntaxError, ValueError, RecursionError):
        return
    samples = collect(db, name, tree, contract, trace)
    constants = {}
    # Accept module constants only in a declarative module. No imports, calls,
    # decorators or executable initializers can supply their value.
    static = all(isinstance(n, ast.FunctionDef) and not n.decorator_list and not n.args.defaults
                 and not any(n.args.kw_defaults)
                 or isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant)
                 or isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)
                 and (isinstance(n.value, (ast.Constant, ast.List, ast.Tuple)) or
                      isinstance(n.value, ast.UnaryOp) and isinstance(n.value.op, ast.USub)
                      and isinstance(n.value.operand, ast.Constant))
                 for n in tree.body) and not any(isinstance(n, (ast.Call, ast.NamedExpr, ast.Delete))
                                                for n in ast.walk(tree))
    for node in tree.body if static else ():
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            key = node.targets[0].id
            if not key.isupper():
                continue
            try:
                value = integer(node.value)
            except ValueError:
                continue
            assignments = sum(isinstance(n, ast.Name) and n.id == key and isinstance(n.ctx, ast.Store)
                              for n in ast.walk(tree))
            if assignments == 1 and not any(n.name == key for n in tree.body if isinstance(n, ast.FunctionDef)):
                constants[key] = z3.IntVal(value)
    for fn in tree.body:
        if not isinstance(fn, ast.FunctionDef):
            continue
        unit = contract["units"].get(fn.name)
        if not unit or unit.get("waived") or unit["lines"] != [fn.lineno, fn.end_lineno]:
            continue
        points = samples.get(fn.name, []) + list(doc_examples(fn, unit))
        if not points and request is None and not any(cl["kind"] in ("effects", "raises") or
                                  cl["text"] == certificate.TYPE_CLAIM or " if " in cl["text"] or
                                  (cl["kind"] == "ensures" and cl["origin"] in ("agent", "confirmed via CLI") and
                                   ("*" in cl["text"] or named_equality(cl["text"]))) or
                                  (cl.get("evidence") or {}).get("tool") == TOOL for cl in unit["clauses"]):
            continue
        if (sum(getattr(n, "name", None) == fn.name for n in tree.body) != 1
                or not composition.standard_bindings(tree, fn.name)):
            continue
        try:
            analyze(fn, unit, points, constants, contract["sha256"], raw, request)
        except TranslationFailure as exc:
            unit["translation_issue"] = str(exc)
            for cl in unit["clauses"]:
                evidence = cl.get("evidence") or {}
                if evidence.get("tool") in (TOOL, "integer-body"):
                    evidence["fingerprint"] = "invalid-translation"
                    evidence.pop("certificate", None)
                    evidence.pop("witness", None)
        except (ValueError, RecursionError, z3.Z3Exception):
            continue


def source_value(node, env):
    """Interpret a closed scalar without eval, attributes or project objects."""
    from . import finite_certificate as f
    if isinstance(node, ast.Name) and node.id in env:
        return env[node.id]
    if isinstance(node, ast.Constant):
        return node.value if type(node.value) is bool else f.limited(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -f.limited(source_value(node.operand, env))
    if isinstance(node, ast.BinOp) and type(node.op) in f.ARITH:
        a, b = (f.limited(source_value(n, env)) for n in (node.left, node.right))
        return f.limited(f.ARITH[type(node.op)](a, b))
    if isinstance(node, ast.Compare) and len(node.ops) == 1 and type(node.ops[0]) in f.COMPARE:
        a, b = (f.limited(source_value(n, env)) for n in (node.left, node.comparators[0]))
        return f.COMPARE[type(node.ops[0])](a, b)
    if isinstance(node, ast.IfExp):
        guard = source_value(node.test, env)
        if type(guard) is bool:
            return source_value(node.body if guard else node.orelse, env)
    raise ValueError("unsupported scalar expression")


def scalar_result(current, fn, call, env):
    from . import finite_certificate as f
    unit = current["units"].get(fn.name)
    if not unit or unit.get("translation_issue") or unit.get("waived"):
        raise ValueError("unchecked domain")
    args = [resolve(n, env) for n in call.args]
    kwargs = {k.arg: resolve(k.value, env) for k in call.keywords}
    if len(kwargs) != len(call.keywords) or None in kwargs:
        raise ValueError("ambiguous keywords")
    bound = f.signature(fn).bind(*args, **kwargs)
    bound.apply_defaults()
    if (any(type(v) is not int for v in bound.arguments.values())
            or any(cl["kind"] == "requires" and not composition.exact_integer_requirement(cl["text"], bound.arguments)
                   for cl in unit["clauses"])):
        raise ValueError("unchecked domain")
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    if len(body) == 1 and isinstance(body[0], ast.Return):
        try:
            value = source_value(body[0].value, bound.arguments)
            return value, bound.arguments, "literal source expression"
        except ValueError:
            pass
    # A composed helper needs a current, unrestricted affine replay.
    for cl in unit["clauses"]:
        ev = cl.get("evidence") or {}
        if (ev.get("tool") != "z3-compose" or ev.get("fingerprint") != unit["fingerprint"]
                or contracts.assurance(ev, current["sha256"], fn.name, cl["text"]).get("source_domain")
                != "all exact integers"):
            continue
        cert = ev["certificate"]
        if cert.get("requires") or cert["parameters"] != list(bound.arguments):
            continue
        coeff = cert["coefficients"]
        result = coeff[-1] + sum(a * b for a, b in zip(coeff, bound.arguments.values()))
        return f.limited(result), bound.arguments, "replayed integer certificate"
    raise ValueError("unsupported return")


def scalar_assertions(db, path, tree, current, trace, marks, params):
    """Check exact types separately from value equality and return annotations."""
    name = current["path"]
    raw = read_bytes(db, name)
    if raw is None or contracts.digest(raw) != current["sha256"]:
        raise ValueError("Changed implementation during assertion review")
    source = parse_test(raw)
    if not source:
        return
    aliases = {item.asname or item.name: item.name for node in tree.body
               if composition.module_path(path, node) == name
               for item in node.names}
    functions = {}
    for alias, symbol in aliases.items():
        found = [f for f in source.body if isinstance(f, ast.FunctionDef) and f.name == symbol]
        if len(found) == 1 and unambiguous(tree, alias) and composition.standard_bindings(source, symbol):
            functions[alias] = found[0]
    clean = composition.standard_bindings(tree, "", ("type", "int", "bool"))
    budget = 240
    for test in test_functions(tree):
        rows = parameter_rows(test, marks, params)
        if not rows:
            continue
        binding = result_binding(test)
        for stmt in test.body:
            if not isinstance(stmt, ast.Assert) or not isinstance(stmt.test, ast.Compare) or len(stmt.test.ops) != 1:
                continue
            op = stmt.test.ops[0]
            call, want = stmt.test.left, stmt.test.comparators[0]
            exact = isinstance(op, ast.Is)
            if exact:
                if isinstance(want, ast.Call):
                    call, want = want, call
                if (not clean or {"type", "int", "bool"} & rows[0][0].keys()
                        or not isinstance(want, ast.Name) or want.id not in ("int", "bool")
                        or not isinstance(call, ast.Call) or not isinstance(call.func, ast.Name)
                        or call.func.id != "type" or len(call.args) != 1 or call.keywords):
                    continue
                call = call.args[0]
            elif not isinstance(op, ast.Eq):
                continue
            if binding:
                key, assigned = binding
                if isinstance(call, ast.Name) and call.id == key:
                    call = assigned
                if not exact and isinstance(want, ast.Name) and want.id == key:
                    want = assigned
            if not exact and isinstance(want, ast.Call):
                call, want = want, call
            if (not isinstance(call, ast.Call) or not isinstance(call.func, ast.Name)
                    or call.func.id not in functions or call.func.id in rows[0][0]):
                continue
            fn = functions[call.func.id]
            for env, location in rows:
                site = (path, test.name, stmt.lineno, stmt.col_offset, location)
                if site in trace:
                    continue
                budget -= 1
                if budget < 0:
                    return
                try:
                    value, bound, basis = scalar_result(current, fn, call, env)
                    if not exact and type(value) is not bool:
                        continue
                    expected = want.id if exact else resolve(want, env)
                    actual = type(value).__name__ if exact else value
                    trace[site] = dict(line=stmt.lineno, location=f"{path}:{location or stmt.lineno}",
                                       call=composition.format_call(fn, bound.values()), symbol=fn.name,
                                       kind="exact_type" if exact else "equality", basis=basis,
                                       expected=expected, modeled=actual, matched=actual == expected)
                except (ValueError, TypeError, RecursionError, OverflowError):
                    continue


def assertion_reports(db, contract, idx=None):
    """Rebuild test comparisons from source. Never count them as executed tests or prove prose."""
    path = contract["path"]
    if contracts.role(path) != "test" or not path.endswith(".py"):
        return {}
    raw = read_bytes(db, path)
    if raw is None or contracts.digest(raw) != contract["sha256"]:
        return {}
    tree = parse_test(raw)
    if tree is None:
        return {}
    marks, params = pytest_names(tree)
    reports = {}
    functions = list(test_functions(tree))
    counts = Counter(fn.name for fn in functions)
    for fn in functions:
        if counts[fn.name] != 1:
            continue
        count = sum(isinstance(n, ast.Assert) or isinstance(n, ast.Call)
                    and isinstance(n.func, ast.Attribute) and n.func.attr == "assertEqual"
                    for n in ast.walk(fn))
        if count:
            total = count * max(1, len(parameter_rows(fn, marks, params)))
            reports[fn.name] = dict(matched=0, mismatched=0, unchecked=total, comparisons=[])
    sources = sorted({target for node in tree.body if (target := composition.module_path(path, node))})
    if not reports:
        return {}
    idx = contracts.index(db) if idx is None else idx
    targets = [name for name in sources if contracts.role(name) == "code" and path in candidates(name)]
    for name in targets[:4]:
        trace = {}
        try:
            current, _ = contracts.refresh(db, name, write=False, idx=idx, trace=trace)
        except (OSError, ValueError, SyntaxError, TypeError, KeyError, RecursionError):
            continue
        if current.get("example_inputs", {}).get(path) != contract["sha256"]:
            continue
        scalar_assertions(db, path, tree, current, trace, marks, params)
        for (file, test, _, _, _), item in trace.items():
            if file != path or test not in reports:
                continue
            unit = current["units"].get(item["symbol"])
            if not unit or unit.get("translation_issue"):
                continue
            report = reports[test]
            item["target"] = name + ":" + item.pop("symbol")
            report["comparisons"].append(item)
            report["matched" if item["matched"] else "mismatched"] += 1
            report["unchecked"] -= 1
    if read_bytes(db, path) != raw:
        raise ValueError("Test changed during assertion review. Refresh and retry.")
    for report in reports.values():
        message = (f"Static assertion comparisons. {report['matched']} matched, "
                   f"{report['mismatched']} disagreed, {report['unchecked']} unchecked. This static check does not run tests.")
        for item in report["comparisons"]:
            if not item["matched"]:
                if item.get("kind") == "exact_type":
                    message += (f" {item['location']} expects {item['call']} to have type {item['expected']}. "
                                f"The modeled type is {item['modeled']}.")
                    break
                message += (f" {item['location']} expects {item['call']} to return {item['expected']}. "
                            f"The model returns {item['modeled']}.")
                break
        report["message"] = message
    return reports
