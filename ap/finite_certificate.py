"""Independent integer composition checker. No solver, imports of project code or eval."""
import ast
import dis
from functools import lru_cache
import hashlib
import inspect
from importlib.machinery import EXTENSION_SUFFIXES
from importlib.util import MAGIC_NUMBER, source_hash
import marshal
import stat
import itertools
import json
import math
import operator
from pathlib import Path
import re
import sys

WITNESS = "anyproof-composed-witness-v1"
CALL_WITNESS = "anyproof-failed-call-v1"
PAIR_FORMAT = "anyproof-paired-output-v1"
LINEAR_FORMAT = "anyproof-composed-affine-v1"
LINEAR_SCOPE = "All exact built-in integers, static named bindings, no module initialization"
CALL_FORMAT = "anyproof-finite-calls-v2"
CALL_SCOPE = "Output and declared call requirements, exact built-in integers, static named bindings, no module initialization"
FORMAT = "anyproof-finite-output-v1"
SCOPE = "Output only, exact built-in integers, static named bindings, no module initialization"
ARITH = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul}
COMPARE = {ast.Eq: operator.eq, ast.NotEq: operator.ne, ast.Lt: operator.lt,
           ast.LtE: operator.le, ast.Gt: operator.gt, ast.GtE: operator.ge}


class Unsupported(ValueError):
    pass


class Disagreement(ValueError):
    pass


def need(value):
    if not value:
        raise Unsupported("Outside the supported integer output subset")


def domain(names, assumptions):
    """Accept only a complete Cartesian product, without extra implicit restrictions."""
    bounds = {}
    need(1 <= len(names) <= 4 and len(names) == len(assumptions))
    for text in assumptions:
        need(len(text) <= 120)
        match = re.fullmatch(r'(-?(?:0|[1-9][0-9]*)) *(<=|<) *([a-zA-Z_]\w*) *(<=|<) *(-?(?:0|[1-9][0-9]*))', text, re.ASCII)
        need(match)
        lo, left, name, right, hi = match.groups()
        need(name in names and name not in bounds)
        bounds[name] = range(int(lo) + (left == '<'), int(hi) + (right == '<='))
    ranges = [bounds[k] for k in names]
    need(0 < math.prod(map(len, ranges)) <= 4096)
    return ranges


def limited(value):
    need(type(value) is int and value.bit_length() <= 512)
    return value


def combine(op, a, b):
    """Coefficients in entry parameter order, with the constant term last."""
    if op == "mul":
        if any(a[:-1]):
            a, b = b, a
        need(not any(a[:-1]))
        return tuple(limited(a[-1] * x) for x in b)
    need(op in ("add", "sub"))
    sign = 1 if op == "add" else -1
    return tuple(limited(x + sign * y) for x, y in zip(a, b))


def encoded_form(node, size):
    """Check the recorded arithmetic tree using integer arithmetic alone."""
    need(type(node) is list and len(node) in (2, 3))
    op = node[0]
    if op == "arg":
        need(len(node) == 2 and type(node[1]) is int and 0 <= node[1] < size)
        return tuple(int(i == node[1]) for i in range(size + 1))
    if op == "const":
        need(len(node) == 2)
        return (0,) * size + (limited(node[1]),)
    need(len(node) == 3 and op in ("add", "sub", "mul"))
    return combine(op, encoded_form(node[1], size), encoded_form(node[2], size))


def signature(fn):
    """Construct a Python signature without evaluating project code or annotations."""
    if any(isinstance(n, (ast.Yield, ast.YieldFrom)) for n in ast.walk(fn)):
        raise Unsupported("Generator calls do not return an integer directly")
    args = fn.args
    need(not (fn.decorator_list or getattr(fn, "type_params", ()) or args.vararg or args.kwarg))
    param = inspect.Parameter
    positional = args.posonlyargs + args.args
    defaults = [None] * (len(positional) - len(args.defaults)) + args.defaults + args.kw_defaults
    params = []
    for i, (arg, default) in enumerate(zip(positional + args.kwonlyargs, defaults)):
        need(isinstance(arg.annotation, ast.Name) and arg.annotation.id == "int")
        need(arg.arg not in ("result", "__debug__"))
        kind = (param.POSITIONAL_ONLY if i < len(args.posonlyargs) else
                param.POSITIONAL_OR_KEYWORD if i < len(positional) else param.KEYWORD_ONLY)
        initial = param.empty
        if default is not None:
            sign = 1
            if isinstance(default, ast.UnaryOp) and isinstance(default.op, ast.USub):
                sign, default = -1, default.operand
            need(isinstance(default, ast.Constant))
            initial = sign * limited(default.value)
        params.append(param(arg.arg, kind, default=initial))
    need(len(params) <= 8 and len({p.name for p in params}) == len(params))
    return inspect.Signature(params)


def check_import_cache(path, raw=None):
    """Compare eligible local CPython cache bytes. Never unmarshal a project artifact."""
    folder = path.parent / "__pycache__"
    cache = folder / f"{path.stem}.{sys.implementation.cache_tag}.pyc"
    try:
        if folder.is_symlink() or cache.is_symlink():
            raise Unsupported(f"Cannot validate a linked Python cache for {path.name}.")
        try:
            info = cache.stat()
        except FileNotFoundError:
            return
        if not stat.S_ISREG(info.st_mode) or info.st_size > 1048576:
            raise Unsupported(f"Unsupported Python cache for {path.name}.")
        with cache.open("rb") as stream:
            data = stream.read(1048577)
        if len(data) != info.st_size or cache.stat().st_mtime_ns != info.st_mtime_ns:
            raise Unsupported(f"Python cache changed during verification of {path.name}.")
        if len(data) < 16 or data[:4] != MAGIC_NUMBER:
            return  # The normal source loader ignores this header.
        flags = int.from_bytes(data[4:8], "little")
        if flags & ~3:
            return
        source = path.stat()
        if raw is None:
            if not stat.S_ISREG(source.st_mode) or source.st_size > 65536:
                raise Unsupported(f"Cannot check cached source for {path.name}.")
            with path.open("rb") as stream:
                raw = stream.read(65537)
        if len(raw) != source.st_size or len(raw) > 65536:
            raise Unsupported(f"Source changed during cache check for {path.name}.")
        if flags & 1:
            if flags & 2 and data[8:16] != source_hash(raw):
                return  # Checked hash mismatch forces recompilation under default policy.
        elif (int.from_bytes(data[8:12], "little") != (int(source.st_mtime) & 0xffffffff)
              or int.from_bytes(data[12:16], "little") != len(raw)):
            return
        checker = source_checker()
        try:
            _, code = checker.checked_compilation(raw, str(path))
        except checker.Unsupported as exc:
            raise Unsupported(str(exc)) from exc
        if marshal.dumps(code) != data[16:]:
            raise Unsupported(f"Cached bytecode for {path.name} differs from fresh compilation. "
                              "Rebuild the local cache and retry.")
    except OSError as exc:
        raise Unsupported(f"Cannot inspect the Python cache for {path.name}.") from exc


def check_package_initializer(root, folder):
    """Allow namespace packages and inert package metadata, without importing them."""
    path = folder / "__init__.py"
    label = path.relative_to(root)
    try:
        try:
            info = path.lstat()
        except FileNotFoundError:
            return
        if not stat.S_ISREG(info.st_mode) or info.st_size > 16384:
            raise Unsupported(f"Unsupported package initializer {label}.")
        with path.open("rb") as stream:
            raw = stream.read(16385)
        if len(raw) != info.st_size or path.lstat().st_mtime_ns != info.st_mtime_ns:
            raise Unsupported(f"Package initializer {label} changed during verification.")
    except OSError as exc:
        raise Unsupported(f"Cannot inspect package initializer {label}.") from exc
    check_import_cache(path, raw)
    checker = source_checker()
    try:
        tree, code = checker.checked_compilation(raw, str(path))
    except checker.Unsupported as exc:
        raise Unsupported(f"Cannot validate package initializer {label}.") from exc
    metadata = {"__version__", "__all__", "__author__", "__license__", "__copyright__"}

    def literal(node):
        return isinstance(node, ast.Constant) and type(node.value) in (str, int)

    reason = (f"Package initializer {label} may change import bindings. "
              "Only empty packages, documentation, pass and literal metadata are supported.")
    for i, node in enumerate(tree.body):
        if isinstance(node, ast.Pass):
            continue
        if (i == 0 and isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant)
                and type(node.value.value) is str):
            continue
        if (isinstance(node, ast.Assign) and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name) and node.targets[0].id in metadata
                and (literal(node.value) or isinstance(node.value, (ast.List, ast.Tuple))
                     and all(literal(item) for item in node.value.elts))):
            continue
        raise Unsupported(reason)
    for op in dis.get_instructions(code):
        if op.opname == "STORE_NAME" and op.argval in metadata | {"__doc__"}:
            continue
        if op.opname not in {"RESUME", "NOP", "LOAD_CONST", "BUILD_LIST", "BUILD_TUPLE",
                             "LIST_EXTEND", "RETURN_VALUE", "RETURN_CONST"}:
            raise Unsupported(reason)


def check_module_path(root, name, raw=None):
    """Reject competing modules and packages without invoking the import machinery."""
    need(isinstance(name, str) and len(name) <= 300 and
         re.fullmatch(r'(?:[a-zA-Z_]\w*/)*[a-zA-Z_]\w*\.py', name, re.ASCII))
    root = Path(root).resolve()
    path = root / name
    need(path.resolve() == path)
    check_import_cache(path, raw)
    suffixes = (".py", ".pyc", *EXTENSION_SUFFIXES)
    parts = name[:-3].split("/")
    for i in range(len(parts)):
        base = root.joinpath(*parts[:i+1])
        if i == len(parts)-1:
            # A package may take precedence over its same-named source file.
            alternatives = [base / ("__init__" + suffix) for suffix in suffixes]
            alternatives.extend(base.with_suffix(suffix) for suffix in EXTENSION_SUFFIXES)
            if base.is_symlink():
                raise Unsupported(f"Ambiguous import for {name}. Check the package symlink.")
        else:
            check_package_initializer(root, base)
            alternatives = [base.with_suffix(suffix) for suffix in suffixes]
            alternatives.extend(base / ("__init__" + suffix) for suffix in (".pyc", *EXTENSION_SUFFIXES))
        for candidate in alternatives:
            if candidate.is_symlink() or candidate.is_file():
                raise Unsupported(f"Ambiguous import for {name}. Also found {candidate.relative_to(root)}.")


def resolve_import(path, node):
    """Reconstruct a named module from the importing file and explicit dot count."""
    need(node.module and node.level >= 0)
    parts = path.split("/")
    need(node.level < len(parts))
    package = parts[:-node.level] if node.level else []
    return "/".join(package + node.module.split(".")) + ".py"


def read_sources(root, paths):
    root = Path(root).resolve()
    need(1 <= len(paths) <= 8)
    sources = []
    for name in sorted(paths):
        need(isinstance(name, str) and len(name) <= 300 and
             re.fullmatch(r'(?:[a-zA-Z_]\w*/)*[a-zA-Z_]\w*\.py', name, re.ASCII))
        path = root / name
        need(path.resolve() == path and path.is_file())
        with path.open("rb") as stream:
            raw = stream.read(65537)
        need(len(raw) <= 65536)
        if len(paths) > 1:
            check_module_path(root, name, raw)
        sources.append((name, raw))
    return tuple(sources)


def read_requirements(root, sources, entry=None):
    """Independently read the project's declared inputs, never solver rows or certificate claims."""
    folder = Path(root).resolve() / ".anyproof" / "contracts"
    need(folder.resolve() == folder)
    records = []
    for path, raw in sources:
        label = re.sub(r"[^A-Za-z0-9._-]", "_", path)[-80:]
        file = folder / (label + "." + hashlib.sha256(path.encode()).hexdigest()[:10] + ".json")
        if not file.exists():
            continue
        need(file.resolve() == file and file.is_file())
        with file.open("rb") as stream:
            data = stream.read(4000000)
        need(len(data) < 4000000)
        saved = json.loads(data)
        need(isinstance(saved, dict) and saved.get("version") == 1 and saved.get("path") == path
             and isinstance(saved.get("units"), dict))
        if saved.get("sha256") != hashlib.sha256(raw).hexdigest():
            # The entry requirements are supplied separately. During refresh its
            # previous record cannot supply any same-file helper requirements.
            need(path == entry)
            continue
        for symbol, unit in saved["units"].items():
            need(isinstance(unit, dict) and isinstance(unit.get("clauses"), list))
            need(all(isinstance(c, dict) and isinstance(c.get("kind"), str)
                     and isinstance(c.get("text"), str) for c in unit["clauses"]))
            rules = tuple(c["text"] for c in unit["clauses"] if c["kind"] == "requires")
            need(len(rules) <= 40 and all(isinstance(t, str) and len(t) <= 500 for t in rules))
            records.append((path, symbol, rules))
    return tuple(sorted(records))


def combine_decisions(a, b):
    """Distribute addition over both independently reconstructed branch trees."""
    if a[0] == "if":
        return ["if", a[1], combine_decisions(a[2], b), combine_decisions(a[3], b)]
    if b[0] == "if":
        return ["if", b[1], combine_decisions(a, b[2]), combine_decisions(a, b[3])]
    return ["int", [limited(x+y) for x, y in zip(a[1], b[1], strict=True)]]


def paired_operands(body, names):
    """Trace names to caller inputs, call indices, or the ordered sum of two indices."""
    need(1 <= len(body) <= 32 and isinstance(body[-1], ast.Return))
    bindings = {name: name for name in names}
    calls = []

    def argument(node):
        need(isinstance(node, ast.Name) and type(bindings.get(node.id)) is str)
        return bindings[node.id]

    def read(node):
        if isinstance(node, ast.Name):
            need(node.id in bindings)
            return bindings[node.id]
        if isinstance(node, ast.Call):
            need(len(calls) < 2 and isinstance(node.func, ast.Name) and node.func.id not in bindings)
            args = tuple(argument(a) for a in node.args)
            kwargs = {}
            for kw in node.keywords:
                need(kw.arg is not None and kw.arg not in kwargs)
                kwargs[kw.arg] = argument(kw.value)
            calls.append((node.func.id, args, kwargs))
            return len(calls) - 1
        need(isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add))
        left, right = read(node.left), read(node.right)
        need(type(left) is int and type(right) is int)
        return left, right

    for stmt in body[:-1]:
        need(isinstance(stmt, ast.Assign) and len(stmt.targets) == 1
             and isinstance(stmt.targets[0], ast.Name))
        name = stmt.targets[0].id
        need(name not in bindings and name != "__debug__")
        bindings[name] = read(stmt.value)
    order = read(body[-1].value)
    need(type(order) is tuple and len(calls) == 2 and all(c[0] not in bindings for c in calls))
    return calls, order


def source_checker():
    if __package__:
        from . import affine_certificate as checker
    else:
        # The isolated CLI trusts this installed sibling, never the project path.
        import runpy
        from types import SimpleNamespace
        checker = SimpleNamespace(**runpy.run_path(str(Path(__file__).resolve().with_name("affine_certificate.py"))))
    return checker


def paired_output(sources, entry, symbol, names, body, assumptions, claim, declared, resolve):
    """Check both helper calls and use their outputs in the order of the sum."""
    need(len(names) == 2 and len(sources) == 3)
    operands, order = paired_operands(body, names)
    need(order[0] != order[1])
    checker = source_checker()
    files = dict(sources)
    calls = {}
    trees = []
    for index in order:
        local, args, kwargs = operands[index]
        path, target, helper_body = resolve(entry, local)
        need(helper_body is None and path != entry)
        _, layout, helper_body = resolve(path, target)
        need(helper_body is not None and tuple(layout.parameters) == names)
        try:
            bound = layout.bind(*args, **kwargs)
        except TypeError as exc:
            raise Unsupported("Call binding changed") from exc
        need(bound.arguments == {name: name for name in names})
        rules = declared.get((path, target))
        need(rules is not None and all(rule in assumptions for rule in rules))
        calls[path + ":" + target] = dict(count=1, requires=rules)
        try:
            parameters, node = checker.source_expression(files[path], target)
            need(tuple(parameters) == names)
            trees.append(checker.decision(node, parameters))
        except checker.Unsupported as exc:
            raise Unsupported("Unsupported helper") from exc
    need(len(calls) == 2 and len({key.split(":")[0] for key in calls}) == 2)
    need(all(tree[0] == "if" for tree in trees))
    try:
        expected = checker.claim_form(claim, names)
        total = combine_decisions(*trees)
        if not checker.equivalent_decisions(total, ["int", expected]):
            if assumptions:
                raise Unsupported("The sum needs a domain-specific proof")
            raise Disagreement("The two helper outputs do not sum to the claim. Proof withheld.")
    except checker.Unsupported as exc:
        raise Unsupported("Unsupported sum") from exc
    hashes = {path: hashlib.sha256(raw).hexdigest() for path, raw in sources}
    return json.dumps(dict(format=PAIR_FORMAT, files=hashes, entry=entry, sha256=hashes[entry],
                           symbol=symbol, requires=assumptions, claim=claim, scope=CALL_SCOPE,
                           parameters=names, coefficients=expected, calls=calls,
                           encoding=[["add", *trees], ["int", expected]]), sort_keys=True)


@lru_cache(maxsize=24)
def reconstruct(sources, entry, symbol, assumptions, claim, requirements=None, point=None):
    """Return canonical immutable evidence. Only exact source bytes can share a replay."""
    trees, hashes = {}, {}
    checker = source_checker()
    for path, raw in sources:
        try:
            trees[path] = checker.checked_tree(raw)
        except checker.Unsupported as exc:
            raise Unsupported(str(exc)) from exc
        hashes[path] = hashlib.sha256(raw).hexdigest()
    need(entry in trees)
    if claim is None:
        need(point is not None and requirements is not None)
    else:
        need(len(claim) <= 500 and claim.isascii() and claim.isprintable() and "#" not in claim)
        assertion = ast.parse(claim, mode="eval").body
        need((point is not None or isinstance(assertion, ast.Compare)) and any(
            isinstance(n, ast.Name) and n.id == "result" for n in ast.walk(assertion)))

    class FailedCall(Exception):
        pass

    def describe(name, layout, args):
        parts = [str(v) if p.kind == inspect.Parameter.POSITIONAL_ONLY else f"{p.name}={v}"
                 for p, v in zip(layout.parameters.values(), args, strict=True)]
        return f"{name}({', '.join(parts)})"

    used = set()
    inventoried = set()
    calls = {}
    declared = {(p, n): rules for p, n, rules in requirements or ()}

    @lru_cache(maxsize=128)
    def parse_rule(text):
        need(text.isascii() and text.isprintable() and "#" not in text)
        return ast.parse(text, mode="eval").body

    @lru_cache(maxsize=None)
    def resolve(path, name):
        need(path in trees)
        tree = trees[path]
        matches = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name]
        imports = [(n, a) for n in tree.body if isinstance(n, ast.ImportFrom)
                   for a in n.names if (a.asname or a.name) == name]
        need(len(matches) + len(imports) == 1)
        for n in ast.walk(tree):
            if isinstance(n, ast.alias):
                need(n.name != "*" and ((n.asname or n.name.split(".")[0]) != name
                                        or (imports and n is imports[0][1])))
            if isinstance(n, ast.Name) and not isinstance(n.ctx, ast.Load):
                need(n.id != name)
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.ExceptHandler,
                              ast.MatchAs, ast.MatchStar)):
                need(n.name != name or (matches and n is matches[0]))
            if isinstance(n, ast.MatchMapping):
                need(n.rest != name)
        if imports:
            node, alias = imports[0]
            return resolve_import(path, node), alias.name, None
        fn = matches[0]
        layout = signature(fn)
        body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
        need(body and isinstance(body[-1], ast.Return))
        return path, layout, body

    symbolic = not assumptions and point is None
    if point is not None:
        files = dict(sources)
    budget = 1024 if symbolic else 400000

    def value(x):
        if symbolic:
            need(type(x) is tuple and len(x) == len(parameters) + 1)
            return x
        return limited(x)


    def expr(node, env, path, stack):
        nonlocal budget
        budget -= 1
        need(budget >= 0)
        if not symbolic and isinstance(node, ast.IfExp):
            # Re-evaluate the condition without consulting the solver. Never
            # evaluate arguments, enforce preconditions or count calls on the
            # skipped path.
            budget -= sum(1 for _ in ast.walk(node.test))
            need(budget >= 0)
            try:
                condition = checker.witness_value(node.test, env)
            except checker.Unsupported as exc:
                raise Unsupported("Unsupported conditional guard") from exc
            need(type(condition) is bool)
            return expr(node.body if condition else node.orelse, env, path, stack)
        if point is not None and isinstance(node, (ast.BoolOp, ast.UnaryOp)):
            return checker.witness_value(node, env)
        if isinstance(node, ast.Constant):
            literal = limited(node.value)
            return (0,) * len(parameters) + (literal,) if symbolic else literal
        if isinstance(node, ast.Name):
            need(node.id in env)
            return env[node.id]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            a = value(expr(node.operand, env, path, stack))
            return tuple(-x for x in a) if symbolic else -a
        if isinstance(node, ast.BinOp) and type(node.op) in ARITH:
            a = value(expr(node.left, env, path, stack))
            b = value(expr(node.right, env, path, stack))
            if symbolic:
                return combine({ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul"}[type(node.op)], a, b)
            return value(ARITH[type(node.op)](a, b))
        if not symbolic and isinstance(node, ast.Compare) and all(type(op) in COMPARE for op in node.ops):
            a = value(expr(node.left, env, path, stack))
            for op, right in zip(node.ops, node.comparators):
                b = value(expr(right, env, path, stack))
                if not COMPARE[type(op)](a, b):
                    return False
                a = b
            return True
        need(path and isinstance(node, ast.Call) and isinstance(node.func, ast.Name))
        name = node.func.id
        need(name not in env)
        args = tuple(value(expr(n, env, path, stack)) for n in node.args)
        target, imported, body = resolve(path, name)
        if body is None:
            name = imported
        _, layout, body = resolve(target, name)
        need(body is not None)
        keywords = {}
        for kw in node.keywords:
            need(kw.arg is not None and kw.arg not in keywords)
            keywords[kw.arg] = value(expr(kw.value, env, path, stack))
        try:
            bound = layout.bind(*args, **keywords)
        except TypeError as exc:
            raise Unsupported("Invalid argument binding") from exc
        bound.apply_defaults()
        ordered = []
        for key in layout.parameters:
            actual = bound.arguments[key]
            if symbolic and type(actual) is int:
                actual = (0,) * len(parameters) + (actual,)
            ordered.append(value(actual))
        output = run(target, name, tuple(ordered), stack, node)
        if point is not None:
            key = target + ":" + name
            calls[key].setdefault("examples", []).append(dict(inputs=ordered, output=output))
        return output

    def run(path, name, args, stack, site=None):
        key = (path, name)
        need(len(stack) < 8 and key not in stack)
        used.add(path)
        _, layout, body = resolve(path, name)
        need(body is not None and len(args) == len(layout.parameters))
        names = tuple(layout.parameters)
        env = dict(zip(names, args))
        if (point is not None and len(body) == 1 and isinstance(body[0].value, ast.Call)
                and isinstance(body[0].value.func, ast.Name) and body[0].value.func.id in ("min", "max")):
            parameters_found, normalized = checker.source_expression(files[path], name)
            need(tuple(parameters_found) == names)
            body = [ast.Return(value=normalized)]
        if stack and requirements is not None:
            need(key in declared)
            target = path + ":" + name
            rules = declared[key]
            need(not symbolic or not rules)
            calls.setdefault(target, dict(count=0, requires=rules))["count"] += 1
            if claim is None:
                need(sum(r["count"] for r in calls.values()) <= 24)
            for rule in rules:
                holds = expr(parse_rule(rule), env, None, ())
                need(type(holds) is bool)
                if not holds:
                    actual = ", ".join(f"{k}={v}" for k, v in env.items())
                    if claim is None:
                        via = [p + ":" + n for p, n in stack[1:]]
                        note = describe(symbol, entry_layout, point) + "".join(" via " + v for v in via)
                        note += " calls " + describe(name, layout, args)
                        raise FailedCall(dict(format=CALL_WITNESS, entry=entry, symbol=symbol, files=hashes,
                                              requires=assumptions, inputs=point, parameters=entry_names,
                                              source=stack[-1][0], line=site.lineno, column=site.col_offset,
                                              via=via, target=target, arguments=env, failed_rule=rule,
                                              reached_calls=calls,
                                              requirement=" and ".join(rules), note=note))
                    if point is not None:
                        raise Disagreement("Source counterexample violates a helper requirement. Refutation withheld.")
                    raise Disagreement(f"Source check failed for {symbol}{inputs}. "
                                       f"{target}({actual}) violates {rule}. Proof withheld.")
        if not symbolic and point is None and requirements is not None and key not in inventoried:
            # Keep zero-visit local helpers in the replay record without
            # invoking them. Only run() below can increase the call count.
            inventoried.add(key)
            for stmt in body:
                for child in ast.walk(stmt):
                    if (isinstance(child, ast.Call) and isinstance(child.func, ast.Name)
                            and (path, child.func.id) in declared):
                        local = child.func.id
                        calls.setdefault(path + ":" + local, dict(count=0, requires=declared[path, local]))
        stack = stack + (key,)
        for stmt in body:
            if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
                label = stmt.targets[0].id
                need(label not in env and label != "__debug__")
                env[label] = value(expr(stmt.value, env, path, stack))
            elif isinstance(stmt, ast.If) and not stmt.orelse and len(stmt.body) == 1 and isinstance(stmt.body[0], ast.Return):
                need(not symbolic)
                guard = expr(stmt.test, env, path, stack)
                need(type(guard) is bool)
                if guard:
                    return value(expr(stmt.body[0].value, env, path, stack))
            elif isinstance(stmt, ast.Return):
                return value(expr(stmt.value, env, path, stack))
            else:
                raise Unsupported("Unsupported statement")
        raise Unsupported("No return")

    _, layout, body = resolve(entry, symbol)
    need(body is not None)
    names = tuple(layout.parameters)
    if point is not None:
        need(requirements is not None and len(point) == len(names))
        values = dict(zip(names, map(limited, point)))
        for rule in assumptions:
            if checker.witness_value(parse_rule(rule), values) is not True:
                raise Disagreement("Source counterexample violates an input requirement. Refutation withheld.")
        if claim is None:
            entry_layout, entry_names = layout, names
            try:
                run(entry, symbol, point, ())
            except FailedCall as failure:
                return json.dumps(failure.args[0], sort_keys=True)
            raise Disagreement("Source did not violate a helper requirement.")
        actual = run(entry, symbol, point, ())
        if checker.witness_value(assertion, dict(values, result=actual)) is not False:
            raise Disagreement("Source counterexample satisfies the claim. Refutation withheld.")
        expected = None
        if (isinstance(assertion, ast.Compare) and len(assertion.ops) == 1
                and isinstance(assertion.ops[0], ast.Eq) and isinstance(assertion.left, ast.Name)
                and assertion.left.id == "result"):
            expected = limited(checker.witness_value(assertion.comparators[0], dict(values, result=actual)))
        detail = ""
        try:
            operands, order = paired_operands(body, names)
            if order[0] == order[1] and operands[0][0] != operands[1][0]:
                used_name = operands[order[0]][0]
                detail = f"The sum uses {used_name} twice and omits {operands[1-order[0]][0]}. "
        except Unsupported:
            pass
        args = ", ".join(str(values[k]) if param.kind == inspect.Parameter.POSITIONAL_ONLY
                         else f"{k}={values[k]}" for k, param in layout.parameters.items())
        note = f"{detail}{symbol}({args}) returned {actual}"
        if expected is not None:
            note += f", expected {expected}"
        note += ". Source replay checked this input and the calls it reached."
        return json.dumps(dict(format=WITNESS, files=hashes, entry=entry, sha256=hashes[entry],
                               symbol=symbol, requires=assumptions, claim=claim, scope=CALL_SCOPE,
                               parameters=names, inputs=point, actual=actual, expected=expected,
                               calls=calls, note=note), sort_keys=True)
    if requirements is not None and len(names) == 2 and len(sources) == 3:
        try:
            return paired_output(sources, entry, symbol, names, body, assumptions, claim, declared, resolve)
        except Unsupported:
            pass  # Other shapes may still admit the ordinary affine or finite proof.
    if symbolic:
        parameters = names
        need(requirements is not None and 1 <= len(names) <= 8)
        need(len(assertion.ops) == 1 and isinstance(assertion.ops[0], ast.Eq)
             and isinstance(assertion.left, ast.Name) and assertion.left.id == "result")
        basis = tuple(tuple(int(i == j) for j in range(len(names) + 1)) for i in range(len(names)))
        output = run(entry, symbol, basis, ())
        expected = value(expr(assertion.comparators[0], dict(zip(names, basis)), None, ()))
        need(used == set(trees) and calls)
        if output != expected:
            raise Disagreement("The composed source and expected formula differ. Proof withheld.")
        return json.dumps(dict(format=LINEAR_FORMAT, files=hashes, entry=entry, sha256=hashes[entry],
                               symbol=symbol, requires=[], claim=claim, scope=LINEAR_SCOPE,
                               parameters=names, coefficients=output, calls=calls), sort_keys=True)
    ranges = domain(names, assumptions)
    count = 0
    for inputs in itertools.product(*ranges):
        args = inputs
        result = run(entry, symbol, args, ())
        values = dict(zip(names, args))
        if expr(assertion, dict(values, result=result), None, ()) is not True:
            raise Disagreement(f"Source check failed for {symbol}{args}, returned {result}. Proof withheld.")
        count += 1
    need(used == set(trees))
    evidence = dict(format=FORMAT, files=hashes, entry=entry, sha256=hashes[entry], symbol=symbol,
                    requires=list(assumptions), claim=claim, cases=count, scope=SCOPE)
    if requirements is not None:
        evidence.update(format=CALL_FORMAT, scope=CALL_SCOPE, calls=calls)
    return json.dumps(evidence, sort_keys=True)


def verify_call(root, entry, symbol, assumptions, artifact):
    """Check one failing call using fresh source files and stored requirements."""
    need(isinstance(artifact, dict) and artifact.get("format") == CALL_WITNESS)
    need(isinstance(artifact.get("files"), dict) and isinstance(artifact.get("inputs"), list))
    need(isinstance(assumptions, (tuple, list)) and len(assumptions) <= 40)
    sources = read_sources(root, artifact["files"])
    if any(hashlib.sha256(raw).hexdigest() != artifact["files"][p] for p, raw in sources):
        raise Disagreement("A source file changed. Refresh the caller and helper contracts.")
    requirements = read_requirements(root, sources, entry)
    if (entry, symbol, tuple(assumptions)) not in requirements:
        raise Disagreement("Caller requirements differ or the current declaration is missing.")
    declared = {p + ":" + n: list(rules) for p, n, rules in requirements}
    reached = artifact.get("reached_calls")
    need(isinstance(reached, dict))
    for target, row in reached.items():
        if not isinstance(row, dict) or target not in declared or row.get("requires") != declared[target]:
            raise Disagreement("Helper requirements differ or a reached helper declaration is missing.")
    point = tuple(map(limited, artifact["inputs"]))
    expected = reconstruct(sources, entry, symbol, tuple(assumptions), None, requirements, point)
    checked = json.loads(expected)
    if expected != json.dumps(artifact, sort_keys=True):
        changed = [key for key in checked if json.dumps(checked[key], sort_keys=True)
                   != json.dumps(artifact.get(key), sort_keys=True)]
        fields = ", ".join(changed) or "unexpected fields"
        raise Disagreement("Call witness differs from source replay (" + fields + ").")
    return checked


def verify_witness(root, entry, symbol, assumptions, claim, artifact):
    """Recreate a counterexample from source. Never accept a proof as a witness."""
    need(isinstance(artifact, dict) and artifact.get("format") == WITNESS)
    need(isinstance(artifact.get("files"), dict) and isinstance(artifact.get("inputs"), list))
    need(isinstance(assumptions, (list, tuple)) and len(assumptions) <= 40)
    point = tuple(map(limited, artifact["inputs"]))
    sources = read_sources(root, artifact["files"])
    requirements = read_requirements(root, sources, entry)
    expected = reconstruct(sources, entry, symbol, tuple(assumptions), claim, requirements, point)
    need(expected == json.dumps(artifact, sort_keys=True))
    return json.loads(expected)["note"]


def verify(root, entry, symbol, assumptions, claim, artifact):
    need(isinstance(artifact, dict) and isinstance(artifact.get("files"), dict))
    sources = read_sources(root, artifact["files"])
    requirements = None
    if artifact.get("format") in (CALL_FORMAT, LINEAR_FORMAT, PAIR_FORMAT):
        requirements = read_requirements(root, sources, entry)
    expected = reconstruct(sources, entry, symbol, tuple(assumptions), claim, requirements)
    if artifact.get("format") == LINEAR_FORMAT:
        artifact = dict(artifact)
        encoding = artifact.pop("encoding", None)
        need(isinstance(encoding, list) and len(encoding) == 2)
        reference = json.loads(expected)
        for tree in encoding:
            if list(encoded_form(tree, len(reference["parameters"]))) != reference["coefficients"]:
                raise Disagreement("Encoded equality differs from the source. Proof withheld.")
    need(expected == json.dumps(artifact, sort_keys=True))


if __name__ == "__main__":
    try:
        if len(sys.argv) == 7 and sys.argv[1] == "--call":
            root, entry, symbol, requirements, filename = sys.argv[2:]
            with open(filename, "rb") as stream:
                raw = stream.read(4000001)
            need(len(raw) <= 4000000)
            record = json.loads(raw)
            if isinstance(record, dict) and "units" in record:
                rows = record["units"][symbol]["boundaries"]
                record, = [row["call_witness"] for row in rows if "call_witness" in row]
            checked = verify_call(root, entry, symbol, json.loads(requirements), record)
            print(checked["note"] + ". Violates " + checked["failed_rule"] + ".")
            sys.exit(0)
        witness = len(sys.argv) == 8 and sys.argv[1] == "--witness"
        if not witness and len(sys.argv) != 7:
            raise ValueError("Usage: finite_certificate.py ROOT PATH SYMBOL REQUIRES_JSON CLAIM CERTIFICATE")
        root, entry, symbol, requirements, claim, filename = sys.argv[-6:]
        with open(filename, "rb") as stream:
            raw = stream.read(4000001)
        need(len(raw) <= 4000000)
        artifact = json.loads(raw)
        if isinstance(artifact, dict) and "units" in artifact:
            matches = [c for c in artifact["units"][symbol]["clauses"]
                       if c["kind"] == "ensures" and c["text"] == claim]
            need(len(matches) == 1)
            key = "witness" if witness else "certificate"
            artifact = matches[0].get(key) or matches[0]["evidence"][key]
        if witness:
            need(isinstance(artifact, dict))
            print(verify_witness(root, entry, symbol, json.loads(requirements), claim,
                                 artifact.get("witness", artifact)))
            sys.exit(0)
        verify(root, entry, symbol, json.loads(requirements), claim, artifact)
        if artifact["format"] in (LINEAR_FORMAT, PAIR_FORMAT):
            print("Source and encoded equality checked.", artifact["scope"])
        else:
            print("Output checked for", artifact["cases"], "inputs.", artifact["scope"])
        for target, row in artifact.get("calls", {}).items():
            print(target, row["count"], "call," if row["count"] == 1 else "calls,",
                  len(row["requires"]), "requirements per call")
    except (OSError, SyntaxError, ValueError, TypeError, KeyError, OverflowError, RecursionError) as exc:
        print("Certificate rejected.", str(exc)[:160], file=sys.stderr)
        sys.exit(2)
