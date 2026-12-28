"""Standalone certificate checker. Run with python -I -S. No AnyProof or solver imports."""
import ast
import hashlib
import json
import marshal
import operator
import re
import sys

WITNESS = "anyproof-integer-witness-v1"
FORMAT = "anyproof-affine-v1"
BATCH = "anyproof-ceiling-division-v1"
BATCH_RULE = "For nonnegative totals and positive sizes, return the smallest number of batches that fits all items"
SCOPED = "anyproof-scoped-integers-v1"
BRANCH = "anyproof-integer-branches-v1"
TYPE_CLAIM = "type(result) is int"
SCOPE = "One Python return expression, exact built-in integers, static bindings"


class Unsupported(ValueError):
    pass


def need(ok):
    if not ok:
        raise Unsupported("Outside the supported affine integer subset")


def normal(node, names):
    """Return coefficients in parameter order followed by the constant."""
    if isinstance(node, ast.Name) and node.id in names:
        return [int(k == node.id) for k in names] + [0]
    if isinstance(node, ast.Constant) and type(node.value) is int and node.value.bit_length() <= 192:
        return [0] * len(names) + [node.value]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return [-n for n in normal(node.operand, names)]
    need(isinstance(node, ast.BinOp))
    a, b = normal(node.left, names), normal(node.right, names)
    if isinstance(node.op, ast.Add):
        return [x + y for x, y in zip(a, b)]
    if isinstance(node.op, ast.Sub):
        return [x - y for x, y in zip(a, b)]
    need(isinstance(node.op, ast.Mult))
    if any(a[:-1]):
        a, b = b, a
    need(not any(a[:-1]))
    return [a[-1] * y for y in b]


def checked_compilation(raw, filename="<certificate source>"):
    """Bind the checked tree to the exact code object consumed by the instruction checker."""
    need(type(raw) is bytes and len(raw) <= 65536)
    # Check declarations before giving any bytes to CPython's codec machinery.
    # Only UTF-8 and byte-for-byte ASCII inputs are supported.
    bom = raw.startswith(b"\xef\xbb\xbf")
    payload = raw[3:] if bom else raw
    for line in payload.replace(b"\r\n", b"\n").replace(b"\r", b"\n").split(b"\n", 2)[:2]:
        match = re.match(br"^[ \t\f]*#.*?coding[:=][ \t]*([-_.a-zA-Z0-9]+)", line)
        if match:
            codec = match[1].lower().replace(b"_", b"-")
            if not (codec == b"utf-8" or not bom and
                    (codec == b"utf8" or codec == b"ascii" and payload.isascii())):
                raise Unsupported("Unsupported source encoding for independent replay")
            break
        if line.strip(b" \t\f") and not line.lstrip(b" \t\f").startswith(b"#"):
            break
    try:
        text = payload.decode("utf-8")
        tree = compile(text, filename, "exec", ast.PyCF_ONLY_AST, dont_inherit=True, optimize=0)
        original = compile(raw, filename, "exec", ast.PyCF_ONLY_AST, dont_inherit=True, optimize=0)
        if ast.dump(original, include_attributes=True) != ast.dump(tree, include_attributes=True):
            raise Unsupported("Decoded syntax differs from the original bytes. Proof withheld.")
        direct = compile(raw, filename, "exec", dont_inherit=True, optimize=0)
        rebuilt = compile(tree, filename, "exec", dont_inherit=True, optimize=0)
        # Same interpreter, filename and flags. Version 2 omits object sharing.
        # Include nested code, typed constants, names, locations and exception
        # tables. Never deserialize a supplied object or execute the module.
        if marshal.dumps(direct, 2) != marshal.dumps(rebuilt, 2):
            raise Unsupported("Compiled code differs from the checked syntax tree. Proof withheld.")
        return tree, direct
    except Unsupported:
        raise
    except (SyntaxError, OverflowError, RecursionError, TypeError, ValueError) as exc:
        raise Unsupported("Python source does not compile consistently") from exc


def checked_tree(raw):
    """Use the tree whose compilation agreed with the original module bytes."""
    return checked_compilation(raw)[0]


def expand_locals(body, names):
    """Replay fresh, total integer decisions and affine assignments without importing or executing the module."""
    need(2 <= len(body) <= 12 and isinstance(body[-1], ast.Return))
    need(sum(1 for stmt in body for _ in ast.walk(stmt)) <= 120)
    bindings = {}

    class Substitute(ast.NodeTransformer):
        def visit_Name(self, node):
            need(isinstance(node.ctx, ast.Load) and (node.id in names or node.id in bindings))
            return bindings.get(node.id, node)

    for stmt in body[:-1]:
        need(isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name))
        name = stmt.targets[0].id
        need(name.isascii() and name not in names and name not in bindings and name != "result")
        value = Substitute().visit(stmt.value)
        need(sum(1 for _ in ast.walk(value)) <= 120)
        decision(value, names)  # Validate every arm, including unused assignments.
        bindings[name] = value
    need(body[-1].value is not None)
    result = Substitute().visit(body[-1].value)
    need(sum(1 for _ in ast.walk(result)) <= 120)
    decision(result, names)
    return result


def source_expression(raw, symbol):
    need(symbol.isascii())
    tree = checked_tree(raw)
    matches = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == symbol]
    need(len(matches) == 1)
    fn = matches[0]
    # Even an unvisited yield changes the return type of the entire function.
    need(not any(isinstance(n, (ast.Yield, ast.YieldFrom)) for n in ast.walk(fn)))
    for n in ast.walk(tree):
        if isinstance(n, ast.Name) and not isinstance(n.ctx, ast.Load):
            need(n.id != symbol)
        if isinstance(n, ast.alias):
            need(n.name != "*" and (n.asname or n.name.split(".")[0]) != symbol)
        if isinstance(n, ast.MatchMapping):
            need(n.rest != symbol)
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.ExceptHandler,
                          ast.MatchStar, ast.MatchAs)):
            need(n is fn or n.name != symbol)
    args = fn.args
    need(not (fn.decorator_list or getattr(fn, "type_params", ()) or args.vararg or args.kwarg))
    for default in args.defaults + args.kw_defaults:
        if default is not None:
            if isinstance(default, ast.UnaryOp) and isinstance(default.op, ast.USub):
                default = default.operand
            need(isinstance(default, ast.Constant) and type(default.value) is int)
    parameters = args.posonlyargs + args.args + args.kwonlyargs
    names = [arg.arg for arg in parameters]
    need(1 <= len(names) <= 3 and len(set(names)) == len(names) and "result" not in names)
    need(all(name.isascii() and name != "__debug__" for name in names))
    need(all(isinstance(arg.annotation, ast.Name) and arg.annotation.id == "int" for arg in parameters))
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    if len(body) > 1:
        return names, expand_locals(body, names)
    need(len(body) == 1 and isinstance(body[0], ast.Return))
    need(sum(1 for _ in ast.walk(body[0])) <= 120)
    result = body[0].value
    if isinstance(result, ast.Call):
        # Only an isolated definition with no module setup can use this shortcut.
        need(isinstance(result.func, ast.Name) and result.func.id in ("min", "max"))
        name = result.func.id
        need(name != symbol and name not in names and len(result.args) == 2 and not result.keywords)
        need(all(isinstance(arg, ast.Name) and arg.id in names for arg in result.args))
        need(all(n is fn or isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant)
                 or isinstance(n, ast.ImportFrom) and n.module == "__future__" and not n.level
                 and all(a.name == "annotations" and not a.asname for a in n.names)
                 for n in tree.body))
        need(fn.returns is None or isinstance(fn.returns, ast.Name) and fn.returns.id == "int")
        a, b = result.args
        guard = ast.Compare(left=a, ops=[ast.LtE() if name == "min" else ast.GtE()], comparators=[b])
        result = ast.IfExp(test=guard, body=a, orelse=b)
    return names, result


def source_form(raw, symbol):
    names, node = source_expression(raw, symbol)
    return names, normal(node, names)


def claim_expression(claim):
    need(0 < len(claim) <= 500 and claim.isascii() and claim.isprintable() and "#" not in claim)
    expr = ast.parse(claim, mode="eval").body
    need(isinstance(expr, ast.Compare) and len(expr.ops) == 1 and isinstance(expr.ops[0], ast.Eq)
         and isinstance(expr.left, ast.Name) and expr.left.id == "result")
    need(sum(1 for _ in ast.walk(expr)) <= 120)
    return expr.comparators[0]


def claim_form(claim, names):
    return normal(claim_expression(claim), names)


def decision(node, names):
    """Each leaf is exact integer arithmetic. Compare both arms, even unreachable ones."""
    if not isinstance(node, ast.IfExp):
        return ["int", normal(node, names)]
    test = node.test
    need(isinstance(test, ast.Compare) and len(test.ops) == 1)
    op = type(test.ops[0])
    tags = {ast.Lt: "lt", ast.Gt: "lt", ast.LtE: "le", ast.GtE: "le", ast.Eq: "eq", ast.NotEq: "ne"}
    need(op in tags)
    left, right = normal(test.left, names), normal(test.comparators[0], names)
    if op in (ast.Gt, ast.GtE) or (op in (ast.Eq, ast.NotEq) and left > right):
        left, right = right, left
    return ["if", [tags[op], left, right], decision(node.body, names), decision(node.orelse, names)]


def equivalent_decisions(left, right):
    """Partition by x for one input, or d=x-y when every guard depends only on d.

    For two inputs substitute x=d+y. The remaining coefficient of y is the
    sum of the original slopes. Even a singleton d leaves y unrestricted.
    """
    cuts = set()

    def partition(tree):
        if tree[0] == "int":
            need(len(tree[1]) in (2, 3))
            return
        _, a, b = tree[1]
        need(len(a) == len(b) and len(a) in (2, 3))
        if len(a) == 3:
            need(a[0] + a[1] == b[0] + b[1])
        slope = a[0] - b[0]
        if slope:
            # The truth of every comparison is fixed between consecutive cuts.
            # Isolate floor(root) to include equality at an integral root.
            root = (b[-1] - a[-1]) // slope
            cuts.update((root, root + 1))
        partition(tree[2])
        partition(tree[3])

    def value(form, x):
        return form[0] * x + form[-1]

    def leaf(tree, x):
        ops = {"lt": operator.lt, "le": operator.le, "eq": operator.eq, "ne": operator.ne}
        while tree[0] == "if":
            op, a, b = tree[1]
            tree = tree[2] if ops[op](value(a, x), value(b, x)) else tree[3]
        return tree[1]

    partition(left)
    partition(right)
    edges = [None, *sorted(cuts), None]
    for lo, hi in zip(edges, edges[1:]):
        x = lo if lo is not None else hi - 1 if hi is not None else 0
        a, b = leaf(left, x), leaf(right, x)
        need(len(a) == len(b))
        if lo is not None and hi == lo + 1:
            if len(a) == 3 and a[0] + a[1] != b[0] + b[1]:
                return False
            if value(a, x) != value(b, x):
                return False
        elif a != b:
            return False
    return True


def branch_record(raw, symbol, claim):
    names, node = source_expression(raw, symbol)
    tree = decision(node, names)
    if claim == TYPE_CLAIM:
        expected = ["type", "int"]
    else:
        expected = decision(claim_expression(claim), names)
        if tree != expected:
            need(len(names) <= 2)
            if not equivalent_decisions(tree, expected):
                raise ValueError("Source and claim differ on an integer interval")
    return dict(format=BRANCH, sha256=hashlib.sha256(raw).hexdigest(), symbol=symbol, claim=claim,
                parameters=names, encoding=tree, claim_encoding=expected, return_type="int", scope=SCOPE)


def witness_value(node, env):
    """Interpret one closed integer expression using only built-in values."""
    if isinstance(node, ast.Name) and node.id in env:
        return env[node.id]
    if isinstance(node, ast.Constant):
        need(type(node.value) is int and node.value.bit_length() <= 512)
        return node.value
    if isinstance(node, ast.IfExp):
        guard = witness_value(node.test, env)
        need(type(guard) is bool)
        return witness_value(node.body if guard else node.orelse, env)
    if isinstance(node, ast.UnaryOp):
        value = witness_value(node.operand, env)
        if isinstance(node.op, ast.Not) and type(value) is bool:
            return not value
        need(isinstance(node.op, ast.USub) and type(value) is int)
        return -value
    if isinstance(node, ast.BinOp):
        ops = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul}
        a, b = witness_value(node.left, env), witness_value(node.right, env)
        need(type(a) is int and type(b) is int and type(node.op) in ops)
        value = ops[type(node.op)](a, b)
        need(value.bit_length() <= 512)
        return value
    if isinstance(node, ast.BoolOp):
        values = [witness_value(n, env) for n in node.values]
        need(all(type(v) is bool for v in values))
        return all(values) if isinstance(node.op, ast.And) else any(values)
    need(isinstance(node, ast.Compare))
    ops = {ast.Eq: operator.eq, ast.NotEq: operator.ne, ast.Lt: operator.lt,
           ast.LtE: operator.le, ast.Gt: operator.gt, ast.GtE: operator.ge}
    parts = [witness_value(n, env) for n in [node.left, *node.comparators]]
    need(all(type(v) is int for v in parts) and all(type(op) in ops for op in node.ops))
    return all(ops[type(op)](a, b) for op, a, b in zip(node.ops, parts, parts[1:]))


def verify_witness(raw, symbol, claim, requires, artifact):
    """Recheck a single counterexample against independently supplied inputs."""
    names, node = source_expression(raw, symbol)
    need(isinstance(artifact, dict) and isinstance(requires, list) and len(requires) <= 40)
    values = artifact.get("inputs")
    need(isinstance(values, list) and len(values) == len(names))
    need(all(type(v) is int and v.bit_length() <= 512 for v in values))
    env = dict(zip(names, values))
    for rule in requires:
        need(isinstance(rule, str) and 0 < len(rule) <= 500 and rule.isascii()
             and rule.isprintable() and "#" not in rule)
        if any(rule.strip() == f"type({k}) is int" or
               rule.strip().removesuffix(".") in (f"{k} is an integer", f"{k} is an exact built-in integer")
               for k in names):
            continue
        condition = ast.parse(rule, mode="eval").body
        need(sum(1 for _ in ast.walk(condition)) <= 120)
        if witness_value(condition, env) is not True:
            raise ValueError("Counterexample outside input requirements")
    rhs = claim_expression(claim)
    aliases = {f"arg{i}": name for i, name in enumerate(names)}
    bindings = env
    if any(isinstance(n, ast.Name) and n.id in aliases for n in ast.walk(rhs)):
        need(all(key not in env or key == name for key, name in aliases.items()))
        bindings = {key: env[name] for key, name in aliases.items()}
    actual, expected = witness_value(node, env), witness_value(rhs, bindings)
    need(type(actual) is int and type(expected) is int)
    checked = dict(format=WITNESS, sha256=hashlib.sha256(raw).hexdigest(), symbol=symbol,
                   claim=claim, requires=requires, parameters=names, inputs=values,
                   actual=actual, expected=expected, scope=SCOPE)
    if actual == expected or json.dumps(artifact, sort_keys=True) != json.dumps(checked, sort_keys=True):
        raise ValueError("Counterexample disagrees with source or claim")
    fn = next(n for n in ast.parse(raw.decode("utf-8-sig")).body
              if isinstance(n, ast.FunctionDef) and n.name == symbol)
    keywords = {a.arg for a in fn.args.kwonlyargs}
    args = ", ".join(f"{k}={v}" if k in keywords else str(v) for k, v in env.items())
    return (f"{symbol}({args}) expected {expected}, got {actual}. "
            "Checked against the source and input requirements for this input.")


def domain_guards(node, names):
    """Flatten conjunctions and chained comparisons without losing any condition."""
    if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
        for part in node.values:
            yield from domain_guards(part, names)
        return
    need(isinstance(node, ast.Compare))
    left = node.left
    for op, right in zip(node.ops, node.comparators):
        test = ast.Compare(left=left, ops=[op], comparators=[right])
        yield decision(ast.IfExp(test=test, body=ast.Constant(1), orelse=ast.Constant(0)), names)[1]
        left = right


def impossible(rows, budget):
    """Eliminate variables from linear inequalities of the form row dot (x,1) >= 0.

    A negative constant after positive linear combinations proves inconsistency.
    Failure to find one gives no proof, including for integer-only contradictions.
    """
    while rows:
        if any(not any(r[:-1]) and r[-1] < 0 for r in rows):
            return True
        if len(rows[0]) == 1:
            break
        pos = [r for r in rows if r[0] > 0]
        neg = [r for r in rows if r[0] < 0]
        budget[0] -= len(rows) + len(pos) * len(neg)
        need(budget[0] >= 0)
        next_rows = {r[1:] for r in rows if not r[0]}
        for a in pos:
            for b in neg:
                next_rows.add(tuple(a[0]*y - b[0]*x for x, y in zip(a[1:], b[1:])))
        rows = list(next_rows)
    return False


def scoped_record(raw, symbol, claim, requires, point):
    """Rule out both directions of inequality on every reachable pair of leaves."""
    names, expr = source_expression(raw, symbol)
    source = decision(expr, names)
    expected = decision(claim_expression(claim), names)
    need(isinstance(requires, list) and 1 <= len(requires) <= 40)
    need(isinstance(point, list) and len(point) == len(names)
         and all(type(x) is int and x.bit_length() <= 512 for x in point))
    guards = []
    for rule in requires:
        need(isinstance(rule, str) and 0 < len(rule) <= 500 and rule.isascii()
             and rule.isprintable() and "#" not in rule)
        condition = ast.parse(rule, mode="eval").body
        need(witness_value(condition, dict(zip(names, point))) is True)
        guards.extend(domain_guards(condition, names))
    need(0 < len(guards) <= 40)
    budget = [30000]

    def check(left, right, pending, rows):
        budget[0] -= 1
        need(budget[0] >= 0)
        if pending:
            (op, a, b), truth = pending[-1]
            rest = pending[:-1]
            # All operands are integers. a < b is equivalent to b-a-1 >= 0.
            def difference(x, y, strict=False):
                r = [u-v for u, v in zip(x, y)]
                r[-1] -= int(strict)
                return tuple(r)
            if op in ("eq", "ne"):
                if truth == (op == "eq"):
                    check(left, right, rest, rows + [difference(a,b), difference(b,a)])
                else:
                    for x, y in ((a,b), (b,a)):
                        check(left, right, rest, rows + [difference(x,y,True)])
            else:
                bound = difference(b,a,op == "lt") if truth else difference(a,b,op == "le")
                check(left, right, rest, rows + [bound])
        elif left[0] == "if":
            for arm, truth in zip(left[2:], (True, False)):
                check(arm, right, [(left[1], truth)], rows)
        elif right[0] == "if":
            check(right, left, [], rows)
        elif left != right:
            for a, b in ((left[1], right[1]), (right[1], left[1])):
                diff = [x-y for x, y in zip(a, b)]
                diff[-1] -= 1
                need(impossible(rows + [tuple(diff)], budget))

    check(source, expected, [(g, True) for g in guards], [])
    return dict(format=SCOPED, sha256=hashlib.sha256(raw).hexdigest(), symbol=symbol,
                claim=claim, parameters=names, encoding=source, claim_encoding=expected,
                requires=requires, guards=guards, feasible_input=point, scope=SCOPE)


def batch_record(raw, symbol, claim, requires):
    """Independently recognize ceil(n/d) for n >= 0 and d > 0.

    Write n = q*d + r with 0 <= r < d. Then (r+d-1)//d is zero
    exactly at r=0 and one otherwise. Thus the result is nonnegative
    and removing one batch always leaves insufficient capacity.
    """
    names, expr = source_expression(raw, symbol)
    need(len(names) == 2 and type(requires) is list and len(requires) == 2)
    n, d = names
    need(all(type(x) is str for x in requires))
    need(sorted(requires) == sorted([f"{n} >= 0", f"{d} > 0"]))
    need(claim in (BATCH_RULE, "result >= 0", f"(result - 1) * {d} < {n} <= result * {d}"))
    need(isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.FloorDiv)
         and isinstance(expr.right, ast.Name) and expr.right.id == d)
    numerator = normal(expr.left, names)
    if numerator != [1, 1, -1]:
        if claim == "result >= 0":
            raise Unsupported("Different numerator requires separate reasoning")
        raise ValueError("Source numerator does not implement ceiling division")
    return dict(format=BATCH, sha256=hashlib.sha256(raw).hexdigest(), symbol=symbol,
                claim=claim, requires=requires, parameters=names, numerator=numerator,
                divisor=d, scope=SCOPE)


def verify(raw, symbol, claim, certificate, requires=None):
    """The caller supplies the expected source, symbol and claim independently."""
    need(isinstance(certificate, dict))
    if certificate.get("format") == BATCH:
        expected = batch_record(raw, symbol, claim, requires)
        if json.dumps(certificate, sort_keys=True) != json.dumps(expected, sort_keys=True):
            raise ValueError("Ceiling division certificate mismatch")
        return
    if certificate.get("format") == SCOPED:
        expected = scoped_record(raw, symbol, claim, requires, certificate.get("feasible_input"))
        if json.dumps(certificate, sort_keys=True) != json.dumps(expected, sort_keys=True):
            raise ValueError("Scoped certificate mismatch")
        return
    if certificate.get("format") == BRANCH:
        expected = branch_record(raw, symbol, claim)
        if json.dumps(certificate, sort_keys=True) != json.dumps(expected, sort_keys=True):
            raise ValueError("Conditional certificate mismatch")
        return
    names, vector = source_form(raw, symbol)
    if vector != claim_form(claim, names):
        raise ValueError("Source and expected claim differ")
    expected = dict(format=FORMAT, sha256=hashlib.sha256(raw).hexdigest(), symbol=symbol,
                    claim=claim, parameters=names, coefficients=vector, scope=SCOPE)
    if json.dumps(certificate, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise ValueError("Certificate mismatch")


def main():
    witness = len(sys.argv) == 7 and sys.argv[1] == "--witness"
    scoped = len(sys.argv) == 7 and sys.argv[1] == "--requires"
    if witness or scoped:
        path, symbol, claim, rules, artifact = sys.argv[2:]
    elif len(sys.argv) != 5:
        raise ValueError("Usage: affine_certificate.py SOURCE SYMBOL EXPECTED_CLAIM CERTIFICATE_OR_CONTRACT")
    else:
        path, symbol, claim, artifact = sys.argv[1:]
    with open(path, "rb") as stream:
        raw = stream.read(65537)
    with open(artifact, "rb") as stream:
        data = stream.read(4000001)
    need(len(data) <= 4000000)
    cert = json.loads(data)
    if witness:
        need(isinstance(cert, dict))
        verify_witness(raw, symbol, claim, json.loads(rules), cert.get("witness", cert))
        print("Counterexample checked for one input.", SCOPE)
        return
    if scoped and isinstance(cert, dict) and "inferred_results" in cert:
        need(cert.get("claim") == claim and cert.get("symbol") == symbol and cert.get("status") in ("proved", "model_proved"))
        need(cert.get("assumptions") == json.loads(rules))
        cert = cert["inferred_results"][0]["certificate"]
    if "units" in cert:
        clauses = cert["units"][symbol]["clauses"]
        matches = [c for c in clauses if c["kind"] == "ensures" and c["text"] == claim]
        need(len(matches) == 1)
        cert = matches[0].get("certificate") or matches[0]["evidence"]["certificate"]
    if scoped:
        need(isinstance(cert, dict) and cert.get("format") in (SCOPED, BATCH))
    verify(raw, symbol, claim, cert, json.loads(rules) if scoped else None)
    print("Certificate checked under supplied requirements." if scoped else "Certificate checked.", SCOPE)


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, IndexError, SyntaxError, ValueError, TypeError, RecursionError) as exc:
        print("Certificate rejected.", str(exc)[:160], file=sys.stderr)
        sys.exit(2)
