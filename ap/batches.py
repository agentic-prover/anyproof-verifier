"""Check guarded Python batch counts with exact integer arithmetic, without imports."""
import ast
import re

import z3

from . import affine_certificate, composition, contracts, examples
from .core import python_source

NAMES = {"chunk_count", "batch_count", "page_count", "count_chunks", "count_batches", "count_pages"}
ORIGIN = "name heuristic; confirm intent"
TOOL = "z3-batch"
RULE = "For nonnegative totals and positive sizes, return the smallest number of batches that fits all items"
GUARD = "Negative totals or nonpositive sizes select the ValueError branch"
SCOPE = "Exact Python integers, standard bindings. Checks the function body only, excluding exception message evaluation."


def arithmetic(node, env, divisor):
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -arithmetic(node.operand, env, divisor)
    if isinstance(node, ast.BinOp):
        left = arithmetic(node.left, env, divisor)
        if isinstance(node.op, (ast.FloorDiv, ast.Mod)):
            if not isinstance(node.right, ast.Name) or node.right.id != divisor:
                raise ValueError("unsupported divisor")
            return left / env[divisor] if isinstance(node.op, ast.FloorDiv) else left % env[divisor]
        if isinstance(node.op, (ast.Add, ast.Sub)):
            right = arithmetic(node.right, env, divisor)
            return left + right if isinstance(node.op, ast.Add) else left - right
    return composition.term(node, env)


def message(node, names):
    if isinstance(node, ast.Constant):
        return type(node.value) is str
    # Common Boltons message template with one exact integer argument.
    return (isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod)
            and isinstance(node.left, ast.Constant) and type(node.left.value) is str
            and re.fullmatch(r"[^%]*%r[^%]*", node.left.value)
            and isinstance(node.right, ast.Tuple) and len(node.right.elts) == 1
            and isinstance(node.right.elts[0], ast.Name) and node.right.elts[0].id in names)


def model(fn):
    names = composition.params(fn)
    if len(names) != 2:
        return
    total, size = names
    if total not in ("total", "count", "item_count", "total_items", "n") or size not in (
            "size", "chunk_size", "page_size", "batch_size", "per_page"):
        return
    n, d = z3.Ints("total size")
    env = {total: n, size: d}
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    if not body or not isinstance(body[-1], ast.Return) or len(body) > 8:
        return
    if any(isinstance(x, (ast.NamedExpr, ast.Yield, ast.YieldFrom)) for x in ast.walk(fn)):
        return
    branches = []
    for stmt in body[:-1]:
        if not isinstance(stmt, ast.If) or stmt.orelse or len(stmt.body) != 1:
            return
        test = composition.predicate(stmt.test, env)
        action = stmt.body[0]
        if isinstance(action, ast.Return):
            # No division before a guard. Zero sizes have Python exception semantics.
            value = composition.term(action.value, env)
        elif isinstance(action, ast.Raise) and action.cause is None:
            exc = action.exc
            if isinstance(exc, ast.Call):
                if exc.keywords or len(exc.args) > 1 or any(not message(arg, names) for arg in exc.args):
                    return
                exc = exc.func
            if not isinstance(exc, ast.Name) or exc.id != "ValueError":
                return
            value = None
        else:
            return
        branches.append((test, value))
    result = arithmetic(body[-1].value, env, size)
    raises = z3.BoolVal(False)
    for test, value in reversed(branches):
        raises = z3.If(test, value is None, raises)
        if value is not None:
            result = z3.If(test, value, result)
    return total, size, n, d, raises, result


def check(fn, unit, sha, translated, raw):
    total, size, n, d, raises, result = translated
    valid = z3.And(n >= 0, d > 0)
    fits = z3.And((result - 1) * d < n, n <= result * d)
    rules = [cl["text"] for cl in unit["clauses"] if cl["kind"] == "requires"]
    if any(not r.isascii() or not r.isprintable() or "#" in r for r in rules):
        raise ValueError("Unsupported batch input requirement")
    conditions = examples.input_conditions(unit, {total: n, size: d})
    solver = z3.Solver()
    solver.set(timeout=250)
    solver.add(*conditions)
    # Establish feasibility separately. An empty domain can never earn a proof.
    if solver.check(valid) != z3.sat:
        raise ValueError("No feasible valid batch input established")
    invalid = solver.check(z3.Not(valid))
    if invalid == z3.unknown:
        raise ValueError("Inconclusive batch input domain")
    source_cert = None
    if invalid == z3.unsat:
        try:
            source_cert = affine_certificate.batch_record(raw, fn.name, RULE, rules)
        except affine_certificate.Unsupported:
            pass
        except ValueError:
            # The input form is supported but its numerator differs. A solver
            # proof of minimal capacity would conflict with the source.
            source_cert = False
    obligations = {}
    if invalid == z3.sat:
        obligations[GUARD] = z3.And(z3.Not(valid), z3.Not(raises))
    else:
        # Retire only our unconfirmed guess. Never discard explicit rules,
        # confirmations or a separate check supplied by the project.
        unit["clauses"][:] = [c for c in unit["clauses"] if not (
            c["kind"] == "ensures" and c["text"] == GUARD and c["origin"] == ORIGIN
            and not c.get("confirmed_scope") and not c.get("secondary")
            and (c.get("evidence") or {}).get("tool") in (None, TOOL))]
    obligations[RULE] = z3.And(valid, z3.Or(raises, z3.Not(fits)))
    scope = SCOPE + (" Under the declared input requirements." if rules else "")
    explicit = {
        f"(result - 1) * {size} < {total} <= result * {size}": RULE,
        "result >= 0": RULE,
        f"{total} != 0 or result == 0": RULE,
        f"result == 0 if {total} == 0 else result >= 1": RULE,
        f"ValueError when {total} < 0": GUARD,
        f"ValueError when {size} <= 0": GUARD,
        f"ValueError when {total} < 0 or {size} <= 0": GUARD,
    }
    guarded = invalid == z3.unsat
    for rule, bad in obligations.items():
        verdict = solver.check(bad)
        if verdict == z3.unsat:
            status, note = "proved", scope
        elif verdict == z3.sat:
            witness = solver.model()
            a, b = [witness.eval(x, model_completion=True).as_long() for x in (n, d)]
            prefix = f"{fn.name}({total}={a}, {size}={b})"
            if rule == GUARD:
                note = f"{prefix} bypasses the expected ValueError guard. "
            else:
                got = "ValueError branch" if z3.is_true(witness.eval(raises)) else str(witness.eval(result))
                note = f"{prefix} expected {(a + b - 1) // b}, got {got}. "
            status, note = "refuted", note + scope
        else:
            continue
        if rule == RULE and source_cert is not None and bool(source_cert) != (status == "proved"):
            raise ValueError("Independent source check disagrees with the batch model")
        if rule == GUARD:
            guarded = status == "proved"
        if len(unit["clauses"]) < 40:
            contracts.add(unit, "ensures", rule, ORIGIN)
        for clause in unit["clauses"]:
            text = clause["text"]
            derived = text != rule
            if derived and (status != "proved" or explicit.get(text) != rule):
                continue
            if derived and rule == RULE and not guarded:
                continue  # A plain ensures clause also covers unexpected normal returns.
            kind = "raises" if derived and rule == GUARD else "ensures"
            if clause["kind"] != kind or (clause.get("evidence") or {}).get("tool") not in (None, TOOL):
                continue
            if derived and rule == GUARD and rules:
                # An unreachable exception must never be called confirmed.
                trigger = {f"ValueError when {total} < 0": n < 0,
                           f"ValueError when {size} <= 0": d <= 0}.get(text, z3.Not(valid))
                if solver.check(trigger) != z3.sat:
                    continue
            receipt = None
            if rule == RULE and status == "proved" and source_cert:
                try:
                    cert = affine_certificate.batch_record(raw, fn.name, text, rules)
                    receipt = contracts.ReplayedCertificate(raw, fn.name, text, cert, rules)
                except affine_certificate.Unsupported:
                    pass
                except ValueError as exc:
                    raise ValueError("Independent source check disagrees with the batch model") from exc
            contracts.attach(unit, clause, status, TOOL, note)
            if receipt is not None:
                clause["evidence"]["certificate"] = receipt
            clause["evidence"]["module_digest"] = sha


def infer(contract, raw):
    if contracts.digest(raw) != contract["sha256"]:
        return
    try:
        tree = ast.parse(python_source(raw))
    except (SyntaxError, ValueError, RecursionError):
        return
    for fn in tree.body:
        if not isinstance(fn, ast.FunctionDef) or fn.name not in NAMES:
            continue
        unit = contract["units"].get(fn.name)
        if (not unit or unit.get("waived") or unit["lines"] != [fn.lineno, fn.end_lineno]
                or sum(getattr(n, "name", None) == fn.name for n in tree.body) != 1
                or not composition.standard_bindings(tree, fn.name, ("ValueError",))):
            continue
        try:
            translated = model(fn)
            if translated is not None:
                check(fn, unit, contract["sha256"], translated, raw)
        except (ValueError, SyntaxError, RecursionError, z3.Z3Exception) as exc:
            if any(c["kind"] == "requires" for c in unit["clauses"]):
                unit["translation_issue"] = f"Batch check withheld. {str(exc)[:160]}"
                for clause in unit["clauses"]:
                    ev = clause.get("evidence") or {}
                    if ev.get("tool") == TOOL:
                        ev["fingerprint"] = "batch-review"
                        ev.pop("certificate", None)
