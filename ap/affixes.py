"""Prove interval selection for a small Python string-helper grammar."""
import ast
import z3
from . import contracts

NAMES = {"removeprefix", "remove_prefix", "removesuffix", "remove_suffix"}
SCOPE = ("Built-in Python strings and standard len. Checks the returned slice, "
         "including empty affixes. Excludes subclasses and custom methods.")
ORIGIN = "name heuristic; confirm intent"


def translate(fn):
    args = fn.args
    names = [a.arg for a in args.posonlyargs + args.args]
    if (fn.decorator_list or len(names) != 2 or len(set(names)) != 2 or "len" in names
            or args.vararg or args.kwarg or args.kwonlyargs):
        return
    text, part = names
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    if (len(body) != 2 or not isinstance(body[0], ast.If) or body[0].orelse
            or len(body[0].body) != 1 or not isinstance(body[0].body[0], ast.Return)
            or not isinstance(body[1], ast.Return) or not isinstance(body[1].value, ast.Name)
            or body[1].value.id != text or body[0].body[0].value is None):
        return
    suffix = fn.name.endswith("suffix")
    method = "endswith" if suffix else "startswith"
    guard = ast.unparse(body[0].test)
    match = f"{text}.{method}({part})"
    if guard not in (match, f"{part} and {match}"):
        return
    # The unmatched branch returns the original object. For matching strings,
    # length m is between zero and n. Equal endpoints select equal code points.
    n, m = z3.Ints("length affix_length")
    value = ast.unparse(body[0].body[0].value)
    if suffix:
        if value == f"{text}[:-len({part})]":
            actual = z3.If(m == 0, 0, n - m)
        elif value == f"{text}[:len({text}) - len({part})]":
            actual = n - m
        else:
            return
        expected = n - m
    else:
        if value == f"{text}[len({part}):]":
            actual = m
        elif value == f"{text}[len({part}) + 1:]":
            actual = z3.If(m < n, m + 1, n)
        else:
            return
        expected = m
    if guard != match:
        actual = z3.If(m == 0, n if suffix else 0, actual)
    return n, m, actual != expected, "suffix" if suffix else "prefix"


def infer(contract, raw):
    if contracts.digest(raw) != contract["sha256"]:
        return
    try:
        tree = ast.parse(raw)
    except (SyntaxError, ValueError, RecursionError):
        return
    for fn in tree.body:
        if not isinstance(fn, ast.FunctionDef) or fn.name not in NAMES:
            continue
        unit = contract["units"].get(fn.name)
        if (not unit or unit.get("waived") or len(unit["clauses"]) >= 40
                or unit["lines"] != [fn.lineno, fn.end_lineno]
                or sum(getattr(n, "name", None) == fn.name for n in tree.body) != 1):
            continue
        try:
            model = translate(fn)
        except RecursionError:
            continue
        if model is None:
            continue
        n, m, wrong, label = model
        solver = z3.Solver()
        solver.set(timeout=150)
        solver.add(m >= 0, n >= m, wrong)
        verdict = solver.check()
        if verdict == z3.unsat:
            status, note = "proved", SCOPE
        elif verdict == z3.sat and solver.check(n == 1, m == 0) == z3.sat:
            status, note = "refuted", f"{fn.name}('a', '') expected 'a', got ''. " + SCOPE
        else:
            continue
        rule = f"For built-in strings remove one matching {label}, otherwise keep the input unchanged"
        clause = contracts.add(unit, "ensures", rule, ORIGIN)
        if (clause["origin"] not in (ORIGIN, "confirmed via CLI")
                or (clause.get("evidence") or {}).get("tool", "z3-affix") != "z3-affix"):
            continue
        contracts.attach(unit, clause, status, "z3-affix", note)
        clause["evidence"]["module_digest"] = contract["sha256"]
