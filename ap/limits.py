"""Model a small, closed set of TypeScript limit expressions without running them."""
import re

import z3

from . import contracts

RULE = "For finite numeric input x, return max(1, floor(x))"
ORIGIN = "name heuristic; confirm intent"
TOOL = "z3-limit"
SCOPE = "Extracted function only. Assumes standard built-ins. Invalid inputs and fallback behavior excluded."
FALLBACK = "For non-numbers, NaN and infinities, return the second argument unchanged"
HEADER = re.compile(
    r'(?:export )?function ([a-zA-Z_]\w*(?:PositiveLimit|ActionLimit))'
    r'\(([a-zA-Z_]\w*): (number|unknown)(?:, ([a-zA-Z_]\w*): number)?\): number \{ (.*) \}',
    re.ASCII,
)


def model(symbol, source):
    # Reject automatic semicolon insertion and non-ASCII line terminators.
    if not source.isascii() or re.search(r'\breturn[ \t]*[\r\n]', source):
        return
    match = HEADER.fullmatch(" ".join(source.split()))
    if not match or match[1] != symbol:
        return
    _, arg, kind, fallback, body = match.groups()
    if {arg, fallback} & {"Math", "Number", symbol} or arg == fallback:
        return
    finite = f"!Number.isFinite({arg})"
    floor = f"Math.floor({arg})"
    x = z3.Real("x")
    rounded = z3.ToInt(x)
    positive = z3.If(rounded < 1, 1, rounded)
    for text, result in [(floor, rounded), (f"Math.max(1, {floor})", positive)]:
        end = f"return {text};"
        if fallback and kind == "unknown":
            if body == f'if (typeof {arg} !== "number" || {finite}) {{ return {fallback}; }} {end}':
                return x, result
        elif not fallback and kind == "number":
            for op, guard in [("<= 0", x <= 0), ("< 1", x < 1)]:
                if body == f"if ({finite} || {arg} {op}) {{ return 1; }} {end}":
                    return x, z3.If(guard, 1, result)


def fallback_claim(unit, symbol, source, digest):
    """Check invalid-input control flow by exhaustive primitive type partition."""
    if not source.isascii() or re.search(r"\breturn[ \t]*[\r\n]", source):
        return
    match = HEADER.fullmatch(" ".join(source.split()))
    if not match or match[1] != symbol or match[3] != "unknown":
        return
    _, arg, _, fallback, body = match.groups()
    if (not fallback or fallback == arg or {arg, fallback} & {"Math", "Number", symbol}
            or not re.search("fallback|default", fallback, re.I)):
        return
    guard = f'if (typeof {arg} !== "number" || !Number.isFinite({arg}))'
    for value in (fallback, "0", "1"):
        if body != f"{guard} {{ return {value}; }} return Math.max(1, Math.floor({arg}));":
            continue
        clause = contracts.add(unit, "ensures", FALLBACK, ORIGIN)
        if (clause["origin"] not in (ORIGIN, "confirmed via CLI")
                or (clause.get("evidence") or {}).get("tool", "ts-guard") != "ts-guard"):
            return
        if value == fallback:
            status = "proved"
            note = ("Non-numbers take the typeof branch. NaN and both infinities fail "
                    "standard Number.isFinite. The guard returns the unmodified parameter.")
        else:
            status = "refuted"
            note = f"Input NaN with fallback 2 expected 2, got {value}."
        contracts.attach(unit, clause, status, "ts-guard", note)
        clause["evidence"]["module_digest"] = digest
        return


def infer(contract, raw):
    if contracts.digest(raw) != contract["sha256"]:
        return
    lines = raw.decode("utf8", "replace").split("\n")
    for symbol, unit in contract["units"].items():
        start, stop = unit["lines"]
        if unit.get("waived") or stop - start > 20 or len(unit["clauses"]) >= 40:
            continue
        source = "\n".join(lines[start-1:stop])
        fallback_claim(unit, symbol, source, contract["sha256"])
        if len(unit["clauses"]) >= 40:
            continue
        pair = model(symbol, source)
        if pair is None:
            continue
        clause = contracts.add(unit, "ensures", RULE, ORIGIN)
        previous = clause.get("evidence") or {}
        if clause["origin"] not in (ORIGIN, "confirmed via CLI") or previous.get("tool", TOOL) != TOOL:
            continue
        x, result = pair
        solver = z3.Solver()
        solver.set(timeout=150)
        solver.add(result != z3.If(x < 1, 1, z3.ToInt(x)))
        verdict = solver.check()
        if verdict == z3.unsat:
            status, note = "proved", SCOPE
        elif verdict == z3.sat:
            # Only report a counterexample after validating a representable input.
            for value in ("0.5", "0", "-1", "1"):
                witness = z3.RealVal(value)
                if solver.check(x == witness) == z3.sat:
                    actual = solver.model().eval(result)
                    status, note = "refuted", f"x={value} expected 1, got {actual}. " + SCOPE
                    break
            else:
                continue
        else:
            continue
        contracts.attach(unit, clause, status, TOOL, note)
        clause["evidence"]["module_digest"] = contract["sha256"]
