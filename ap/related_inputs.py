"""Propose witnesses for linear constraints on a cell and a shared operand.

Lean checks the original comparisons, without relying on the elimination algorithm.
"""
from pathlib import Path
import re
from typing import NamedTuple

from .core import require

MIN, MAX = -(2**31), 2**31 - 1
OPS = {"<": "(some .lt)", ">": "(some .gt)", "<=": "(some .le)", ">=": "(some .ge)", "==": "none"}


class Related(NamedTuple):
    clauses: list[str]
    witness: tuple[int, int]
    fault: tuple[int, int, int] | None


def matches(parsed, rules):
    fields = parsed[0]
    return "adjust" in fields and isinstance(rules, list) and any(
        isinstance(r, str) and "each(" in r and re.search(r"\b" + re.escape(fields["val"]) + r"\b", r)
        for r in rules)


def witness(rows):
    """Eliminate v from a*x+b*v <= k. Unit v coefficients make projection exact."""
    lower, upper = [(0, MIN)], [(0, MAX)]
    limits = []
    for a, b, k in rows:
        require(b in (-1, 0, 1), "Expected a unit coefficient.")
        if b == 1:
            upper.append((-a, k))
        elif b == -1:
            lower.append((a, -k))
        else:
            limits.append((a, k))
    limits.extend((l-u, q-p) for l, p in lower for u, q in upper)
    lo, hi = MIN, MAX
    for a, k in limits:
        if a > 0:
            hi = min(hi, k // a)
        elif a < 0:
            lo = max(lo, -((-k) // a))
        elif k < 0:
            return None
    if lo <= hi:
        return lo, max(a*lo + p for a, p in lower)
    return None


def expression(text, cell, scalar):
    def atom(token):
        if token == cell:
            return ".cell", (1, 0, 0)
        if token == scalar:
            return ".scalar", (0, 1, 0)
        require(re.fullmatch(r"0|-?[1-9][0-9]{0,9}", token), "Expected a cell, operand or integer.")
        return f"(.lit ({int(token)}))", (0, 0, int(token))

    parts = re.split(r" ([+-]) ", text)
    if len(parts) == 1:
        term, coefficients = atom(text)
        return f"(.atom {term})", coefficients
    require(len(parts) == 3, "Use one sum or difference per side.")
    l, a = atom(parts[0])
    r, b = atom(parts[2])
    op, sign = ("add", 1) if parts[1] == "+" else ("sub", -1)
    return f"(.{op} {l} {r})", tuple(x + sign*y for x, y in zip(a, b))


def constraints(parsed, rules):
    """Keep exact Lean clauses alongside inequalities used solely to propose witnesses."""
    from .native_fill import input_interval, signed_term
    f, _, _, domain, _ = parsed
    prefix = domain[:-1]
    require(f["adjust"] in ("add", "sub", "mul") and "each" not in f.values()
            and rules[:len(prefix)] == prefix and 1 <= len(rules)-len(prefix) <= 8,
            "Keep access rules and use up to eight signed input comparisons.")
    buf = f["buf"]
    lo, hi = f.get("lo", "0"), f.get("hi", f"len({buf})")
    cell, scalar = f"each({buf}, {lo}, {hi})", f["val"]
    rows, terms = [], []
    for rule in rules[len(prefix):]:
        require(isinstance(rule, str) and len(rule) <= 1024, "Expected a short comparison.")
        if cell not in rule or not re.search(r"\b" + re.escape(scalar) + r"\b", rule):
            side = cell in rule
            spec = input_interval(rule, cell if side else scalar)
            terms.append(f"(.single {str(side).lower()} {signed_term(spec)})")
            a, b = (1, 0) if side else (0, 1)
            rows.extend([(a, b, spec.bounds[1]), (-a, -b, -spec.bounds[0])])
            continue
        require(f["adjust"] != "mul", "Use independent element and multiplier bounds.")
        parts = re.split(r" (<=|>=|==|<|>) ", rule)
        require(len(parts) == 3, "Expected one relation per clause.")
        left, op, right = parts
        l, lhs = expression(left, cell, scalar)
        r, rhs = expression(right, cell, scalar)
        a, b, c = (x-y for x, y in zip(lhs, rhs))
        require(abs(a) == abs(b) == 1, "Use unit coefficients for both inputs.")
        terms.append(f"(.relation {l} {OPS[op]} {r})")
        if op in ("<", "<=", "=="):
            rows.append((a, b, -c - (op == "<")))
        if op in (">", ">=", "=="):
            rows.append((-a, -b, c - (op == ">")))
    return rows, terms


def analyze(parsed, rules):
    from .native_fill import EmptyArrayRange
    f = parsed[0]
    rows, terms = constraints(parsed, rules)
    good = witness(rows)
    if good is None:
        raise EmptyArrayRange("No signed element and operand satisfy all conditions on a nonempty slice.")
    if f["adjust"] == "mul":
        from .native_fill import input_groups
        groups = input_groups(parsed, rules)
        bad = next(((x, v, x*v) for x in groups.cells for v in groups.operands
                    if not MIN <= x*v <= MAX), None)
        return Related(terms, good, bad)
    s = 1 if f["adjust"] == "add" else -1
    bad = witness(rows + [(1, s, MIN-1)]) or witness(rows + [(-1, -s, -MAX-1)])
    return Related(terms, good, (*bad, bad[0]+s*bad[1]) if bad else None)


def evidence(raw, lang, symbol, claim, rules, parsed, problem, failure=None):
    from .native_fill import module, source_literals
    fields, mode, flags, domain, _ = parsed
    ids = source_literals(fields, flags)[0]
    text, names = module(raw, lang, symbol, claim, domain, parsed)
    for name in ("ElementDomain", "IntervalRules", "HalfBounds", "RelatedInputs"):
        text += Path(__file__).with_name(name + ".lean").read_text(encoding="utf8")
    args = f".{lang} .{mode} .{fields['adjust']}"
    x, v = problem.witness if failure is None else failure[:2]
    theorem = "checkedPairs" if failure is None else "checkedPairFailure"
    text += f"""
def callerPairs : List PairClause := [{', '.join(problem.clauses)}]
attribute [local simp] callerPairs pairInput PairClause.holds PairExpr.eval PairAtom.eval SignedRange.holds
  InputInterval.contains SignedCmp.test Adjust.eval fits32
set_option maxRecDepth 4096 in
theorem {theorem} :
    pairRules .{lang} .{mode} ⟨{ids}⟩ callerPairs = {[list(r.encode()) for r in rules]} ∧
    pairInput callerPairs ({x}) ({v}) ∧ """
    if failure is None:
        text += f"""pairMeaning {args} callerPairs := by
  refine ⟨by decide, by simp <;> omega, pairAgreement _ _ _ _ ?_⟩
  intro x v h
  simp at h ⊢
  all_goals omega
"""
        lemma = "AnyProof.Flow.pairAgreement"
    else:
        y = failure[2]
        text += f"""Adjust.eval .{fields['adjust']} ({v}) ({x}) = ({y}) ∧
    ¬ fits32 ({y}) ∧ fillDomain .{mode} [({x})] 0 1 ∧ 1 ≤ storeCap .{lang} ∧
    adjustStep .{lang} .{fields['adjust']} ({v}) 1 (0,[({x})]) = none ∧
    ¬ pairMeaning {args} callerPairs := by
  have ok : pairInput callerPairs ({x}) ({v}) := by simp <;> omega
  exact ⟨by decide, ok, by decide, by unfold fits32; decide,
    pairFailure _ _ _ _ _ _ ({y}) ok rfl (by unfold fits32; decide)⟩
"""
        lemma = "AnyProof.Flow.pairFailure"
    return text + f"#print axioms {theorem}\n#print axioms {lemma}\n", names | {theorem, lemma}
