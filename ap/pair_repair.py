"""Infer an exact arithmetic condition without mutating the failing contract."""
from . import kernel, native_fill, related_inputs
from .core import digest, require


def propose(parsed, rules):
    """Try either limit alone before requiring both. Never discard a caller clause."""
    f = parsed[0]
    op = f.get("adjust")
    require(op in ("add", "sub"), "Expected addition or subtraction.")
    buf = f["buf"]
    lo, hi = f.get("lo", "0"), f.get("hi", f"len({buf})")
    cell = f"each({buf}, {lo}, {hi})"
    sign = "-" if op == "add" else "+"
    operand = f["val"]
    lower = f"{cell} >= {related_inputs.MIN} {sign} {operand}"
    upper = f"{cell} <= {related_inputs.MAX} {sign} {operand}"
    for extra in ([lower], [upper], [lower, upper]):
        problem = related_inputs.analyze(parsed, rules + extra)
        if problem.fault is None:
            return extra, problem
    raise ValueError("No sufficient arithmetic condition found.")


def module(raw, lang, symbol, parsed, rules, extra, problem):
    """Check both clause lists and the exact safe subset in the same source model."""
    f, mode, flags, domain, claim = parsed
    ids = native_fill.source_literals(f, flags)[0]
    text, names = related_inputs.evidence(raw, lang, symbol, claim, rules + extra, parsed, problem)
    count = len(rules) - len(domain) + 1
    text += f"""
def originalPairs : List PairClause := callerPairs.take {count}
set_option maxRecDepth 4096 in
theorem checkedSafeSubset :
    pairRules .{lang} .{mode} ⟨{ids}⟩ originalPairs = {[list(r.encode()) for r in rules]} ∧
    ∀ x v, pairInput callerPairs x v ↔
      pairInput originalPairs x v ∧ fits32 (Adjust.eval .{f['adjust']} v x) := by
  refine ⟨by decide, ?_⟩
  intro x v
  simp [originalPairs]
  all_goals omega
#print axioms checkedSafeSubset
"""
    return text, names | {"checkedSafeSubset"}


def suggestion(raw, lang, symbol, parsed, rules):
    """Only expose a compact, recheckable suggestion after independent validation."""
    extra, problem = propose(parsed, rules)
    text, names = module(raw, lang, symbol, parsed, rules, extra, problem)
    axioms = kernel.check_lean_module(text, names)
    return dict(append_requires=extra, theorem_sha256=digest(text.encode()), axioms=axioms,
                check="kernel_checked", caller_check="unchecked",
                scope="Exactly the signed 32-bit safe pairs among the original permitted pairs. "
                      "Use mathematical integers to interpret these comparisons. "
                      "The original contract still admits overflow.")
