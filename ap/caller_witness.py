"""Find a concrete call allowed by the caller and rejected by the stored helper."""
from pathlib import Path
from typing import NamedTuple

from . import array_call, call_bindings, kernel, native_fill, related_inputs
from .core import digest, require


class Failure(NamedTuple):
    index: int
    cell: int | None
    operand: int


def find(parsed, rules, helper, helper_rules, *, nonempty=False):
    """A skipped call needs a nonempty witness even for a scalar mismatch."""
    prefix = helper[-2][:-1]
    rows, _ = related_inputs.constraints(parsed, rules)
    scalar = [row for row in rows if row[0] == 0]
    for index, clause in enumerate(helper_rules[len(prefix):]):
        limits, _ = related_inputs.constraints(helper, prefix+[clause])
        for a, b, k in limits:
            negated = (-a, -b, -k-1)
            pair = related_inputs.witness((rows if a or nonempty else scalar)+[negated])
            if pair is not None:
                return Failure(index, pair[0] if a or nonempty else None, pair[1])
    return None


def module(raw, lang, symbol, claim, rules, helper_rules, prepared, failure):
    parts, problem, target = prepared
    parsed, body, helper, before, _, caller, exported = parts
    f, mode, flags, domain, _ = native_fill.inspect_fill(body, lang, helper)
    ids, style, owner = native_fill.source_literals(f, flags)
    caller_ids = native_fill.source_literals(dict(parsed[0], fn=caller), flags)[0]
    args = f".{lang} .{mode} .{f['adjust']}"
    i, x, v = failure
    require(type(i) is int and 0 <= i < len(target.clauses) and type(v) is int
            and (x is None or type(x) is int), "Invalid caller witness.")
    xs = "[]" if x is None else f"[({x})]"
    clause = target.clauses[i]
    single = domain[:-1]+[helper_rules[len(domain)-1+i]]
    text = call_bindings.prelude(f["adjust"])+Path(__file__).with_name("CallerWitness.lean").read_text(encoding="utf8")
    prefix, cut, source = call_bindings.call_source(f, raw, before)
    text += prefix + f"""
open AnyProof.Flow
def callerPairs : List PairClause := [{', '.join(problem.clauses)}]
def helperPairs : List PairClause := [{', '.join(target.clauses)}]
def unmet : PairClause := {clause}
attribute [local simp] callerPairs helperPairs unmet emptyCall singleCall pairInput PairClause.holds
  PairExpr.eval PairAtom.eval SignedRange.holds InputInterval.contains SignedCmp.test fits32
  operandInput operandOnly
set_option maxRecDepth 4096 in
theorem checkedCallerFailure :
    boundCall {args} {str(f['compound']).lower()} {owner} ⟨{ids}⟩ ⟨{caller_ids}⟩ ⟨{style}⟩
      {cut} {str(exported).lower()} {source} {list(symbol.encode())} {list(claim.encode())}
      {[list(r.encode()) for r in domain]} = true ∧
    pairRules .{lang} .{mode} ⟨{caller_ids}⟩ callerPairs = {[list(r.encode()) for r in rules]} ∧
    pairRules .{lang} .{mode} ⟨{ids}⟩ helperPairs = {[list(r.encode()) for r in helper_rules]} ∧
    helperPairs[{i}]? = some unmet ∧
    pairRules .{lang} .{mode} ⟨{ids}⟩ [unmet] = {[list(r.encode()) for r in single]} ∧
    ¬ callDomain [unmet] {xs} 0 {int(x is not None)} ({v}) ∧
    rejectedCall {args} callerPairs helperPairs {xs} ({v}) := by
  refine ⟨by decide, by decide, by decide, rfl, by decide, ?_, rejectCall _ _ _ _ _ _ _ (by decide) ?_ ?_⟩
  all_goals simp <;> omega
#print axioms checkedCallerFailure
#print axioms AnyProof.Flow.rejectCall
"""
    return text, {"checkedCallerFailure", "AnyProof.Flow.rejectCall"}


def report(raw, lang, symbol, claim, rules, helper_rules, *, suggest=True):
    prepared = array_call.prepare(raw, lang, symbol, claim, rules, helper_rules)
    from . import array_chain
    if array_chain.matches(raw):
        return array_chain.failure_report(raw, lang, symbol, claim, rules, helper_rules, prepared)
    parts, _, target = prepared
    if not target:
        return None
    parsed, body, name = parts[:3]
    helper = native_fill.inspect_fill(body, lang, name)
    failure = find(parsed, rules, helper, helper_rules)
    if failure is None:
        return None
    text, names = module(raw, lang, symbol, claim, rules, helper_rules, prepared, failure)
    axioms = kernel.check_lean_module(text, names)
    i, x, v = failure
    xs = [] if x is None else [x]
    values = dict(buf=xs, lo=0, hi=len(xs), val=v)

    def inputs(fields):
        return {fields[k]: values[k] for k in call_bindings.ROLES if k in fields}

    rule = helper_rules[len(helper[-2])-1+i]
    result = dict(status="proof_withheld", end_to_end="not established", category="array_call_mismatch",
                sha256=digest(raw), language=lang, symbol=symbol, claim=claim, requires=rules,
                reason=f"{symbol} permits a call that violates {name}'s requirement {rule}.",
                next_step="Check the caller's guard or revise the helper contract if its requirement is too strong.",
                scope="Incompatible input requirements in the restricted source model. "
                      "This does not refute the output equation or establish runtime failure.",
                counterexample=dict(inputs=inputs(parsed[0]), helper=name, helper_inputs=inputs(helper[0]),
                                    helper_requires=helper_rules, unmet_requirement=rule),
                counterexample_check="kernel_checked",
                counterexample_proof=dict(prover="Lean 4", theorem=text,
                                          theorem_sha256=digest(text.encode()), axioms=axioms))

    if suggest:
        from . import caller_repair
        try:
            subset = caller_repair.suggestion(raw, lang, symbol, claim, rules, helper_rules, parsed, helper)
        except (ValueError, OSError, RecursionError, OverflowError):
            # A failed conditional proof cannot erase the checked mismatch.
            pass
        else:
            result["compatible_subset"] = subset
            extra = " and ".join(subset["append_requires"])
            result["next_step"] = (f"Check whether callers guarantee {extra} before narrowing the contract. "
                                   "Otherwise handle the excluded inputs or review the helper requirement.")
    return result
