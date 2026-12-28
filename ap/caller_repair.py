"""Infer a compatible restriction without rewriting or closing a caller contract."""
from pathlib import Path

from . import array_call, call_bindings, caller_witness, kernel, native_fill
from .core import digest, require


def propose(parsed, rules, helper, helper_rules):
    """Translate unmet clauses simultaneously. Drop implied additions, never original rules."""
    prefix = helper[-2][:-1]
    extra = []
    for rule in helper_rules[len(prefix):]:
        if caller_witness.find(parsed, rules, helper, prefix+[rule]) is not None:
            mapped = call_bindings.translate(rule, helper[0], parsed[0])
            if mapped not in extra:
                extra.append(mapped)
    for index in reversed(range(len(extra))):
        shorter = extra[:index]+extra[index+1:]
        if len(rules)+len(shorter) > len(parsed[-2])-1+8:
            continue
        if caller_witness.find(parsed, rules+shorter, helper, helper_rules) is None:
            extra = shorter
    require(extra, "No additional caller conditions found.")
    return extra


def module(raw, lang, symbol, claim, rules, helper_rules, extra):
    """Bind the original prefix to the independently checked proposed call."""
    proposed = rules+extra
    prepared = array_call.prepare(raw, lang, symbol, claim, proposed, helper_rules)
    parts, _, target = prepared
    require(target is not None, "Expected explicit helper conditions.")
    parsed, _, _, _, _, caller, _ = parts
    fields, mode, flags, domain, _ = parsed
    ids = native_fill.source_literals(dict(fields, fn=caller), flags)[0]
    count = len(rules)-len(domain)+1
    text, names = call_bindings.module(raw, lang, symbol, claim, proposed, helper_rules, prepared)
    text += Path(__file__).with_name("CallerRepair.lean").read_text(encoding="utf8")
    text += f"""
def originalPairs : List PairClause := callerPairs.take {count}
set_option maxRecDepth 4096 in
theorem checkedCallerRepair :
    pairRules .{lang} .{mode} ⟨{ids}⟩ originalPairs = {[list(r.encode()) for r in rules]} ∧
    ∀ xs lo hi v, callDomain callerPairs xs lo hi v ↔
      callDomain originalPairs xs lo hi v ∧ callDomain helperPairs xs lo hi v := by
  refine ⟨by decide, exactCallDomain _ _ _ ?_ ?_⟩
  · intro v
    simp [originalPairs]
    all_goals omega
  · intro x v
    simp [originalPairs]
    all_goals omega
#print axioms checkedCallerRepair
#print axioms AnyProof.Flow.exactCallDomain
"""
    return text, names | {"checkedCallerRepair", "AnyProof.Flow.exactCallDomain"}


def suggestion(raw, lang, symbol, claim, rules, helper_rules, parsed, helper):
    extra = propose(parsed, rules, helper, helper_rules)
    text, names = module(raw, lang, symbol, claim, rules, helper_rules, extra)
    axioms = kernel.check_lean_module(text, names)
    return dict(append_requires=extra, check="kernel_checked", caller_check="unchecked",
                theorem_sha256=digest(text.encode()), axioms=axioms,
                scope="Under the same access conditions, these additions keep exactly the inputs "
                      "accepted by both contracts, including empty slices. The forwarded update "
                      "is proved under those conditions. External callers remain unchecked.")
