"""Positional names for forwarded arrays. Lean checks the two original scopes."""
from pathlib import Path
import re

from . import native_fill
from .core import require
from .native_names import check_names

ROLES = ("buf", "lo", "hi", "val")
RESERVED = {"each", "and", "old", "len", "writable", "result", "i32", "usize", "fill_range",
            "add_range", "sub_range", "mul_range", "fits_add32", "fits_sub32", "fits_mul32"}


def translate(text, source, destination):
    """Simultaneous substitution on full identifiers, including crossed names."""
    names = {source[k]: destination[k] for k in ROLES if k in source}
    return re.sub(r"[a-zA-Z_][a-zA-Z_0-9]*", lambda m: names.get(m[0], m[0]), text)


def bind(lang, parsed, caller, signature, tokens):
    f, mode, flags, rules, claim = parsed
    require(len(tokens) > len(signature), "Missing array call.")
    fields = dict(f, fn=caller)
    for template, token in zip(signature, tokens):
        if template.startswith("@") and template != "@fn":
            require(re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", token) and "__" not in token,
                    "Expected a simple parameter name.")
            fields[template[1:]] = token
    params = [fields[k] for k in ROLES if k in fields]
    require(len(set(params)) == len(params) and f["fn"] not in params,
            "Ambiguous parameter or shadowed array helper.")
    check_names(lang, caller, params)
    if all(fields[k] == f[k] for k in ROLES if k in f):
        return parsed
    require(not RESERVED.intersection(params) and not RESERVED.intersection(f[k] for k in ROLES if k in f),
            "An array parameter collides with a contract keyword.")
    return (fields, mode, flags, [translate(r, f, fields) for r in rules], translate(claim, f, fields))


def prelude(op=None):
    """Include only the interval syntax used by the pointwise implication."""
    def section(name, start=None, end=None):
        text = Path(__file__).with_name(name+".lean").read_text(encoding="utf8")
        return text[text.index(start) if start else 0:text.index(end) if end else None]

    close = "end AnyProof.Flow"
    bindings = section("CallBindings")
    if op != "mul":
        # Existing linear receipts bind the pre-multiplication grammar byte for byte.
        bindings = bindings.replace('if op == .mul then w "mul" else ', '').replace(' || op == .mul', '')
    return "\n".join([native_fill.source_prelude(), section("IndexedArithmetic"),
                      "namespace AnyProof.Flow", section("ElementDomain", "def rangeDigits", "def boundedRules"),
                      section("IntervalRules", "inductive InputInterval", "def InputInterval.closed"),
                      section("IntervalRules", "def intervalNumber", "def intervalRules"), close,
                      section("HalfBounds", end="def signedInput"), close,
                      section("RelatedInputs", end="theorem pairFailure"), close,
                      section("ArrayCall"), bindings])


def call_source(fields, raw, before):
    """Count back from the end so removing a checked Java prefix cannot move the call."""
    prefix, source = native_fill.java_owner(fields, raw)
    if not prefix:
        return "", str(len(before)), source
    prefix += f"def callBody : Bytes := {source}\n"
    return prefix, f"(callBody.length - {len(raw)-len(before)})", "callBody"


def arithmetic(parsed, rules):
    """Keep existing linear certificates stable. Check every product corner in Lean."""
    if parsed[0]["adjust"] != "mul":
        return "", "all_goals omega", set()
    groups = native_fill.input_groups(parsed, rules)
    limits = " ".join(f"({x})" for x in (*groups.cells, *groups.operands))
    root = Path(__file__).parent
    source = (root / "ElementDomain.lean").read_text(encoding="utf8")
    source = source[:source.index("def corners")] + "end AnyProof.Flow\n" + (root / "ScaleCall.lean").read_text(encoding="utf8")
    tactic = f"exact scaleCell {limits} (by unfold fits32; decide) x v (by omega) (by omega)"
    return source, tactic, {"AnyProof.Flow.scaleCell", "AnyProof.Flow.betweenProducts"}


def additional_bounds(parsed, rules):
    """Suggest a missing factor or element range only if the user supplied the other one."""
    from . import array_inference, pair_repair
    if parsed[0]["adjust"] == "mul":
        suggested, _ = array_inference.proposal(parsed, rules)
        require(len(suggested) <= len(parsed[-2])+7, "Too many forwarded comparisons.")
        return suggested[len(rules):]
    return pair_repair.propose(parsed, rules)[0]


def module(raw, lang, symbol, claim, rules, helper_rules, prepared):
    parts, problem, target = prepared
    parsed, body, helper, before, _, caller, exported = parts
    f, mode, flags, domain, _ = native_fill.inspect_fill(body, lang, helper)
    ids, style, owner = native_fill.source_literals(f, flags)
    caller_ids = native_fill.source_literals(dict(parsed[0], fn=caller), flags)[0]
    args = f".{lang} .{mode} .{f['adjust']}"
    terms = target.clauses if target else []
    bound = helper_rules if target else domain[:-1]
    x, v = problem.witness
    prefix, cut, source = call_source(f, raw, before)
    extra, safety, more = arithmetic(parsed, rules)
    text = prelude(f["adjust"])+prefix+extra+f"""
open AnyProof.Flow
def callerPairs : List PairClause := [{', '.join(problem.clauses)}]
def helperPairs : List PairClause := [{', '.join(terms)}]
attribute [local simp] callerPairs helperPairs pairInput PairClause.holds PairExpr.eval PairAtom.eval
  SignedRange.holds InputInterval.contains SignedCmp.test Adjust.eval fits32 operandInput operandOnly
set_option maxRecDepth 4096 in
theorem checkedBoundCall :
    boundCall {args} {str(f['compound']).lower()} {owner} ⟨{ids}⟩ ⟨{caller_ids}⟩ ⟨{style}⟩
      {cut} {str(exported).lower()} {source} {list(symbol.encode())} {list(claim.encode())}
      {[list(r.encode()) for r in domain]} = true ∧
    pairRules .{lang} .{mode} ⟨{caller_ids}⟩ callerPairs = {[list(r.encode()) for r in rules]} ∧
    pairRules .{lang} .{mode} ⟨{ids}⟩ helperPairs = {[list(r.encode()) for r in bound]} ∧
    pairInput callerPairs ({x}) ({v}) ∧ forwardingMeaning {args} callerPairs helperPairs := by
  refine ⟨by decide, by decide, by decide, by simp <;> omega,
          forwardSound _ _ _ _ _ (pairAgreement _ _ _ _ ?_) ?_ ?_⟩
  · intro x v h
    simp at h ⊢
    {safety}
  · intro v h
    simp at h ⊢
    all_goals omega
  · intro x v h
    simp at h ⊢
    all_goals omega
"""
    names = more | {"checkedBoundCall", "AnyProof.Flow.forwardSound", "AnyProof.Flow.pairAgreement",
             "AnyProof.Flow.adjustAgreement", "AnyProof.Flow.indexedTranslation"}
    return text+"".join(f"#print axioms {n}\n" for n in sorted(names)), names
