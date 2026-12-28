"""Suggest the widest missing signed input interval without changing caller intent."""
from pathlib import Path

from . import kernel, native_fill
from .core import digest, require

MIN, MAX = -(2**31), 2**31-1


def widest(op, missing_cell, low, high):
    """Intersect the exact preimages of the result bounds at both known endpoints."""
    a, b = MIN, MAX
    for y in (low, high):
        slope, offset = {"add": (1, y), "sub": (1, -y) if missing_cell else (-1, y),
                         "mul": (y, 0)}[op]
        if slope == 0:
            continue
        lower, upper = MIN-offset, MAX-offset
        if slope < 0:
            lower, upper, slope = -upper, -lower, -slope
        a = max(a, -((-lower)//slope))
        b = min(b, upper//slope)
    require(a <= b, "No signed value works for every permitted input.")
    return a, b


def proposal(parsed, rules):
    groups = native_fill.input_groups(parsed, rules)
    term = groups.missing
    require(term, "Expected bounds on exactly one input.")
    missing_cell = not groups.entries[0][0]
    known = groups.operands if missing_cell else groups.cells
    a, b = widest(parsed[0]["adjust"], missing_cell, *known)
    extra = f"{a} <= {term} <= {b}"
    suggested = rules + [extra]
    native_fill.element_bounds(parsed, suggested)
    return suggested, missing_cell


def module(raw, lang, symbol, parsed, suggested, missing_cell):
    """Tie the maximality statement to the same source proof and ordered intervals."""
    fields, mode, _, _, claim = parsed
    op = fields["adjust"]
    text, inventory = native_fill.module(raw, lang, symbol, claim, suggested, parsed)
    bounds = native_fill.element_bounds(parsed, suggested)
    limits = " ".join(f"({n})" for n in bounds)
    ordered = bounds[2:]+bounds[:2] if missing_cell else bounds
    args = " ".join(f"({n})" for n in ordered)
    text += Path(__file__).with_name("InferArray.lean").read_text(encoding="utf8")
    text += f"""
theorem checkedWidest :
    boundedMeaning .{lang} .{mode} .{op} {limits} ∧
    widestInput .{op} {str(missing_cell).lower()} {args} := by
  refine ⟨checkedDomain.2, endpointsExact _ _ _ _ _ _ (by decide) ?_⟩
  intro x
  simp [atPair, Adjust.eval, fits32]
  all_goals omega
#print axioms AnyProof.Flow.endpointsExact
#print axioms checkedWidest
"""
    return text, inventory | {"AnyProof.Flow.endpointsExact", "checkedWidest"}


def report(raw, lang, symbol, parsed, rules, pair):
    suggested, missing_cell = pair
    require(suggested[:-1] == rules and ("each(" in suggested[-1]) == missing_cell,
            "The proposed range must extend the original input rules.")
    text, inventory = module(raw, lang, symbol, parsed, suggested, missing_cell)
    axioms = kernel.check_lean_module(text, inventory)
    extra = suggested[-1]
    return dict(status="proof_withheld", end_to_end="not established", category="missing_array_range", language=lang,
                symbol=symbol, claim=parsed[-1], sha256=digest(raw), requires=rules,
                proposed_requires=suggested, inferred_requirement=extra,
                reason="The current contract does not establish the missing input range.",
                next_step=f"Check that callers guarantee {extra} before adding this requirement.",
                scope=native_fill.SCOPE[lang] + "Widest signed 32-bit range safe for every independent "
                      "value in the supplied interval on a nonempty slice. The modeled update is proved "
                      "only under the proposed rules. Caller guarantees remain unchecked.",
                range_proof=dict(status="kernel_checked", prover="Lean 4", theorem=text,
                                 theorem_sha256=digest(text.encode()), axioms=axioms))


def reconstruct(raw, lang, symbol, claim, rules, replay):
    """Rebuild a conditional range proof from independently supplied partial rules."""
    from .negative_replay import same

    require(lang in native_fill.SCOPE and replay.get("category") == "missing_array_range"
            and replay.get("status") == "proof_withheld" and replay.get("end_to_end") == "not established"
            and replay.get("language") == lang and replay.get("symbol") == symbol
            and replay.get("claim") == claim and replay.get("sha256") == digest(raw)
            and same(replay.get("requires"), rules), "Changed source, intent or proposal status.")
    parsed = native_fill.inspect_fill(raw, lang, symbol)
    require(parsed[-1] == claim, "The array update claim changed.")
    pair = proposal(parsed, rules)
    require(same(replay.get("proposed_requires"), pair[0]) and replay.get("inferred_requirement") == pair[0][-1],
            "Changed proposed input range.")
    proof = replay.get("range_proof")
    require(isinstance(proof, dict), "Missing range evidence.")
    fresh = report(raw, lang, symbol, parsed, rules, pair)
    expected = fresh.copy()
    if "theorem" not in proof:
        expected["range_proof"] = {k: v for k, v in fresh["range_proof"].items() if k != "theorem"}
    presentation = {"path", "review_intent", "theorem_omitted", "replay", "reason", "next_step"}
    require(same({k: v for k, v in replay.items() if k not in presentation},
                 {k: v for k, v in expected.items() if k not in presentation}),
            "Changed range evidence, scope or unexpected proof fields.")
    return fresh
