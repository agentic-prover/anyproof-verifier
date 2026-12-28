"""Nonempty-slice tests on direct forwarding edges."""
from pathlib import Path

from .core import require


def form(lang, mode, names, tokens, signature, call):
    """Match the caller's own bounds, including zero-based prefixes and full slices."""
    end = ["}"] + (["}"] if lang == "java" else [])
    head = signature + ["{"]
    if tokens == head + call + end:
        return "direct"
    lo = [names["lo"]] if mode == "interval" else ["0"]
    hi = ([names["hi"]] if mode != "whole" else
          [names["buf"], "."] + (["len", "(", ")"] if lang == "rust" else ["length"]))
    for kind, cond in (("lt", lo + ["<"] + hi), ("gt", hi + [">"] + lo)):
        if lang != "rust":
            cond = ["("] + cond + [")"]
        if tokens == head + ["if"] + cond + ["{"] + call + ["}"] + end:
            return kind
    for kind, cond in (("same", lo + ["=="] + hi), ("reverse", hi + ["=="] + lo),
                       ("ge", lo + [">="] + hi), ("le", hi + ["<="] + lo)):
        if lang != "rust":
            cond = ["("] + cond + [")"]
        test = head + ["if"] + cond
        if tokens == test + ["{", "return", ";", "}"] + call + end:
            return "early_" + kind
        if lang != "rust" and tokens == test + ["return", ";"] + call + end:
            return "bare_" + kind
    raise ValueError("Expected a positional call, a nonempty test or an early return for an empty slice.")


def edge_test(kind):
    """Only closed constructor names can enter the Lean declaration."""
    if kind in ("direct", "lt", "gt"):
        return ".regular ." + kind
    style, _, op = kind.partition("_")
    require(style in ("early", "bare") and op in ("same", "reverse", "ge", "le"),
            "Unknown empty-slice comparison.")
    return f".early .{op} {str(style == 'early').lower()}"


def prelude(chain, paths, standalone, *, early=False):
    """Reuse the binding checks without duplicating the unguarded execution semantics."""
    guard = Path(__file__).with_name("ArrayGuard.lean").read_text(encoding="utf8")
    close = "end AnyProof.Flow\n"
    if early:
        syntax = Path(__file__).with_name("ArrayEarly.lean").read_text(encoding="utf8")
        semantics = guard[guard.index("abbrev GuardCalls"):]
        syntax, execution = syntax.split("abbrev EarlyCalls", 1)
        guard = guard[:guard.index("def guardTokens")] + syntax[syntax.index("inductive EmptyCmp"):]
        if not standalone:
            guard += semantics + "namespace AnyProof.Flow\nabbrev EarlyCalls" + execution
    if standalone:
        guard = guard.split("end AnyProof.Flow", 1)[0] + close
    return (chain[:chain.index("def chainTokens")] + close +
            paths[:paths.index("def pathTokens")] +
            paths[paths.index("def pathMatches"):paths.index("def pathBody")] + close + guard)


def reach(index, target):
    """At zero length all earlier calls on this path must be unconditional."""
    require(0 <= target < index, "Unknown guarded call target.")
    return "[" + ", ".join(f"gscope{i}" for i in range(index, target, -1)) + "]"


def proof(args, index, scopes, safety):
    """Dispatch uses the guards checked against the declarations in the same theorem."""
    early = scopes[0][0].get("early")
    prefix = "e" if early else "g"
    edges = ", ".join(f"({prefix}scope{i}, req{i-1})" for i in range(index, 0, -1))
    meaning = "earlyMeaning" if early else "guardMeaning"
    proof = "guardSound _ _ _ _ _ (pairAgreement _ _ _ _ ?_) ?_ ?_"
    if early:
        proof = f"liftEarly _ _ _ _ _ ({proof})"
    unfold = "normalCalls, " if early else ""
    active = []
    for i in range(index, 0, -1):
        if scopes[i][0].get("guard", "direct") != "direct":
            break
        active.append(f"req{i-1}")
    scalar_step = "simp" if not active else """simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    simp at h ⊢
    all_goals (repeat' constructor) <;> omega"""
    return f"""{meaning} {args} req{index} [{edges}] := by
  refine ⟨by decide, by decide, by simp <;> omega,
          {proof}⟩
  · intro x v h
    simp at h ⊢
    {safety}
  · intro v h
    change ∀ d ∈ ([{", ".join(active)}] : List (List PairClause)), operandInput d v
    {scalar_step}
  · intro x v h
    simp only [{unfold}List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true]
    all_goals simp at h ⊢
    all_goals (repeat' constructor) <;> omega
"""
