"""Checked products for repeated addition of an immutable argument."""
import ast
from pathlib import Path
from typing import NamedTuple

import z3

from .core import require


class Formula(NamedTuple):
    program: str
    initial: str
    limit: str
    step: str
    clip: bool
    compact: bool


def spelling(names, initial, limit, step, clip):
    compact = initial == "0" and limit in names
    base = "" if compact else f"({initial}) + "
    count = f"max(({limit}), 0)" if clip else (limit if compact else f"({limit})")
    return f"result == {base}{count} * {step}"


def formula(names, start, limit, step, a, b, claim):
    initial, stop = ast.unparse(start), ast.unparse(limit)
    for clip in (False, True):
        if claim == spelling(names, initial, stop, step, clip):
            return Formula(f"⟨{a}, {b}, .{'xyz'[names.index(step)]}⟩", initial, stop, step, clip,
                           initial == "0" and stop in names)
    raise ValueError("Expected the repeated-addition formula. Omit the claim to infer it for these inputs.")


def interval(scope, amount):
    """Propose both endpoints. Lean must derive them from the actual input rules."""
    ends = []
    for sign in (1, -1):
        solver = z3.Optimize()
        solver.set(timeout=1200)
        solver.add(*scope)
        opt = solver.minimize(sign * amount)
        require(solver.check() == z3.sat and z3.is_int_value(opt.lower()), "Unknown step bounds.")
        ends.append(sign * opt.lower().as_long())
    return ends


def module(raw, lang, symbol, names, rules, claim, point, body, lean, bounds):
    from .loop import OUTCOMES, compiled, frame_text
    parts = ["Affine", "Syntax", "Bindings", "ContractText", "Bounds", "Machine32",
             "Branch", "CountedLoop", "LoopRun", "ParamLoop"]
    inventory = {"AffineVC.paramSound", "AffineVC.scaledBounds", "AffineVC.guardedSound",
                 "AffineVC.guardCorrespondence", "AffineVC.traceUnique", "checkedParam", "domainAgreement"}
    assigned = b"+=" not in raw
    source_reader = "readAssignedParam" if assigned else "readParamLoop"
    extra = ""
    bound_proof = "intro h; contradiction"
    if lang == "python":
        parts += ["LoopCode", "ParamCode"]
        decoded = compiled(raw, symbol, names).replace("readLoopCode ", "readAssignedCode readParamCode " if assigned else "readParamCode ")
        extra = f"({decoded} = some p) ∧"
    else:
        low, high = bounds
        bound_proof = f"""intro _ i pos last
      apply scaledBounds (lo := ({low} : Int)) (hi := ({high} : Int)) (i := i) (pos := pos)
      all_goals simp only [hypotheses, program, fits, value] at * <;> omega"""
    frame = claim in OUTCOMES
    if frame:
        parts.append("LoopFrame")
        inventory.update({"AffineVC.loopObservation", "AffineVC.loopFrameSound", "AffineVC.paramFrameSound"})
    root = Path(__file__).parent
    if assigned:
        parts.extend(["AssignmentTokens", "AssignedLoop", "AssignedParam"])
        if lang == "python":
            parts.append("AssignedCode")
    code = "\n".join((root / (part + ".lean")).read_text(encoding="utf8") for part in parts)
    owner, _, name = symbol.rpartition(".")
    domain = " ∧ ".join(f"({term})" for term in lean) or "True"
    params = " ".join(x if x in domain else "_" + x for x in ("x0", "x1", "x2"))
    fixed = "false" if lang == "python" else "true"
    clip, compact = str(body.clip).lower(), str(body.compact).lower()
    witness = " ".join(f"({n} : Int)" for n in point)
    terms = [list(s.encode()) for s in (body.initial, body.limit, body.step)]
    binding = f"paramClaim ns {terms} {clip} {compact} = some ({list(claim.encode())},p)"
    result = f"paramExec {fixed} {clip} x y z p"
    bridge = "apply paramSound"
    if frame:
        binding = frame_text(claim)
        result = f"paramFrame {fixed} x y z p"
        bridge = "apply paramFrameSound\n    apply paramSound"
    code += f"""
open AffineVC
def ids : Words := {[list(n.encode()) for n in names]}
def rules : Words := {[list(r.encode()) for r in rules]}
def program : ParamLoop := {body.program}
def hypotheses ({params} : Int) : Prop := {domain}
theorem domainAgreement : textRequires {fixed} ids rules = hypotheses := by rfl
set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
theorem checkedParam :
    ∃ ns p, {source_reader} .{lang} {list(owner.encode())} {list(name.encode())} {list(raw)} = some (ns,p) ∧
    {extra}
    {binding} ∧
    (∃ x y z, textRequires {fixed} ns rules x y z) ∧
    ∀ x y z, textRequires {fixed} ns rules x y z → {result} := by
  refine ⟨ids,program,rfl,{"rfl," if extra else ""}rfl,?_,?_⟩
  · have h : hypotheses {witness} := by
      unfold hypotheses
      {"simp only [fits, value] <;> decide" if lean else "trivial"}
    rw [domainAgreement]
    exact ⟨{point[0]}, {point[1]}, {point[2]}, h⟩
  · intro x0 x1 x2 h
    rw [domainAgreement] at h
    {bridge}
    case bounds =>
      {bound_proof}
    all_goals simp [hypotheses, program, branchSafe, safe, fits, value] at * <;> omega
"""
    return code + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory
