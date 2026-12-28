"""Checked prefix induction for addition of the zero-based loop index."""
import ast
from pathlib import Path
from typing import NamedTuple

import z3

from . import kernel
from .core import digest, require

FORMAT = "anyproof-lean-index-sum-v1"


class Index(NamedTuple):
    program: str
    initial: str
    limit: str
    clip: bool
    count: z3.ArithRef
    divided: bool | None = None


def spelling(names, initial, limit, clip):
    base = "" if initial == "0" else f"({initial}) + "
    count = f"max(({limit}), 0)" if clip else (limit if limit in names else f"({limit})")
    return f"result == {base}{count} * ({count} - 1) // 2"


def formula(lang, names, start, limit, a, b, count, claim, frame):
    initial, stop = ast.unparse(start), ast.unparse(limit)
    for clip in (True, False):
        if frame or claim == spelling(names, initial, stop, clip):
            return Index(f"⟨{a}, {b}⟩", initial, stop, clip, count)
    if initial == "0" and stop in names:
        product = f"{stop} * ({stop} - 1)"
        if claim == f"2 * result == {product}" or (lang != "python" and claim == f"result == {product} / 2"):
            return Index(f"⟨{a}, {b}⟩", initial, stop, False, count, claim.startswith("result"))
    raise ValueError("Expected the index sum formula. Omit the claim to infer it under these input rules.")


def module(raw, lang, symbol, names, rules, claim, point, body, lean, cap, *, overflow=None):
    from .loop import OUTCOMES, compiled, frame_text
    parts = ["Affine", "Invariant", "Syntax", "Bindings", "ContractText", "Bounds", "Machine32",
             "Branch", "CountedLoop", "IndexStep"]
    inventory = {"AnyProof.Flow.invariantSound", "AffineVC.runningSound", "AffineVC.indexSound",
                 "AffineVC.triangleNext", "AffineVC.triangleMono", "checkedIndexSum", "domainAgreement"}
    assigned = b"+=" not in raw
    extra = ""
    if lang == "python":
        parts.extend(["LoopCode", "IndexCode"])
        decoder = compiled(raw, symbol, names).replace("readLoopCode ", "readAssignedCode readIndexCode " if assigned else "readIndexCode ")
        extra = f"({decoder} = some p) ∧"
    fixed = "false" if lang == "python" else "true"
    clip = str(body.clip).lower()
    conclusion = f"indexExec {fixed} {clip} x y z p"
    prove = f"apply indexSound (cap := {cap})"
    if body.divided is not None:
        parts.append("IndexExact")
        inventory.update({"AffineVC.triangleTwice", "AffineVC.exactIndexSound"})
        binding = (f"exactIndexClaim ns {list(body.limit.encode())} {str(body.divided).lower()}"
                   f" = some ({list(claim.encode())},p)")
        conclusion = f"exactIndexExec {fixed} x y z p"
        prove = ("apply exactIndexSound (zero := rfl)\n"
                 "    · simp [hypotheses, program, fits, value] at * <;> omega\n    " + prove)
    elif claim in OUTCOMES:
        parts.extend(["LoopRun", "ParamLoop", "LoopFrame"])
        binding = frame_text(claim)
    else:
        omit = str(body.initial == "0").lower()
        binding = (f"indexClaim ns {list(body.initial.encode())} {list(body.limit.encode())} {clip} {omit}"
                   f" = some ({list(claim.encode())},p)")
    if overflow is not None:
        require(lang != "python" and type(overflow) is int and overflow > 2147483647,
                "Expected a positive overflow in a signed index loop.")
        parts.append("IndexOverflow")
        inventory.remove("checkedIndexSum")
        inventory.update({"AffineVC.indexNecessary", "AffineVC.indexOverflow", "checkedIndexFault"})
    if assigned:
        parts.extend(["AssignmentTokens", "AssignedLoop", "AssignedIndex"])
        if lang == "python":
            parts.append("AssignedCode")
    root = Path(__file__).parent
    code = "import Std\n" + "\n".join((root / f"{p}.lean").read_text(encoding="utf8").removeprefix(
        "import Std\n") for p in parts)
    owner, _, name = symbol.rpartition(".")
    domain = " ∧ ".join(f"({term})" for term in lean) or "True"
    params = " ".join(x if x in domain else "_" + x for x in ("x0", "x1", "x2"))
    witness = " ".join(f"({n} : Int)" for n in point)
    code += f"""
open AffineVC
def ids : Words := {[list(n.encode()) for n in names]}
def rules : Words := {[list(r.encode()) for r in rules]}
def program : IndexLoop := {body.program}
def hypotheses ({params} : Int) : Prop := {domain}
theorem domainAgreement : textRequires {fixed} ids rules = hypotheses := by rfl
set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
"""
    source_reader = "readAssignedIndex" if assigned else "readIndexLoop"
    reader = f"{source_reader} .{lang} {list(owner.encode())} {list(name.encode())} {list(raw)}"
    if overflow is not None:
        code += f"""theorem checkedIndexFault :
    ∃ ns p, {reader} = some (ns,p) ∧
    {binding} ∧ textRequires true ns rules {witness} ∧
    safe {witness} p.init ∧ safe {witness} p.limit ∧
    value {witness} p.init + triangle (max (value {witness} p.limit) 0) = {overflow} ∧
    indexFails p {witness} := by
  refine ⟨ids,program,rfl,rfl,?_,?_,?_,by decide,?_⟩
  · rw [domainAgreement]
    unfold hypotheses
    simp only [fits, value] <;> decide
  · simp only [program,safe,fits,value] <;> decide
  · simp only [program,safe,fits,value] <;> decide
  · apply indexOverflow <;> simp only [program,safe,fits,value] <;> decide
"""
    else:
        code += f"""theorem checkedIndexSum :
    ∃ ns p, {reader} = some (ns,p) ∧
    {extra}
    {binding} ∧
    (∃ x y z, textRequires {fixed} ns rules x y z) ∧
    ∀ x y z, textRequires {fixed} ns rules x y z → {conclusion} := by
  refine ⟨ids,program,rfl,{"rfl," if extra else ""}rfl,?_,?_⟩
  · have h : hypotheses {witness} := by
      unfold hypotheses
      {"simp only [fits, value] <;> decide" if lean else "trivial"}
    rw [domainAgreement]
    exact ⟨{point[0]}, {point[1]}, {point[2]}, h⟩
  · intro x0 x1 x2 h
    rw [domainAgreement] at h
    {prove}
    all_goals simp [hypotheses, program, branchSafe, safe, fits, value, triangle] at * <;> omega
"""
    return code + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory


def failure(raw, lang, symbol, names, rules, claim, point, body, lean, expected):
    code, inventory = module(raw, lang, symbol, names, rules, claim, point, body, lean, 0, overflow=expected)
    axioms = kernel.check_lean_module(code, inventory)
    return dict(status="proof_withheld", category="index_sum_overflow", end_to_end="not established",
                sha256=digest(raw), language=lang, symbol=symbol, claim=claim, requires=rules,
                reason="The index sum exceeds signed 32-bit range before the loop returns.",
                next_step="Review the input limit or widen the accumulator and result type.",
                scope="Closed index loop. No successful execution under checked signed 32-bit arithmetic. "
                      "This does not predict a compiler's overflow behavior.",
                counterexample=dict(inputs=dict(zip(names, point)), expected=expected),
                counterexample_check="kernel_checked",
                counterexample_proof=dict(prover="Lean 4", theorem=code, theorem_sha256=digest(code.encode()),
                                          axioms=axioms))
