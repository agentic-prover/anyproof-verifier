/- Even when the prefix bound cannot be proved, every completed safe run
   must have the mathematical result. An out-of-range result excludes one. -/
namespace AffineVC
open AnyProof.Flow

theorem indexNecessary {n base : Int} {s : Int × Int × Unit × List Unit}
    {out : Int × Unit × List Unit} (run : Run (runningStep true n id) s out)
    (lo : 0 ≤ s.1) (hi : s.1 ≤ max n 0) (eq : s.2.1 = base + triangle s.1)
    (ok : fits s.2.1) : fits (base + triangle (max n 0)) := by
  induction run with
  | @exit s _ stop =>
    rcases s with ⟨i,a,h,es⟩
    simp only at lo hi eq ok
    have exit : ¬ i < n := by
      intro enter
      simp only [runningStep,if_pos enter] at stop
      split at stop <;> cases stop
    have last : i = max n 0 := by omega
    rwa [← last, ← eq]
  | @more s t r move _ ih =>
    rcases s with ⟨i,a,h,es⟩
    simp only at lo hi eq ok
    simp only [runningStep] at move
    split at move
    next enter =>
      split at move
      next safeStep =>
        have add := safeStep.1
        have inc := safeStep.2
        rw [branchValueAgreement add,branchValueAgreement inc] at move
        cases move
        apply ih
        · change 0 ≤ i + 1
          omega
        · change i + 1 ≤ max n 0
          omega
        · change a + i = base + triangle (i+1)
          rw [triangleNext,eq,Int.add_assoc]
        · exact safeFits _ _ _ _ (add rfl)
      next => cases move
    next => cases move

def indexFails (p : IndexLoop) (x y z : Int) : Prop :=
  ¬ ∃ out : Int × Unit × List Unit, Run (runningStep true (branchValue true x y z p.limit) id)
      (0,branchValue true x y z p.init,(),[]) out

theorem indexOverflow {p : IndexLoop} {x y z : Int}
    (start : safe x y z p.init) (limit : safe x y z p.limit)
    (bad : ¬ fits (value x y z p.init + triangle (max (value x y z p.limit) 0))) :
    indexFails p x y z := by
  rintro ⟨out,run⟩
  rw [branchValueAgreement (e := p.init) (fun _ => start),
      branchValueAgreement (e := p.limit) (fun _ => limit)] at run
  apply bad
  apply indexNecessary run
  · exact Int.le_refl 0
  · change 0 ≤ max (value x y z p.limit) 0
    omega
  · simp [triangle]
  · exact safeFits _ _ _ _ start

end AffineVC
