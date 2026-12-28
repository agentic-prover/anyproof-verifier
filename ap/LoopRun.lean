/- Operational semantics of an exclusive upper bound. Unlike LoopTrace,
   this relation does not take a trip count. Each step tests the guard,
   updates the accumulator, then increments the counter. -/
namespace AffineVC

inductive GuardRun (fixed : Bool) (limit step : Int) : Int → Int → Int → Prop where
  | done {i acc : Int} (exit : ¬ i < limit) : GuardRun fixed limit step i acc acc
  | more {i acc r : Int} (enter : i < limit)
      (update : branchSafe fixed acc step 0 plusStep)
      (advance : branchSafe fixed i 1 0 plusStep)
      (rest : GuardRun fixed limit step (branchValue fixed i 1 0 plusStep)
        (branchValue fixed acc step 0 plusStep) r) :
      GuardRun fixed limit step i acc r

theorem traceToRun {fixed : Bool} {start step limit acc r : Int} {n : Nat}
    (trace : LoopTrace fixed start step n acc) (bound : n ≤ limit.toNat)
    (rest : GuardRun fixed limit step n acc r) : GuardRun fixed limit step 0 start r := by
  induction trace with
  | zero => exact rest
  | next prev counter advance update ih =>
    apply ih (by omega)
    apply GuardRun.more (by omega) update counter
    rw [advance]
    exact rest

theorem runToTrace {fixed : Bool} {start step limit i acc r : Int}
    (run : GuardRun fixed limit step i acc r) :
    ∀ n : Nat, i = ↑n → n ≤ limit.toNat → LoopTrace fixed start step n acc →
      LoopTrace fixed start step limit.toNat r := by
  induction run with
  | done exit =>
    intro n eq bound trace
    have h : n = limit.toNat := by omega
    rw [← h]
    exact trace
  | more enter update advance rest ih =>
    intro n eq bound trace
    subst_vars
    have inc : branchValue fixed n 1 0 plusStep = (↑(n+1) : Int) := by
      rw [branchValueAgreement advance]
      simp [plusStep, value]
    exact ih (n+1) inc (by omega) (.next trace advance inc update)

theorem guardCorrespondence {fixed : Bool} {start step limit r : Int} :
    GuardRun fixed limit step 0 start r ↔ LoopTrace fixed start step limit.toNat r := by
  constructor
  · intro run
    exact runToTrace run 0 rfl (by omega) .zero
  · intro trace
    exact traceToRun trace (by omega) (.done (by omega))

def guardedExecution (fixed : Bool) (x y z : Int) (p : CountedLoop)
    (post : Int → Prop) : Prop :=
  let limit := branchValue fixed x y z p.limit
  let start := branchValue fixed x y z p.init
  branchSafe fixed x y z p.init ∧ branchSafe fixed x y z p.limit ∧
    (∃ r, GuardRun fixed limit p.step 0 start r) ∧
    ∀ r, GuardRun fixed limit p.step 0 start r → post r

theorem guardedSound {fixed : Bool} {x y z : Int} {p : CountedLoop} {post : Int → Prop}
    (vc : loopVC fixed x y z p post) : guardedExecution fixed x y z p post := by
  obtain ⟨initial, bound, ⟨r, trace⟩, result⟩ := loopSound vc
  exact ⟨initial, bound, ⟨r, guardCorrespondence.mpr trace⟩,
    fun s run => result s (guardCorrespondence.mp run)⟩

end AffineVC
