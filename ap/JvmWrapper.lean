namespace AnyProof.Flow

def invokeRun (l : FillLayout) (pre code : Bytes) (xs : List Int) (lo hi : Nat) (v : Int)
    (out : List Int) : Prop :=
  match invokeGate l.mode pre lo hi with
  | none => False
  | some false => out = xs
  | some true => Run (adjustJStep code) (0,xs,l.start lo hi v,[]) out

def invokeMeaning (l : FillLayout) (op : Adjust) (g : EdgeTest) (pre code : Bytes) : Prop :=
  ∀ xs lo hi v, fillDomain l.mode xs lo hi → xs.length ≤ 2147483647 →
    fits32 v → remainingSafe op v hi lo xs →
    (∃ out, invokeRun l pre code xs lo hi v out) ∧
    (∀ out, invokeRun l pre code xs lo hi v out → changedOnly xs lo hi (fun _ => op.eval v) out) ∧
    ∀ out, ((g.calls lo hi ∧ IndexedExec (adjustBody op hi v) lo xs out) ∨
             (¬ g.calls lo hi ∧ out = xs)) ↔ invokeRun l pre code xs lo hi v out

theorem invokeAgreement (l : FillLayout) (op : Adjust) (g : EdgeTest) (pre code : Bytes)
    (branch : ∀ xs lo hi, fillDomain l.mode xs lo hi →
      (g.calls lo hi → invokeGate l.mode pre lo hi = some true) ∧
      (¬ g.calls lo hi → invokeGate l.mode pre lo hi = some false))
    (loop : JAdjustMeaning l op code) : invokeMeaning l op g pre code := by
  intro xs lo hi v dom size width safe
  obtain ⟨take,skip⟩ := branch xs lo hi dom
  by_cases active : g.calls lo hi
  · obtain ⟨run,equiv⟩ := loop xs lo hi v dom size width safe
    simpa only [invokeRun,take active,active,true_and,not_true,false_and,or_false,Total] using
      And.intro run.1 (And.intro run.2 equiv)
  · have empty : lo = hi := by
      have h : ¬ lo < hi := fun lt => active ((earlyCorrespondence lo hi dom.1 g).mpr (.inr lt))
      have ordered := dom.1
      omega
    have same : changedOnly xs lo hi (fun _ => op.eval v) xs :=
      ⟨rfl,fun j => by rw [if_neg (by omega)]⟩
    simp [invokeRun,skip active,active,same]

end AnyProof.Flow
