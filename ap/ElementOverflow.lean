namespace AnyProof.Flow

/- One cell suffices for a counterexample to independent interval bounds.
   This describes the checked source model, not a prediction of runtime
   behavior on overflow or a reachability claim about an external caller. -/
def overflowPair (op : Adjust) (a b c d x v y : Int) : Prop :=
  validLimits a b c d ∧ a ≤ x ∧ x ≤ b ∧ c ≤ v ∧ v ≤ d ∧
    op.eval v x = y ∧ ¬ fits32 y

def overflowWitness (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (a b c d x v y : Int) : Prop :=
  overflowPair op a b c d x v y ∧
  fillDomain m [x] 0 1 ∧ 1 ≤ storeCap lang ∧
  (∀ j : Nat, 0 ≤ j → j < 1 → ∀ z, [x][j]? = some z → a ≤ z ∧ z ≤ b) ∧
  ¬ remainingSafe op v 1 0 [x] ∧
  adjustStep lang op v 1 (0,[x]) = none ∧
  ¬ boundedMeaning lang m op a b c d

theorem refuteBounds (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (a b c d x v y : Int) (bad : overflowPair op a b c d x v y) :
    overflowWitness lang m op a b c d x v y := by
  refine ⟨bad, ?_, ?_, ?_⟩
  · cases m <;> simp [fillDomain]
  · unfold storeCap; split <;> decide
  obtain ⟨_,xa,xb,vc,vd,eq,overflow⟩ := bad
  have cells : ∀ j : Nat, 0 ≤ j → j < 1 → ∀ z, [x][j]? = some z → a ≤ z ∧ z ≤ b := by
    intro j _ below z read
    have zero : j = 0 := by omega
    subst j
    simp at read
    subst z
    exact ⟨xa,xb⟩
  have notSafe : ¬ remainingSafe op v 1 0 [x] := by
    intro h
    exact overflow (eq ▸ h 0 (by decide) (by decide) x rfl)
  refine ⟨cells,notSafe,?_,fun h => notSafe (h [x] 0 1 v cells ⟨vc,vd⟩).1⟩
  have reject : ¬ (0 < storeCap lang ∧ -2147483648 ≤ y ∧ y ≤ 2147483647) :=
    fun h => overflow h.2
  simp [adjustStep,eq,reject]

end AnyProof.Flow
