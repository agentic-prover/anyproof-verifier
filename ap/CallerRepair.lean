namespace AnyProof.Flow

-- A repaired domain must retain every call that already met both contracts.
-- Separating the scalar implication covers empty slices as well.
theorem exactCallDomain (original helper proposed : List PairClause)
    (scalar : ∀ v, operandInput proposed v ↔ operandInput original v ∧ operandInput helper v)
    (cells : ∀ x v, pairInput proposed x v ↔ pairInput original x v ∧ pairInput helper x v) :
    ∀ xs lo hi v, callDomain proposed xs lo hi v ↔
      callDomain original xs lo hi v ∧ callDomain helper xs lo hi v := by
  intro xs lo hi v
  constructor
  · intro h
    have inputs := (scalar v).mp h.1
    exact ⟨⟨inputs.1, fun j l u x r => ((cells x v).mp (h.2 j l u x r)).1⟩,
           ⟨inputs.2, fun j l u x r => ((cells x v).mp (h.2 j l u x r)).2⟩⟩
  · rintro ⟨left,right⟩
    exact ⟨(scalar v).mpr ⟨left.1,right.1⟩,
           fun j l u x r => (cells x v).mpr ⟨left.2 j l u x r,right.2 j l u x r⟩⟩

end AnyProof.Flow
