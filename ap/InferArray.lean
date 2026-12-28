namespace AnyProof.Flow

-- x is the missing input and y is the one already bounded by the caller.
def atPair (op : Adjust) (missingCell : Bool) (x y : Int) : Int :=
  if missingCell then op.eval y x else op.eval x y

def widestInput (op : Adjust) (missingCell : Bool) (l h a b : Int) : Prop :=
  ∀ x, (a ≤ x ∧ x ≤ b) ↔
    fits32 x ∧ ∀ y, l ≤ y → y ≤ h → fits32 (atPair op missingCell x y)

theorem endpointsExact (op : Adjust) (missingCell : Bool) (l h a b : Int)
    (ordered : l ≤ h)
    (ends : ∀ x, (a ≤ x ∧ x ≤ b) ↔ fits32 x ∧
      fits32 (atPair op missingCell x l) ∧ fits32 (atPair op missingCell x h)) :
    widestInput op missingCell l h a b := by
  intro x
  rw [ends]
  constructor
  · rintro ⟨fit,left,right⟩
    refine ⟨fit, ?_⟩
    intro y low high
    cases op with
    | add | sub =>
      cases missingCell <;> simp [atPair, Adjust.eval, fits32] at left right ⊢ <;> omega
    | mul =>
      cases missingCell
      · exact betweenProducts low high left right
      · change fits32 (x*y)
        rw [Int.mul_comm]
        exact betweenProducts low high (by rw [Int.mul_comm]; exact left)
          (by rw [Int.mul_comm]; exact right)
  · rintro ⟨fit,all⟩
    exact ⟨fit, all l (Int.le_refl _) ordered, all h ordered (Int.le_refl _)⟩

end AnyProof.Flow
