namespace AnyProof.Flow

/- The forwarding grammar passes the same element and factor to each callee.
   Prove the product for the whole rectangle, including intervals crossing zero. -/
theorem scaleCell (a b c d : Int)
    (cornersFit : fits32 (a*c) ∧ fits32 (a*d) ∧ fits32 (b*c) ∧ fits32 (b*d))
    (x v : Int) (cell : a ≤ x ∧ x ≤ b) (factor : c ≤ v ∧ v ≤ d) :
    fits32 (x*v) := by
  obtain ⟨ac,ad,bc,bd⟩ := cornersFit
  apply betweenProducts cell.1 cell.2
  · rw [Int.mul_comm]
    exact betweenProducts factor.1 factor.2 (by rw [Int.mul_comm]; exact ac)
      (by rw [Int.mul_comm]; exact ad)
  · rw [Int.mul_comm]
    exact betweenProducts factor.1 factor.2 (by rw [Int.mul_comm]; exact bc)
      (by rw [Int.mul_comm]; exact bd)

end AnyProof.Flow
