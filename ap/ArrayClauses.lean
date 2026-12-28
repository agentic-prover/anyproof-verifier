namespace AnyProof.Flow

-- True selects the original cells. False selects the scalar operand.
abbrev ArrayClauses := List (Bool × SignedRange)

def clauseBounds (cell : Bool) : ArrayClauses → Int × Int
  | [] => (-2147483648,2147483647)
  | (side,r) :: rest =>
    let tail := clauseBounds cell rest
    if side = cell then (max r.bounds.1 tail.1, min r.bounds.2 tail.2) else tail

def clauseInput (cell : Bool) (cs : ArrayClauses) (x : Int) : Prop :=
  fits32 x ∧ ∀ p ∈ cs, p.1 = cell → p.2.holds x

theorem clauseBoundsExact (cell : Bool) (cs : ArrayClauses) (x : Int) :
    clauseInput cell cs x ↔ (clauseBounds cell cs).1 ≤ x ∧ x ≤ (clauseBounds cell cs).2 := by
  induction cs with
  | nil => simp [clauseInput, fits32, clauseBounds]
  | cons pair rest ih =>
    obtain ⟨side,r⟩ := pair
    by_cases same : side = cell
    · have parts : clauseInput cell ((side,r) :: rest) x ↔
          (fits32 x ∧ r.holds x) ∧ clauseInput cell rest x := by
        simp [clauseInput, same]
        exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩, fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
      rw [parts, ih, r.boundsExact]
      simp [clauseBounds, same]
      omega
    · simpa [clauseInput, clauseBounds, same] using ih

theorem clausesNormalize (cell : Bool) (cs : ArrayClauses) (a b : Int)
    (limits : clauseBounds cell cs = (a,b)) :
    ∀ x, clauseInput cell cs x ↔ a ≤ x ∧ x ≤ b := by
  intro x
  rw [clauseBoundsExact, limits]

def clauseRules (lang : ArrayLang) (m : FillMode) (f : FillNames) (cs : ArrayClauses) : List Bytes :=
  let lo := if m == .interval then f.lo else ascii "0"
  let hi := if m == .whole then ascii "len(" ++ f.buf ++ ascii ")" else f.hi
  let cells := ascii "each(" ++ f.buf ++ ascii ", " ++ lo ++ ascii ", " ++ hi ++ ascii ")"
  if [f.fn,f.buf,f.idx,f.lo,f.hi,f.val].contains (ascii "each") then []
  else storeRules lang m f ++ cs.map (fun p => p.2.rule (if p.1 then cells else f.val))

def exactClauses (lang : ArrayLang) (m : FillMode) (f : FillNames) (cs : ArrayClauses)
    (a b c d : Int) (rules : List Bytes) : Prop :=
  clauseRules lang m f cs = rules ∧
  (∀ x, clauseInput true cs x ↔ a ≤ x ∧ x ≤ b) ∧
  (∀ v, clauseInput false cs v ↔ c ≤ v ∧ v ≤ d)

end AnyProof.Flow
