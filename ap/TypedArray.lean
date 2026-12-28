namespace AnyProof.Flow

-- The type bound comes from the source model. Only the known comparison
-- appears in the caller's contract.
def typedRules (lang : ArrayLang) (m : FillMode) (f : FillNames)
    (cellKnown : Bool) (r : InputInterval) : List Bytes :=
  let lo := if m == .interval then f.lo else ascii "0"
  let hi := if m == .whole then ascii "len(" ++ f.buf ++ ascii ")" else f.hi
  let term := if cellKnown then
    ascii "each(" ++ f.buf ++ ascii ", " ++ lo ++ ascii ", " ++ hi ++ ascii ")"
    else f.val
  if [f.fn,f.buf,f.idx,f.lo,f.hi,f.val].contains (ascii "each") then []
  else storeRules lang m f ++ [r.rule term]

def typedMeaning (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (cellKnown : Bool) (r : InputInterval) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int),
    (∀ j, lo ≤ j → j < hi → ∀ x, xs[j]? = some x →
      if cellKnown then r.contains x else fits32 x) →
    (if cellKnown then fits32 v else r.contains v) →
    remainingSafe op v hi lo xs ∧
    (fillDomain m xs lo hi → hi ≤ storeCap lang →
      Total (adjustStep lang op v hi) (lo,xs) (changedOnly xs lo hi (fun _ => op.eval v)) ∧
      ∀ out, IndexedExec (adjustBody op hi v) lo xs out ↔ Run (adjustStep lang op v hi) (lo,xs) out)

theorem typedAgreement (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (cellKnown : Bool) (r : InputInterval) (a b c d : Int)
    (limits : (if cellKnown then (r.closed, (-2147483648,2147483647))
               else ((-2147483648,2147483647), r.closed)) = ((a,b),(c,d)))
    (bounded : boundedMeaning lang m op a b c d) : typedMeaning lang m op cellKnown r := by
  intro xs lo hi v cells operand
  cases cellKnown
  · simp at limits cells operand
    obtain ⟨⟨rfl,rfl⟩, known⟩ := limits
    exact bounded xs lo hi v cells ((r.normalize _ _ known v).mp operand)
  · simp at limits cells operand
    obtain ⟨known,rfl,rfl⟩ := limits
    exact bounded xs lo hi v (fun j l h x read =>
      (r.normalize _ _ known x).mp (cells j l h x read)) operand

end AnyProof.Flow
