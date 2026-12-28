namespace AnyProof.Flow

/- A bounded caller need only establish input ranges, never the result
   of an operation. Endpoints suffice even when either range crosses zero. -/
theorem betweenProducts {a b x v : Int} (lo : a ≤ x) (hi : x ≤ b)
    (left : fits32 (a*v)) (right : fits32 (b*v)) : fits32 (x*v) := by
  rcases Int.le_total 0 v with pos | neg
  · exact ⟨Int.le_trans left.1 (Int.mul_le_mul_of_nonneg_right lo pos),
      Int.le_trans (Int.mul_le_mul_of_nonneg_right hi pos) right.2⟩
  · exact ⟨Int.le_trans right.1 (Int.mul_le_mul_of_nonpos_right hi neg),
      Int.le_trans (Int.mul_le_mul_of_nonpos_right lo neg) left.2⟩

def corners (op : Adjust) (a b c d : Int) : Prop :=
  fits32 (op.eval c a) ∧ fits32 (op.eval d a) ∧
  fits32 (op.eval c b) ∧ fits32 (op.eval d b)

theorem rangeSafety (op : Adjust) (a b c d : Int) (safe : corners op a b c d)
    (xs : List Int) (lo hi : Nat) (v : Int)
    (elements : ∀ j, lo ≤ j → j < hi → ∀ x, xs[j]? = some x → a ≤ x ∧ x ≤ b)
    (operand : c ≤ v ∧ v ≤ d) : remainingSafe op v hi lo xs := by
  intro j lower upper x read
  have cell := elements j lower upper x read
  rcases safe with ⟨ac,ad,bc,bd⟩
  cases op with
  | add | sub => simp only [Adjust.eval,fits32] at *; omega
  | mul =>
    simp only [Adjust.eval] at *
    apply betweenProducts cell.1 cell.2
    · rw [Int.mul_comm]
      exact betweenProducts operand.1 operand.2 (by rw [Int.mul_comm]; exact ac)
        (by rw [Int.mul_comm]; exact ad)
    · rw [Int.mul_comm]
      exact betweenProducts operand.1 operand.2 (by rw [Int.mul_comm]; exact bc)
        (by rw [Int.mul_comm]; exact bd)

def validLimits (a b c d : Int) : Prop :=
  fits32 a ∧ fits32 b ∧ fits32 c ∧ fits32 d ∧ a ≤ b ∧ c ≤ d

def boundedMeaning (lang : ArrayLang) (m : FillMode) (op : Adjust) (a b c d : Int) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int),
    (∀ j, lo ≤ j → j < hi → ∀ x, xs[j]? = some x → a ≤ x ∧ x ≤ b) →
    (c ≤ v ∧ v ≤ d) →
    remainingSafe op v hi lo xs ∧
    (fillDomain m xs lo hi → hi ≤ storeCap lang →
      Total (adjustStep lang op v hi) (lo,xs) (changedOnly xs lo hi (fun _ => op.eval v)) ∧
      ∀ out, IndexedExec (adjustBody op hi v) lo xs out ↔ Run (adjustStep lang op v hi) (lo,xs) out)

theorem boundedAgreement (lang : ArrayLang) (m : FillMode) (op : Adjust) (a b c d : Int)
    (limits : validLimits a b c d) (safe : corners op a b c d) :
    boundedMeaning lang m op a b c d := by
  intro xs lo hi v elements operand
  have fits := rangeSafety op a b c d safe xs lo hi v elements operand
  refine ⟨fits,?_⟩
  intro dom cap
  exact adjustAgreement lang m op xs lo hi v dom cap
    ⟨Int.le_trans limits.2.2.1.1 operand.1, Int.le_trans operand.2 limits.2.2.2.1.2⟩ fits

def rangeDigits : Nat → Nat → Bytes
  | 0, _ => []
  | fuel+1, n =>
    (if n < 10 then [] else rangeDigits fuel (n/10)) ++ [48+n%10]

def rangeText (n : Int) : Bytes :=
  (if n < 0 then [45] else []) ++ rangeDigits 10 n.natAbs

def boundedRules (lang : ArrayLang) (m : FillMode) (f : FillNames) (a b c d : Int) : List Bytes :=
  let lo := if m == .interval then f.lo else ascii "0"
  let hi := if m == .whole then ascii "len(" ++ f.buf ++ ascii ")" else f.hi
  let bound := fun (l : Int) (term : Bytes) (r : Int) =>
    rangeText l ++ ascii " <= " ++ term ++ ascii " <= " ++ rangeText r
  if ([f.fn,f.buf,f.idx, f.lo,f.hi,f.val].contains (ascii "each")) then []
  else storeRules lang m f ++
    [bound a (ascii "each(" ++ f.buf ++ ascii ", " ++ lo ++ ascii ", " ++ hi ++ ascii ")") b,
     bound c f.val d]

end AnyProof.Flow
