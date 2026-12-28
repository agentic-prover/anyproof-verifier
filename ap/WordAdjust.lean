namespace AnyProof.Flow

/- Operate on the two words directly. There is no mathematical overflow
   oracle in this machine. The source proof supplies the safe domain. -/
def applyWords (op : Adjust) (x v : BitVec 32) : BitVec 32 :=
  match op with
  | .add => x + v
  | .sub => x - v
  | .mul => x * v

theorem wordAdjustment (op : Adjust) (x v : Int) :
    applyWords op (BitVec.ofInt 32 x) (BitVec.ofInt 32 v) = BitVec.ofInt 32 (op.eval v x) := by
  cases op <;> simp only [applyWords, Adjust.eval, Int.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_neg]

/- Agreement alone would also hold if both implementations reversed
   subtraction. Pin operand order to the contract's arithmetic laws. -/
theorem adjustmentLaws (cell operand : Int) :
    let run := fun op => applyWords op (BitVec.ofInt 32 cell) (BitVec.ofInt 32 operand)
    run .add = BitVec.ofInt 32 (cell + operand) ∧
    run .sub = BitVec.ofInt 32 (cell - operand) ∧
    run .mul = BitVec.ofInt 32 (cell * operand) := by
  simp only [wordAdjustment, Adjust.eval, and_self]

def wordUpdate (lang : ArrayLang) (op : Adjust) (v : Int) (hi : Nat) :
    Step (Nat × List Int) (List Int) := fun (i,xs) => do
  if i < hi then
    let x ← xs[i]?
    let result := applyWords op (BitVec.ofInt 32 x) (BitVec.ofInt 32 v)
    return .inl (storeNext lang i, xs.set i result.toInt)
  else return .inr xs

theorem wordUpdateStep {lang : ArrayLang} {op : Adjust} {v : Int} {hi : Nat}
    {s : Nat × List Int} {t : (Nat × List Int) ⊕ List Int}
    (move : adjustStep lang op v hi s = some t) : wordUpdate lang op v hi s = some t := by
  obtain ⟨i,xs⟩ := s
  by_cases h : i < hi
  · cases read : xs[i]? with
    | none => simp [adjustStep,h,read] at move
    | some x =>
      simp only [adjustStep,h,if_true,read,Option.bind_eq_bind,Option.bind_some,pure] at move
      split at move
      · simpa [wordUpdate,h,read,wordAdjustment] using move
      · contradiction
  · simpa [wordUpdate,adjustStep,h] using move

theorem runWords {lang : ArrayLang} {op : Adjust} {v : Int} {hi : Nat}
    {s : Nat × List Int} {out : List Int}
    (run : Run (adjustStep lang op v hi) s out) : Run (wordUpdate lang op v hi) s out := by
  induction run with
  | exit stop => exact .exit (wordUpdateStep stop)
  | more move _ ih => exact .more (wordUpdateStep move) ih

def wordMeaning (lang : ArrayLang) (m : FillMode) (op : Adjust) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int), fillDomain m xs lo hi →
    hi ≤ storeCap lang → fits32 v → remainingSafe op v hi lo xs →
    Total (wordUpdate lang op v hi) (lo,xs) (changedOnly xs lo hi (fun _ => op.eval v)) ∧
    ∀ out, IndexedExec (adjustBody op hi v) lo xs out ↔ Run (wordUpdate lang op v hi) (lo,xs) out

theorem wordAgreement {lang : ArrayLang} {m : FillMode} {op : Adjust}
    (checked : adjustMeaning lang m op) : wordMeaning lang m op := by
  intro xs lo hi v dom cap valid safe
  obtain ⟨⟨⟨out,run⟩,post⟩,source⟩ := checked xs lo hi v dom cap valid safe
  have machine := runWords run
  refine ⟨⟨⟨out,machine⟩,?_⟩,?_⟩
  · intro result other
    rw [nativeUnique other machine]
    exact post out run
  · intro result
    rw [source]
    constructor
    · exact runWords
    · intro other
      rw [nativeUnique other machine]
      exact run

end AnyProof.Flow
