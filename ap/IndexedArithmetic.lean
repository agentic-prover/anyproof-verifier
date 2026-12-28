namespace AnyProof.Flow

inductive Adjust where
  | add | sub | mul
  deriving BEq

def Adjust.selectWord (op : Adjust) (plus minus times : Nat) : Nat :=
  match op with
  | .add => plus
  | .sub => minus
  | .mul => times

def Adjust.eval (op : Adjust) (v x : Int) : Int :=
  match op with
  | .add => x + v
  | .sub => x - v
  | .mul => x * v

/- Exactly the not-yet-visited cells need the arithmetic precondition. -/
def remainingSafe (op : Adjust) (v : Int) (hi i : Nat) (xs : List Int) : Prop :=
  ∀ j, i ≤ j → j < hi → ∀ x, xs[j]? = some x → fits32 (op.eval v x)

def adjustStep (lang : ArrayLang) (op : Adjust) (v : Int) (hi : Nat) :
    Step (Nat × List Int) (List Int) := fun (i,xs) => do
  if i < hi then
    let x ← xs[i]?
    let y := op.eval v x
    if i < storeCap lang ∧ -2147483648 ≤ y ∧ y ≤ 2147483647 then
      return .inl (storeNext lang i,xs.set i (BitVec.ofInt 32 y).toInt)
    else none
  else return .inr xs

theorem adjustSimulation (lang : ArrayLang) (op : Adjust) (v : Int) (hi : Nat)
    (cap : hi ≤ storeCap lang) {s : Nat × List Int} {out : List Int}
    (run : Run (writeSweep hi (fun _ => op.eval v)) s out)
    (safe : remainingSafe op v hi s.1 s.2) : Run (adjustStep lang op v hi) s out := by
  induction run with
  | @exit s r done =>
    obtain ⟨i,xs⟩ := s
    by_cases h : i < hi
    · cases get : xs[i]? <;> simp [writeSweep,h,get] at done
    · exact .exit (by simpa [adjustStep,writeSweep,h] using done)
  | @more s t r move _ ih =>
    obtain ⟨i,xs⟩ := s
    change remainingSafe op v hi i xs at safe
    by_cases h : i < hi
    · cases get : xs[i]? with
      | none => simp [writeSweep,h,get] at move
      | some x =>
        simp [writeSweep,h,get] at move
        subst t
        have bound : i < storeCap lang := by omega
        have ok := safe i (by omega) h x get
        have exact32 : (BitVec.ofInt 32 (op.eval v x)).toInt = op.eval v x :=
          BitVec.toInt_ofInt_eq_self (by decide) ok.1 (by have := ok.2; omega)
        simp at exact32
        apply Run.more (t := (i+1,xs.set i (op.eval v x)))
        · simp [adjustStep,h,get,bound,ok.1,ok.2,storeNextExact lang i bound,exact32]
        · apply ih
          intro j lo lt y read
          change i+1 ≤ j at lo
          apply safe j (by omega) lt y
          simpa [List.getElem?_set,show i ≠ j by omega] using read
    · simp [writeSweep,h] at move

def adjustBody (op : Adjust) (hi : Nat) (v : Int) : IndexedBody Nat Int :=
  ⟨fun i _ => decide (i < hi), id, fun _ => op.eval v, Nat.succ⟩

def adjustMeaning (lang : ArrayLang) (m : FillMode) (op : Adjust) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int), fillDomain m xs lo hi →
    hi ≤ storeCap lang → fits32 v → remainingSafe op v hi lo xs →
    Total (adjustStep lang op v hi) (lo,xs) (changedOnly xs lo hi (fun _ => op.eval v)) ∧
    ∀ out, IndexedExec (adjustBody op hi v) lo xs out ↔ Run (adjustStep lang op v hi) (lo,xs) out

theorem adjustAgreement (lang : ArrayLang) (m : FillMode) (op : Adjust) : adjustMeaning lang m op := by
  intro xs lo hi v dom cap _ safe
  have sweep := sweepSound xs lo hi (fun _ => op.eval v) dom.1 dom.2.1
  obtain ⟨out,run⟩ := sweep.1
  have machine := adjustSimulation lang op v hi cap run safe
  refine ⟨⟨⟨_,machine⟩,?_⟩,?_⟩
  · intro result other
    rw [nativeUnique other machine]
    exact sweep.2 _ run
  · intro result
    have same : lowerIndexed (adjustBody op hi v) = writeSweep hi (fun _ => op.eval v) := by
      funext ⟨i,buf⟩
      simp [lowerIndexed,adjustBody,writeSweep]
    apply (indexedTranslation (adjustBody op hi v) (lo,xs) result).trans
    rw [same]
    constructor
    · exact fun other => adjustSimulation lang op v hi cap other safe
    · intro other
      rw [nativeUnique other machine]
      exact run

def adjustAccept (lang : ArrayLang) (m : FillMode) (op : Adjust) (compound : Bool)
    (owner : Bytes) (f : FillNames) (style : StoreStyle) (source symbol claim : Bytes)
    (rules : List Bytes) : Bool :=
  let w := ascii
  let sign := if op == .add then w "+" else if op == .sub then w "-" else w "*"
  let name := if op == .add then w "add" else if op == .sub then w "sub" else w "mul"
  let target := [f.buf,w "[",f.idx,w "]"]
  let assignment := if compound then [sign ++ w "="] else [w "="] ++ target ++ [sign]
  let lo := if m == .interval then f.lo else w "0"
  let hi := if m == .whole then w "len(" ++ f.buf ++ w ")" else f.hi
  let args := w ", " ++ lo ++ w ", " ++ hi ++ w ", " ++ f.val ++ w ")"
  let safe := w "fits_" ++ name ++ w "32(" ++ f.buf ++ args
  let post := f.buf ++ w " == " ++ name ++ w "_range(old(" ++ f.buf ++ w ")" ++ args
  let ids := [f.buf,f.idx] ++ fillArgs m f
  !(ids.any fun n => ["add_range","sub_range","mul_range","fits_mul32","fits_add32","fits_sub32"].any (fun k => n == w k)) &&
    storeShape lang m owner f style source symbol assignment &&
    rules == storeRules lang m f ++ [safe] && claim == post

end AnyProof.Flow
