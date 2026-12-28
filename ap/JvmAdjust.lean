namespace AnyProof.Flow
open Cell

/- The stack has only category-one values. iaload can fault. JVM int
   arithmetic wraps independently of the source no-overflow premise. -/
def adjustJStep (code : Bytes) : Step FillVM (List Int) :=
  fun (pc,xs,locals,s) => do
    let ins ← code[pc]?
    let next := fun (st : List Cell) =>
      some (Sum.inl (pc+1,xs,locals,st) : Sum FillVM (List Int))
    match ins,s with
    | 92,a::b::tail => next (a::b::a::b::tail)
    | 46,idx i::array::tail => next (val (← xs[i]?)::tail)
    | 96,val y::val x::tail => next (val (applyWords .add (BitVec.ofInt 32 x) (BitVec.ofInt 32 y)).toInt::tail)
    | 104,val y::val x::tail => next (val (applyWords .mul (BitVec.ofInt 32 x) (BitVec.ofInt 32 y)).toInt::tail)
    | 100,val y::val x::tail => next (val (applyWords .sub (BitVec.ofInt 32 x) (BitVec.ofInt 32 y)).toInt::tail)
    | _,_ => fillJStep code (pc,xs,locals,s)

def extraBytes (l : FillLayout) (aug : Bool) : Nat :=
  if aug then 3 else if l == .interval then 5 else 4

/- The concrete proof must discharge all three control-flow obligations
   for the same code bytes returned by the class reader. -/
structure JAdjustBlocks (l : FillLayout) (op : Adjust) (code : Bytes) : Prop where
  enter : ∀ (lo hi : Nat) (v : Int) (xs out : List Int), fillDomain l.mode xs lo hi →
    Run (adjustJStep code) (l.loop lo hi lo v xs) out →
    Run (adjustJStep code) (0,xs,l.start lo hi v,[]) out
  finish : ∀ (lo hi i : Nat) (v : Int) (xs : List Int),
    (l = .live → xs.length = hi) → ¬ i < hi →
    Run (adjustJStep code) (l.loop lo hi i v xs) xs
  iterate : ∀ (lo hi i : Nat) (v : Int) (xs out : List Int) (x : Int),
    (l = .live → xs.length = hi) → i < hi → i < 2147483647 → i < xs.length →
    xs[i]? = some x →
    Run (adjustJStep code)
      (l.loop lo hi (i+1) v (xs.set i (BitVec.ofInt 32 (op.eval v x)).toInt)) out →
    Run (adjustJStep code) (l.loop lo hi i v xs) out

theorem adjustJLift {l : FillLayout} {op : Adjust} {code : Bytes}
    (blocks : JAdjustBlocks l op code) (lo hi : Nat) (v : Int)
    {s : Nat × List Int} {out : List Int} (len : l = .live → s.2.length = hi)
    (run : Run (adjustStep .java op v hi) s out) :
    Run (adjustJStep code) (l.loop lo hi s.1 v s.2) out := by
  induction run with
  | @exit s r done =>
    obtain ⟨i,xs⟩ := s
    by_cases h : i < hi
    · cases read : xs[i]? with
      | none => simp [adjustStep,h,read] at done
      | some x =>
        simp only [adjustStep,h,if_true,read,Option.bind_eq_bind,Option.bind_some,pure] at done
        split at done <;> cases done
    · simp [adjustStep,h] at done
      subst r
      exact blocks.finish lo hi i v xs len h
  | @more s t r step _ ih =>
    obtain ⟨i,xs⟩ := s
    by_cases h : i < hi
    · by_cases good : i < xs.length
      · have read := List.getElem?_eq_getElem good
        simp only [adjustStep,h,if_true,read,Option.bind_eq_bind,Option.bind_some,pure] at step
        split at step
        · rename_i ok
          have limit : i < storeCap .java := ok.1
          rw [storeNextExact .java i limit] at step
          cases step
          exact blocks.iterate lo hi i v xs r xs[i] len h limit good read
            (ih (by intro e; simpa using len e))
        · cases step
      · simp [adjustStep,h,List.getElem?_eq_none (by omega : xs.length ≤ i)] at step
    · simp [adjustStep,h] at step

def JAdjustMeaning (l : FillLayout) (op : Adjust) (code : Bytes) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int), fillDomain l.mode xs lo hi →
    xs.length ≤ 2147483647 → fits32 v → remainingSafe op v hi lo xs →
    Total (adjustJStep code) (0,xs,l.start lo hi v,[]) (changedOnly xs lo hi (fun _ => op.eval v)) ∧
    ∀ out, IndexedExec (adjustBody op hi v) lo xs out ↔
      Run (adjustJStep code) (0,xs,l.start lo hi v,[]) out

theorem adjustJAgreement {l : FillLayout} {op : Adjust} {code : Bytes}
    (blocks : JAdjustBlocks l op code) : JAdjustMeaning l op code := by
  intro xs lo hi v dom size valid safe
  obtain ⟨source,equiv⟩ := adjustAgreement .java l.mode op xs lo hi v dom
    (Nat.le_trans dom.2.1 size) valid safe
  obtain ⟨out,run⟩ := source.1
  have exec := blocks.enter lo hi v xs out dom (adjustJLift blocks lo hi v (s := (lo,xs))
    (by intro e; subst l; exact dom.2.2.2.symm) run)
  refine ⟨⟨⟨_,exec⟩,?_⟩,?_⟩
  · intro result other
    rw [nativeUnique other exec]
    exact source.2 _ run
  · intro result
    rw [equiv]
    constructor
    · intro other
      rw [nativeUnique other run]
      exact exec
    · intro other
      rw [nativeUnique other exec]
      exact run
end AnyProof.Flow
