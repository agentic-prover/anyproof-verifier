namespace AnyProof.Flow

/- Only the closed load, arithmetic and store triples below are permitted.
   Each scratch register is dead after the triple. The range iterators
   save the successor before reusing its register for a loaded value. -/
def guardedRmw (load alu store p : Nat) (v : Int) (xs : List Int) : Option (List Int) := do
  guard (p % 4 = 0)
  let old ← xs[p/4]?
  let operand : Nat := if load == 0xb8687809 && store == 0xb8287809 then 3
    else if load == 0xb8627809 && store == 0xb8227809 then 4
    else if load == 0xb8627808 && store == 0xb8227808 then 4
    else 0
  guard (operand != 0)
  let op ← decodeWordOp load alu store operand
  return xs.set (p/4) (applyWords op (BitVec.ofInt 32 old) (BitVec.ofInt 32 v)).toInt

def adjustGuardBody (kind : Adjust) : GuardLayout → List Nat
  | .leadingWhile => [0xb4000142,0xd2800008,0xeb08003f,0x54000100,0xb8687809,
      kind.selectWord 0x0b030129 0x4b030129 0x1b037d29,0xb8287809,0x91000508,
      0xeb08005f,0x54ffff21,0xd65f03c0]
  | .leadingFor => [0xb40001c2,0xd2800008,0xf100005f,0x1a9f07e9,0xeb01011f,0x54000142,
      0xaa0903ea,0xb8687809,kind.selectWord 0x0b030129 0x4b030129 0x1b037d29,0xb8287809,
      0x91000549,0xaa0a03e8,0xeb02015f,0x54fffee3,0xd65f03c0]
  | .intervalWhile => [0xeb03005f,0x54000162,0xeb01005f,0x9a818048,0xeb02011f,0x54000100,
      0xb8627809,kind.selectWord 0x0b040129 0x4b040129 0x1b047d29,0xb8227809,0x91000442,
      0xeb02007f,0x54ffff21,0xd65f03c0]
  | .intervalFor => [0xeb03005f,0x54000182,0x9a822448,0xeb01005f,0x54000142,0xaa0803e9,
      0xb8627808,kind.selectWord 0x0b040108 0x4b040108 0x1b047d08,0xb8227808,0x91000528,
      0xaa0903e2,0xeb03013f,0x54fffee3,0xd65f03c0]

def adjustGuardCode (kind : Adjust) (l : GuardLayout) : List Nat :=
  (adjustGuardBody kind l) ++ [0xa9bf7bfd,0x910003fd] ++
    (if l.mode == .leading then [0x90000002,0x91000042,0xaa0803e0]
     else [0x90000008,0x91000108,0xaa0203e0,0xaa0803e2]) ++ [0x94000000]

/- No step is defined at or beyond the panic entry. A run reaching it
   cannot witness Total. Instruction fetch uses the checked text prefix. -/
def adjustGuardStep (kind : Adjust) (l : GuardLayout) (len hi : Nat) (v : Int) : Step GuardState (List Int) :=
  fun (pc,i,n,t,a,b,xs) => do
    let op ← (adjustGuardBody kind l)[pc]?
    let cmp := fun (x y : Nat) => some (Sum.inl (pc+1,i,n,t,x,y,xs) : Sum GuardState (List Int))
    let jump := fun (k : Nat) => some (Sum.inl (k,i,n,t,a,b,xs) : Sum GuardState (List Int))
    if op == 0xb4000142 then return ← jump (if hi = 0 then pc+10 else pc+1)
    if op == 0xb40001c2 then return ← jump (if hi = 0 then pc+14 else pc+1)
    if op == 0xd2800008 then return .inl (pc+1,0,n,t,a,b,xs)
    if op == 0xeb08003f then return ← cmp len i
    if op == 0xeb08005f || op == 0xeb02007f then return ← cmp hi i
    if op == 0xeb03005f then return ← cmp i hi
    if op == 0xeb01011f || op == 0xeb01005f then return ← cmp i len
    if op == 0xeb02011f then return ← cmp n i
    if op == 0xeb02015f || op == 0xeb03013f then return ← cmp t hi
    if op == 0xf100005f then return ← cmp hi 0
    if op == 0x54000100 then return ← jump (if a = b then pc+8 else pc+1)
    if op == 0x54000142 then return ← jump (if a ≥ b then pc+10 else pc+1)
    if op == 0x54000162 then return ← jump (if a ≥ b then pc+11 else pc+1)
    if op == 0x54000182 then return ← jump (if a ≥ b then pc+12 else pc+1)
    if op == 0x54ffff21 then return ← jump (if a ≠ b then pc-7 else pc+1)
    if op == 0x54fffee3 then return ← jump (if a < b then pc-9 else pc+1)
    if op == 0x9a818048 then return .inl (pc+1,i,if a > b then i else len,t,a,b,xs)
    if op == 0x9a822448 then return .inl (pc+1,i,if a < b then reg64 (i+1) else i,t,a,b,xs)
    if op == 0x1a9f07e9 then return .inl (pc+1,i,if a ≠ b then 1 else 0,t,a,b,xs)
    if op == 0xaa0903ea || op == 0xaa0803e9 then return .inl (pc+1,i,n,n,a,b,xs)
    if op == 0xaa0a03e8 || op == 0xaa0903e2 then return .inl (pc+1,t,n,t,a,b,xs)
    if op == 0x91000442 then return .inl (pc+1,reg64 (i+1),n,t,a,b,xs)
    if op == 0x91000508 then return .inl (pc+1,reg64 (i+1),n,t,a,b,xs)
    if op == 0x91000549 || op == 0x91000528 then return .inl (pc+1,i,reg64 (t+1),t,a,b,xs)
    if op == 0xb8687809 || op == 0xb8627809 || op == 0xb8627808 then
      let alu ← (adjustGuardBody kind l)[pc+1]?
      let store ← (adjustGuardBody kind l)[pc+2]?
      return .inl (pc+3,i,n,t,a,b,← guardedRmw op alu store (reg64 (i*4)) v xs)
    if op == 0xd65f03c0 then return .inr xs
    none

def adjustGuardHead (len hi i t a b : Nat) (xs : List Int) : GuardLayout → GuardState
  | .leadingWhile => (if i < hi then 2 else 10,i,0,t,a,b,xs)
  | .intervalWhile => (if i < hi then 4 else 12,i,len,t,a,b,xs)
  | .leadingFor => (if i < hi then 4 else 14,i,i+1,t,a,b,xs)
  | .intervalFor => (if i < hi then 3 else 13,i,i+1,t,a,b,xs)


theorem adjust_prefix (op : Adjust) (xs : List Int) (i : Nat) (old v : Int)
    (read : xs[i]? = some old) :
    guardedRmw 0xb8687809 (op.selectWord 0x0b030129 0x4b030129 0x1b037d29) 0xb8287809
      (i*4) v xs = some (xs.set i (BitVec.ofInt 32 (op.eval v old)).toInt) := by
  cases op <;> simp [guardedRmw,guard,read,Adjust.eval,Adjust.selectWord,decodeWordOp,wordAdjustment]

theorem adjust_rangeWhile (op : Adjust) (xs : List Int) (i : Nat) (old v : Int)
    (read : xs[i]? = some old) :
    guardedRmw 0xb8627809 (op.selectWord 0x0b040129 0x4b040129 0x1b047d29) 0xb8227809
      (i*4) v xs = some (xs.set i (BitVec.ofInt 32 (op.eval v old)).toInt) := by
  cases op <;> simp [guardedRmw,guard,read,Adjust.eval,Adjust.selectWord,decodeWordOp,wordAdjustment]

theorem adjust_rangeFor (op : Adjust) (xs : List Int) (i : Nat) (old v : Int)
    (read : xs[i]? = some old) :
    guardedRmw 0xb8627808 (op.selectWord 0x0b040108 0x4b040108 0x1b047d08) 0xb8227808
      (i*4) v xs = some (xs.set i (BitVec.ofInt 32 (op.eval v old)).toInt) := by
  cases op <;> simp [guardedRmw,guard,read,Adjust.eval,Adjust.selectWord,decodeWordOp,wordAdjustment]

set_option maxHeartbeats 1500000 in
theorem adjustGuardIteration (kind : Adjust) (l : GuardLayout) (len hi i : Nat) (v : Int) (xs out : List Int)
    (go : i < hi) (old : Int) (read : xs[i]? = some old) (bound : hi ≤ len)
    (width : len ≤ 2305843009213693951)
    (tail : ∀ t a b, Run (adjustGuardStep kind l len hi v) (adjustGuardHead len hi (i+1) t a b (xs.set i (BitVec.ofInt 32 (kind.eval v old)).toInt) l) out)
    (t a b : Nat) :
    Run (adjustGuardStep kind l len hi v) (adjustGuardHead len hi i t a b xs l) out := by
  let ys := xs.set i (BitVec.ofInt 32 (kind.eval v old)).toInt
  have addr : reg64 (i*4) = i*4 := regExact _ (by omega)
  have inc : reg64 (i+1) = i+1 := regExact _ (by omega)
  have next : reg64 (i+1+1) = i+1+1 := regExact _ (by omega)
  have ne : len ≠ i := by omega
  have lt : i < len := by omega
  have cmp : hi ≠ i+1 ↔ i+1 < hi := by omega
  cases l with
  | leadingWhile =>
    simp only [adjustGuardHead,if_pos go]
    apply Run.more (t := (3,i,0,t,len,i,xs)) rfl
    apply Run.more (t := (4,i,0,t,len,i,xs))
    · change some (Sum.inl (if len = i then 11 else 4,_,_,_,_,_,_)) = _
      rw [if_neg ne]
    apply Run.more (t := (7,i,0,t,len,i,ys))
    · simp [adjustGuardStep,adjustGuardBody,addr,adjust_prefix kind xs i old v read,ys]
    apply Run.more (t := (8,i+1,0,t,len,i,ys))
    · simp [adjustGuardStep,adjustGuardBody,inc] <;> decide
    apply Run.more (t := (9,i+1,0,t,hi,i+1,ys)) rfl
    apply Run.more _ (tail t (hi) (i+1))
    simp [adjustGuardStep,adjustGuardBody,adjustGuardHead,cmp,ys]
  | intervalWhile =>
    simp only [adjustGuardHead,if_pos go]
    apply Run.more (t := (5,i,len,t,len,i,xs)) rfl
    apply Run.more (t := (6,i,len,t,len,i,xs))
    · change some (Sum.inl (if len = i then 13 else 6,_,_,_,_,_,_)) = _
      rw [if_neg ne]
    apply Run.more (t := (9,i,len,t,len,i,ys))
    · simp [adjustGuardStep,adjustGuardBody,addr,adjust_rangeWhile kind xs i old v read,ys]
    apply Run.more (t := (10,i+1,len,t,len,i,ys))
    · simp [adjustGuardStep,adjustGuardBody,inc] <;> decide
    apply Run.more (t := (11,i+1,len,t,hi,i+1,ys)) rfl
    apply Run.more _ (tail t (hi) (i+1))
    simp [adjustGuardStep,adjustGuardBody,adjustGuardHead,cmp,ys]
  | leadingFor =>
    simp only [adjustGuardHead,if_pos go]
    apply Run.more (t := (5,i,i+1,t,i,len,xs)) rfl
    apply Run.more (t := (6,i,i+1,t,i,len,xs))
    · change some (Sum.inl (if i ≥ len then 15 else 6,_,_,_,_,_,_)) = _
      rw [if_neg (Nat.not_le.mpr lt)]
    apply Run.more (t := (7,i,i+1,i+1,i,len,xs)) rfl
    apply Run.more (t := (10,i,i+1,i+1,i,len,ys))
    · simp [adjustGuardStep,adjustGuardBody,addr,adjust_prefix kind xs i old v read,ys]
    apply Run.more (t := (11,i,i+1+1,i+1,i,len,ys))
    · simp [adjustGuardStep,adjustGuardBody,next] <;> decide
    apply Run.more (t := (12,i+1,i+1+1,i+1,i,len,ys)) rfl
    apply Run.more (t := (13,i+1,i+1+1,i+1,i+1,hi,ys)) rfl
    apply Run.more _ (tail (i+1) (i+1) (hi))
    simp [adjustGuardStep,adjustGuardBody,adjustGuardHead,ys]
  | intervalFor =>
    simp only [adjustGuardHead,if_pos go]
    apply Run.more (t := (4,i,i+1,t,i,len,xs)) rfl
    apply Run.more (t := (5,i,i+1,t,i,len,xs))
    · change some (Sum.inl (if i ≥ len then 14 else 5,_,_,_,_,_,_)) = _
      rw [if_neg (Nat.not_le.mpr lt)]
    apply Run.more (t := (6,i,i+1,i+1,i,len,xs)) rfl
    apply Run.more (t := (9,i,i+1,i+1,i,len,ys))
    · simp [adjustGuardStep,adjustGuardBody,addr,adjust_rangeFor kind xs i old v read,ys]
    apply Run.more (t := (10,i,i+1+1,i+1,i,len,ys))
    · simp [adjustGuardStep,adjustGuardBody,next] <;> decide
    apply Run.more (t := (11,i+1,i+1+1,i+1,i,len,ys)) rfl
    apply Run.more (t := (12,i+1,i+1+1,i+1,i+1,hi,ys)) rfl
    apply Run.more _ (tail (i+1) (i+1) (hi))
    simp [adjustGuardStep,adjustGuardBody,adjustGuardHead,ys]

theorem adjustGuardLift (kind : Adjust) (l : GuardLayout) (len hi : Nat)
    (v : Int) {s : Nat × List Int} {out : List Int} (bound : hi ≤ len) (width : len ≤ 2305843009213693951)
    (run : Run (adjustStep .rust kind v hi) s out) (t a b : Nat) :
    Run (adjustGuardStep kind l len hi v) (adjustGuardHead len hi s.1 t a b s.2 l) out := by
  induction run generalizing t a b with
  | @exit s r done =>
    obtain ⟨i,xs⟩ := s
    by_cases h : i < hi
    · cases read : xs[i]? with
      | none => simp [adjustStep,h,read] at done
      | some y =>
        simp only [adjustStep,h,if_true,read,Option.bind_eq_bind,Option.bind_some,pure] at done
        split at done <;> cases done
    · simp [adjustStep,h] at done
      subst r
      cases l <;> apply Run.exit <;> simp [adjustGuardStep,adjustGuardBody,adjustGuardHead,h]
  | @more s u r step _ ih =>
    obtain ⟨i,xs⟩ := s
    by_cases h : i < hi
    · cases read : xs[i]? with
      | none => simp [adjustStep,h,read] at step
      | some y =>
        simp only [adjustStep,h,if_true,read,Option.bind_eq_bind,Option.bind_some,pure] at step
        split at step
        · rename_i ok
          rw [storeNextExact .rust i ok.1] at step
          cases step
          exact adjustGuardIteration kind l len hi i v xs r h y read bound width ih t a b
        · cases step
    · simp [adjustStep,h] at step

set_option maxHeartbeats 1000000 in
theorem adjustGuardBegin (kind : Adjust) (l : GuardLayout) (xs out : List Int) (lo hi : Nat) (v : Int)
    (dom : fillDomain l.mode xs lo hi)
    (width : xs.length ≤ 2305843009213693951)
    (run : Run (adjustStep .rust kind v hi) (lo,xs) out) :
    Run (adjustGuardStep kind l xs.length hi v) (guardEntry lo xs) out := by
  have loop := adjustGuardLift kind l xs.length hi v dom.2.1 width run
  have bound := dom.2.1
  by_cases h : lo < hi
  · have lt : lo < xs.length := by omega
    have nh : ¬ lo ≥ hi := by omega
    cases l with
    | leadingWhile =>
      have z : lo = 0 := dom.2.2
      subst lo
      apply Run.more (t := (1,0,0,0,0,0,xs))
      · simp [guardEntry,adjustGuardStep,adjustGuardBody,Nat.ne_of_gt h]
      apply Run.more _ (loop 0 0 0)
      simp [adjustGuardStep,adjustGuardBody,adjustGuardHead,h]
    | leadingFor =>
      have z : lo = 0 := dom.2.2
      subst lo
      apply Run.more (t := (1,0,0,0,0,0,xs))
      · simp [guardEntry,adjustGuardStep,adjustGuardBody,Nat.ne_of_gt h]
      apply Run.more (t := (2,0,0,0,0,0,xs)) rfl
      apply Run.more (t := (3,0,0,0,hi,0,xs)) rfl
      apply Run.more _ (loop 0 hi 0)
      simp [adjustGuardStep,adjustGuardBody,adjustGuardHead,h,Nat.ne_of_gt h]
    | intervalWhile =>
      apply Run.more (t := (1,lo,0,0,lo,hi,xs)) rfl
      apply Run.more (t := (2,lo,0,0,lo,hi,xs))
      · simp [adjustGuardStep,adjustGuardBody,nh]
      apply Run.more (t := (3,lo,0,0,lo,xs.length,xs)) rfl
      apply Run.more _ (loop 0 lo xs.length)
      simp [adjustGuardStep,adjustGuardBody,adjustGuardHead,h,show ¬ xs.length < lo by omega]
    | intervalFor =>
      have inc : reg64 (lo+1) = lo+1 := regExact _ (by omega)
      apply Run.more (t := (1,lo,0,0,lo,hi,xs)) rfl
      apply Run.more (t := (2,lo,0,0,lo,hi,xs))
      · simp [adjustGuardStep,adjustGuardBody,nh]
      apply Run.more _ (loop 0 lo hi)
      simp [adjustGuardStep,adjustGuardBody,adjustGuardHead,h,inc]
  · have same := nativeUnique run (Run.exit (r := xs) (by simp [adjustStep,h]))
    subst out
    cases l with
    | leadingWhile | leadingFor =>
      all_goals
        have z : lo = 0 := dom.2.2
        have e : hi = 0 := by omega
        subst lo; subst hi
        exact .more rfl (.exit rfl)
    | intervalWhile =>
      apply Run.more (t := (1,lo,0,0,lo,hi,xs)) rfl
      apply Run.more (t := (12,lo,0,0,lo,hi,xs))
      · simp [adjustGuardStep,adjustGuardBody,show hi ≤ lo by omega]
      exact .exit rfl
    | intervalFor =>
      apply Run.more (t := (1,lo,0,0,lo,hi,xs)) rfl
      apply Run.more (t := (13,lo,0,0,lo,hi,xs))
      · simp [adjustGuardStep,adjustGuardBody,show hi ≤ lo by omega]
      exact .exit rfl

theorem adjustGuardNoPanic {kind : Adjust} {l : GuardLayout} {len hi : Nat} {v : Int} {start s : GuardState}
    {out : List Int} (run : Run (adjustGuardStep kind l len hi v) start out)
    (reach : GuardReach (adjustGuardStep kind l len hi v) start s) : s.1 < (adjustGuardBody kind l).length := by
  have suffix : Run (adjustGuardStep kind l len hi v) s out := by
    induction reach with
    | here => exact run
    | advance _ step ih =>
      cases ih with
      | exit done => rw [done] at step; cases step
      | more move tail =>
        rw [move] at step
        cases Sum.inl.inj (Option.some.inj step)
        exact tail
  apply Classical.byContradiction
  intro bad
  have missing := List.getElem?_eq_none (Nat.le_of_not_gt bad)
  obtain ⟨pc,i,n,t,a,b,xs⟩ := s
  have fault : adjustGuardStep kind l len hi v (pc,i,n,t,a,b,xs) = none := by
    change (adjustGuardBody kind l)[pc]? = none at missing
    simp [adjustGuardStep,missing]
  cases suffix with
  | exit done => rw [fault] at done; cases done
  | more move _ => rw [fault] at move; cases move

def adjustGuardMeaning (kind : Adjust) (l : GuardLayout) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int), fillDomain l.mode xs lo hi →
    xs.length ≤ 2305843009213693951 → fits32 v → remainingSafe kind v hi lo xs →
    Total (adjustGuardStep kind l xs.length hi v) (guardEntry lo xs) (changedOnly xs lo hi (fun _ => kind.eval v)) ∧
    (∀ s, GuardReach (adjustGuardStep kind l xs.length hi v) (guardEntry lo xs) s → s.1 < (adjustGuardBody kind l).length) ∧
    ∀ out, IndexedExec (adjustBody kind hi v) lo xs out ↔
      Run (adjustGuardStep kind l xs.length hi v) (guardEntry lo xs) out

theorem adjustGuardAgreement (kind : Adjust) (l : GuardLayout) : adjustGuardMeaning kind l := by
  intro xs lo hi v dom width valid safe
  have cap : hi ≤ storeCap .rust := by
    have := dom.2.1
    change hi ≤ 18446744073709551615
    omega
  obtain ⟨src,equiv⟩ := adjustAgreement .rust l.mode kind xs lo hi v dom cap valid safe
  obtain ⟨out,run⟩ := src.1
  have exec := adjustGuardBegin kind l xs out lo hi v dom width run
  refine ⟨⟨⟨_,exec⟩,?_⟩,fun _ => adjustGuardNoPanic exec,?_⟩
  · intro result other
    rw [nativeUnique other exec]
    exact src.2 _ run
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
