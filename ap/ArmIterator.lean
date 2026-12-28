namespace AnyProof.Flow

/- rustc's inlined range loop uses x8 for the current index, x1 for the
   length and w9 for the cell. The original helper uses x10 for the next
   index. The branch back to instruction 2 reads the unsigned comparison. -/
def rangeWords (op : Adjust) : List Nat :=
  [0xb4000101,0xd2800008,0xb8687809,op.selectWord 0x0b020129 0x4b020129 0x1b027d29,
   0xb8287809,0x91000508,0xeb01011f,0x54ffff63,0xd65f03c0]

def rangeArm (op : Adjust) (hi : Nat) (v : Int) : Step WriteState (List Int) :=
  fun (pc,i,n,x,f,xs) => do
    let w ← (rangeWords op)[pc]?
    if w == 0xb4000101 then return .inl (if hi = 0 then pc+8 else pc+1,i,n,x,f,xs)
    if w == 0xd2800008 then return .inl (pc+1,0,n,x,f,xs)
    if w == 0xb8687809 then
      let ys ← armRmw w (← (rangeWords op)[pc+1]?) (← (rangeWords op)[pc+2]?) (reg64 (i*4)) v xs
      return .inl (pc+3,i,n,x,f,ys)
    if w == 0x91000508 then return .inl (pc+1,reg64 (i+1),n,x,f,xs)
    if w == 0xeb01011f then return .inl (pc+1,i,n,x,decide (i < hi),xs)
    if w == 0x54ffff63 then return .inl (if f then pc-5 else pc+1,i,n,x,f,xs)
    if w == 0xd65f03c0 then return .inr xs
    none

def rangeHead (hi i : Nat) (xs : List Int) (f : Bool) : WriteState :=
  (if i < hi then 2 else 8,i,0,0,f,xs)

theorem rangeLift (op : Adjust) (hi : Nat) (v : Int) {s : Nat × List Int} {out : List Int}
    (width : hi ≤ 2305843009213693951)
    (run : Run (adjustStep .rust op v hi) s out) (f : Bool) :
    Run (rangeArm op hi v) (rangeHead hi s.1 s.2 f) out := by
  induction run generalizing f with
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
      apply Run.exit
      simp [rangeHead,h,rangeArm,rangeWords]
  | @more s t r step _ ih =>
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
          have addr : reg64 (i*4) = i*4 := regExact _ (by omega)
          have inc : reg64 (i+1) = i+1 := regExact _ (by omega)
          let ys := xs.set i (BitVec.ofInt 32 (op.eval v y)).toInt
          apply Run.more (t := (5,i,0,0,f,ys))
          · simp [rangeHead,h,rangeArm,rangeWords,addr,rmw_iterator op xs i y v read,ys]
          apply Run.more (t := (6,i+1,0,0,f,ys))
          · simp [rangeArm,rangeWords,inc]
          apply Run.more (t := (7,i+1,0,0,decide (i+1 < hi),ys)) rfl
          apply Run.more _ (ih (decide (i+1 < hi)))
          simp [rangeArm,rangeWords,rangeHead,ys]
        · cases step
    · simp [adjustStep,h] at step

theorem rangeAgreement (op : Adjust) (g : EdgeTest) :
    updateMeaning op .iterator .rust ∧
    ∀ xs lo hi v, fillDomain .whole xs lo hi → hi ≤ storeCap .rust →
      hi ≤ 2305843009213693951 → fits32 v → remainingSafe op v hi lo xs →
      ∀ out, ((g.calls lo hi ∧ IndexedExec (adjustBody op hi v) lo xs out) ∨
          (¬ g.calls lo hi ∧ out = xs)) ↔
          Run (rangeArm op hi v) (writeEntry .iterator hi xs) out := by
  refine ⟨updateAgreement _ _ _ rfl,?_⟩
  intro xs lo hi v dom cap size valid safe out
  have zero : lo = 0 := dom.2.2.1
  subst lo
  obtain ⟨total,equiv⟩ := adjustAgreement .rust .whole op xs 0 hi v dom cap valid safe
  obtain ⟨y,r⟩ := total.1
  have run : Run (rangeArm op hi v) (writeEntry .iterator hi xs) y := by
    have loop := rangeLift op hi v size r false
    cases hi with
    | zero => exact .more rfl loop
    | succ n =>
      apply Run.more (t := (1,0,0,0,false,xs))
      · simp [rangeArm,rangeWords,writeEntry]
      apply Run.more _ loop
      simp [rangeArm,rangeWords,rangeHead]
  have same : Run (adjustStep .rust op v hi) (0,xs) out ↔
      Run (rangeArm op hi v) (writeEntry .iterator hi xs) out :=
    ⟨fun a => (nativeUnique a r).symm ▸ run,fun b => (nativeUnique b run).symm ▸ r⟩
  apply Iff.trans _ same
  by_cases take : g.calls 0 hi
  · simpa [take] using equiv out
  have empty : ¬ 0 < hi := fun h => take ((earlyCorrespondence 0 hi dom.1 g).mpr (.inr h))
  have stop : IndexedExec (adjustBody op hi v) 0 xs xs := .stop (by simp [adjustBody,empty])
  simp only [take,false_and,not_false_eq_true,true_and,false_or]
  exact ⟨fun eq => eq.symm ▸ (equiv xs).mp stop,fun a => nativeUnique a ((equiv xs).mp stop)⟩

end AnyProof.Flow
