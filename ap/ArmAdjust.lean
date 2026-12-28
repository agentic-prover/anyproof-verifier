namespace AnyProof.Flow

def updateWords (op : Adjust) : WriteLayout → List Nat
  | .interval => [0x6b02003f,0x5400012a,0x93407c49,0x8b21c808,0xcb21c129,
      0xb940010a,op.selectWord 0x0b03014a 0x4b03014a 0x1b037d4a,0xb800450a,
      0xf1000529,0x54ffff81,0xd65f03c0]
  | .leading => [0x7100043f,0x540000eb,0x2a0103e8,0xb9400009,
      op.selectWord 0x0b020129 0x4b020129 0x1b027d29,0xb8004409,0xf1000508,0x54ffff81,0xd65f03c0]
  | .slice => [0xb40000c1,0xb9400008,op.selectWord 0x0b020108 0x4b020108 0x1b027d08,
      0xb8004408,0xf1000421,0x54ffff81,0xd65f03c0]
  | .iterator => [0xb4000181,0xd2800008,0xf100003f,0x1a9f07e9,0xaa0903ea,
      0xb8687809,op.selectWord 0x0b020129 0x4b020129 0x1b027d29,0xb8287809,
      0xaa0a03e8,0x91000549,0xeb01015f,0x54ffff23,0xd65f03c0]

/- Straight-line LDR, ADD/SUB/MUL W, STR. The scratch W register is dead at
   block exit. Each permitted triple uses the same address and register.
   Only the low 32 bits reach memory, independently of source bounds. -/
def armRmw (load alu store p : Nat) (v : Int) (xs : List Int) : Option (List Int) := do
  guard (p % 4 = 0)
  let x ← xs[p / 4]?
  let operand : Nat := if load == 0xb940010a && store == 0xb800450a then 3
    else if load == 0xb9400009 && store == 0xb8004409 then 2
    else if load == 0xb9400008 && store == 0xb8004408 then 2
    else if load == 0xb8687809 && store == 0xb8287809 then 2
    else 0
  guard (operand != 0)
  let op ← decodeWordOp load alu store operand
  return xs.set (p/4) (applyWords op (BitVec.ofInt 32 x) (BitVec.ofInt 32 v)).toInt

/- PC counts instruction words. In the indexed Rust loop x10 retains the
   next index while W9 is scratch, so both subsequent moves read x10. -/
def updateArm (kind : Adjust) (l : WriteLayout) (lo hi : Nat) (v : Int) : Step WriteState (List Int) :=
  fun (pc,p,n,x,f,xs) => do
    let op ← (updateWords kind l)[pc]?
    if op == 0x6b02003f then return .inl (pc+1,p,n,x,decide (armWiden lo ≥ armWiden hi),xs)
    if op == 0x5400012a then return .inl (if f then pc+9 else pc+1,p,n,x,f,xs)
    if op == 0x93407c49 then return .inl (pc+1,p,(armWiden hi).toNat,x,f,xs)
    if op == 0x8b21c808 then return .inl (pc+1,reg64 ((armWiden lo).toNat*4),n,x,f,xs)
    if op == 0xcb21c129 then return .inl (pc+1,p,armMinus n (armWiden lo).toNat,x,f,xs)
    if op == 0x7100043f then return .inl (pc+1,p,n,x,decide (armWiden hi < 1),xs)
    if op == 0x540000eb then return .inl (if f then pc+7 else pc+1,p,n,x,f,xs)
    if op == 0x2a0103e8 then return .inl (pc+1,p,(BitVec.ofNat 32 hi).toNat,x,f,xs)
    if op == 0xb40000c1 then return .inl (if n = 0 then pc+6 else pc+1,p,n,x,f,xs)
    if op == 0xb940010a || op == 0xb9400009 || op == 0xb9400008 || op == 0xb8687809 then
      let indexed := op == 0xb8687809
      let addr := if indexed then reg64 (p*4) else p
      let buf ← armRmw op (← (updateWords kind l)[pc+1]?) (← (updateWords kind l)[pc+2]?) addr v xs
      return .inl (pc+3,if indexed then p else reg64 (p+4),n,x,f,buf)
    if op == 0xf1000529 || op == 0xf1000508 || op == 0xf1000421 then
      let k := armMinus n 1
      return .inl (pc+1,p,k,x,decide (k ≠ 0),xs)
    if op == 0x54ffff81 then return .inl (if f then pc-4 else pc+1,p,n,x,f,xs)
    if op == 0xb4000181 then return .inl (if hi = 0 then pc+12 else pc+1,p,n,x,f,xs)
    if op == 0xd2800008 then return .inl (pc+1,0,n,x,f,xs)
    if op == 0xf100003f then return .inl (pc+1,p,n,x,decide (hi ≠ 0),xs)
    if op == 0x1a9f07e9 then return .inl (pc+1,p,if f then 1 else 0,x,f,xs)
    if op == 0xaa0903ea then return .inl (pc+1,p,n,n,f,xs)
    if op == 0xaa0a03e8 then return .inl (pc+1,x,n,x,f,xs)
    if op == 0x91000549 then return .inl (pc+1,p,reg64 (x+1),x,f,xs)
    if op == 0xeb01015f then return .inl (pc+1,p,n,x,decide (x < hi),xs)
    if op == 0x54ffff23 then return .inl (if f then pc-7 else pc+1,p,n,x,f,xs)
    if op == 0xd65f03c0 then return .inr xs
    none

def updateHead (hi i : Nat) (xs : List Int) (x : Nat) (f : Bool) : WriteLayout → WriteState
  | .interval => (if i < hi then 5 else 10,i*4,hi-i,x,f,xs)
  | .leading => (if i < hi then 3 else 8,i*4,hi-i,x,f,xs)
  | .slice => (if i < hi then 1 else 6,i*4,hi-i,x,f,xs)
  | .iterator => (if i < hi then 4 else 12,i,i+1,x,f,xs)

theorem rmw_iterator (op : Adjust) (xs : List Int) (i : Nat) (old v : Int)
    (read : xs[i]? = some old) :
    armRmw 0xb8687809 (op.selectWord 0x0b020129 0x4b020129 0x1b027d29) 0xb8287809
      (i*4) v xs = some (xs.set i (BitVec.ofInt 32 (op.eval v old)).toInt) := by
  cases op <;> simp [armRmw,guard,read,Adjust.eval,Adjust.selectWord,decodeWordOp,wordAdjustment]

theorem rmw_interval (op : Adjust) (xs : List Int) (i : Nat) (old v : Int)
    (read : xs[i]? = some old) :
    armRmw 0xb940010a (op.selectWord 0x0b03014a 0x4b03014a 0x1b037d4a) 0xb800450a
      (i*4) v xs = some (xs.set i (BitVec.ofInt 32 (op.eval v old)).toInt) := by
  cases op <;> simp [armRmw,guard,read,Adjust.eval,Adjust.selectWord,decodeWordOp,wordAdjustment]

theorem rmw_leading (op : Adjust) (xs : List Int) (i : Nat) (old v : Int)
    (read : xs[i]? = some old) :
    armRmw 0xb9400009 (op.selectWord 0x0b020129 0x4b020129 0x1b027d29) 0xb8004409
      (i*4) v xs = some (xs.set i (BitVec.ofInt 32 (op.eval v old)).toInt) := by
  cases op <;> simp [armRmw,guard,read,Adjust.eval,Adjust.selectWord,decodeWordOp,wordAdjustment]

theorem rmw_slice (op : Adjust) (xs : List Int) (i : Nat) (old v : Int)
    (read : xs[i]? = some old) :
    armRmw 0xb9400008 (op.selectWord 0x0b020108 0x4b020108 0x1b027d08) 0xb8004408
      (i*4) v xs = some (xs.set i (BitVec.ofInt 32 (op.eval v old)).toInt) := by
  cases op <;> simp [armRmw,guard,read,Adjust.eval,Adjust.selectWord,decodeWordOp,wordAdjustment]

set_option maxHeartbeats 1800000 in
theorem updateIteration (kind : Adjust) (l : WriteLayout) (lo hi i : Nat) (v : Int)
    (xs out : List Int) (old : Int) (go : i < hi) (read : xs[i]? = some old)
    (width : hi ≤ 2305843009213693951)
    (tail : ∀ x f, Run (updateArm kind l lo hi v)
      (updateHead hi (i+1) (xs.set i (BitVec.ofInt 32 (kind.eval v old)).toInt) x f l) out)
    (x : Nat) (f : Bool) :
    Run (updateArm kind l lo hi v) (updateHead hi i xs x f l) out := by
  let ys := xs.set i (BitVec.ofInt 32 (kind.eval v old)).toInt
  have inc : reg64 (i*4+4) = (i+1)*4 := by rw [regExact] <;> omega
  have dec : armMinus (hi-i) 1 = hi-(i+1) := by rw [minusExact] <;> omega
  have cmp : (hi-(i+1) ≠ 0) ↔ i+1 < hi := by omega
  cases l with
  | iterator =>
    have addr : reg64 (i*4) = i*4 := regExact _ (by omega)
    have next : reg64 (i+1+1) = i+1+1 := regExact _ (by omega)
    apply Run.more (t := (5,i,i+1,i+1,f,xs))
    · simp [updateArm,updateWords,updateHead,go]
    apply Run.more (t := (8,i,i+1,i+1,f,ys))
    · simp [updateArm,updateWords,addr,rmw_iterator kind xs i old v read,ys]
    apply Run.more (t := (9,i+1,i+1,i+1,f,ys)) rfl
    apply Run.more (t := (10,i+1,i+1+1,i+1,f,ys))
    · simp [updateArm,updateWords,next]
    apply Run.more (t := (11,i+1,i+1+1,i+1,decide (i+1 < hi),ys)) rfl
    apply Run.more _ (tail (i+1) (decide (i+1 < hi)))
    simp [updateArm,updateWords,updateHead,ys]
  | interval =>
    simp only [updateHead,if_pos go]
    apply Run.more (t := (8,(i+1)*4,hi-i,x,f,ys))
    · simp [updateArm,updateWords,inc,rmw_interval kind xs i old v read,ys]
    refine .more rfl (.more ?_ (tail x (decide (i+1 < hi))))
    simp [updateArm,updateWords,updateHead,dec,cmp,ys]
  | leading =>
    simp only [updateHead,if_pos go]
    apply Run.more (t := (6,(i+1)*4,hi-i,x,f,ys))
    · simp [updateArm,updateWords,inc,rmw_leading kind xs i old v read,ys]
    refine .more rfl (.more ?_ (tail x (decide (i+1 < hi))))
    simp [updateArm,updateWords,updateHead,dec,cmp,ys]
  | slice =>
    simp only [updateHead,if_pos go]
    apply Run.more (t := (4,(i+1)*4,hi-i,x,f,ys))
    · simp [updateArm,updateWords,inc,rmw_slice kind xs i old v read,ys]
    refine .more rfl (.more ?_ (tail x (decide (i+1 < hi))))
    simp [updateArm,updateWords,updateHead,dec,cmp,ys]

theorem updateLift (kind : Adjust) (l : WriteLayout) (lang : ArrayLang) (lo hi : Nat)
    (v : Int) {s : Nat × List Int} {out : List Int} (width : hi ≤ 2305843009213693951)
    (run : Run (adjustStep lang kind v hi) s out) (x : Nat) (f : Bool) :
    Run (updateArm kind l lo hi v) (updateHead hi s.1 s.2 x f l) out := by
  induction run generalizing x f with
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
      cases l <;> apply Run.exit <;> simp [updateArm,updateWords,updateHead,h]
  | @more s t r step _ ih =>
    obtain ⟨i,xs⟩ := s
    by_cases h : i < hi
    · cases read : xs[i]? with
      | none => simp [adjustStep,h,read] at step
      | some y =>
        simp only [adjustStep,h,if_true,read,Option.bind_eq_bind,Option.bind_some,pure] at step
        split at step
        · rename_i ok
          rw [storeNextExact lang i ok.1] at step
          cases step
          exact updateIteration kind l lo hi i v xs r y h read width ih x f
        · cases step
    · simp [adjustStep,h] at step

def writeEntry (l : WriteLayout) (hi : Nat) (xs : List Int) : WriteState :=
  (0,0,match l with | .slice => hi | _ => 0,0,false,xs)

set_option maxHeartbeats 900000 in
theorem updateBegin (kind : Adjust) (lang : ArrayLang) (l : WriteLayout) (xs out : List Int) (lo hi : Nat) (v : Int)
    (dom : fillDomain l.mode xs lo hi) (bound : l = .interval ∨ l = .leading → hi ≤ 2147483647)
    (width : hi ≤ 2305843009213693951)
    (run : Run (adjustStep lang kind v hi) (lo,xs) out) :
    Run (updateArm kind l lo hi v) (writeEntry l hi xs) out := by
  have loop := updateLift kind l lang lo hi v width run
  have ordered := dom.1
  cases l with
  | interval =>
    have cap := bound (.inl rfl)
    have a : armWiden lo = lo := widenExact _ (by unfold fits32; omega)
    have b : armWiden hi = hi := widenExact _ (by unfold fits32; omega)
    by_cases h : lo < hi
    · have neg : ¬ (lo : Int) ≥ hi := by omega
      have ptr : reg64 (lo*4) = lo*4 := regExact _ (by omega)
      have sub := minusExact hi lo ordered (by omega)
      apply Run.more (t := (1,0,0,0,false,xs))
      · simp [updateArm,writeEntry,updateWords,a,b,neg]
      apply Run.more (t := (2,0,0,0,false,xs)) rfl
      apply Run.more (t := (3,0,hi,0,false,xs))
      · simp [updateArm,updateWords,b]
      apply Run.more (t := (4,lo*4,hi,0,false,xs))
      · simp [updateArm,updateWords,a,ptr]
      apply Run.more _ (loop 0 false)
      simp [updateArm,updateWords,a,sub,updateHead,h]
    · have he : hi = lo := by omega
      subst hi
      have same := nativeUnique run (Run.exit (r := xs) (by simp [adjustStep]))
      subst out
      apply Run.more (t := (1,0,0,0,true,xs))
      · simp [updateArm,writeEntry,updateWords]
      exact .more rfl (.exit rfl)
  | leading =>
    have cap := bound (.inr rfl)
    have z : lo = 0 := dom.2.2
    subst lo
    have b : armWiden hi = hi := widenExact _ (by unfold fits32; omega)
    have cast : (BitVec.ofNat 32 hi).toNat = hi := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    cases hi with
    | zero =>
      apply Run.more (t := (1,0,0,0,true,xs)) rfl
      exact .more rfl (loop 0 true)
    | succ n =>
      apply Run.more (t := (1,0,0,0,false,xs))
      · simp at b
        simp [updateArm,writeEntry,updateWords,b] <;> omega
      apply Run.more (t := (2,0,0,0,false,xs)) rfl
      apply Run.more _ (loop 0 false)
      simp [updateArm,updateWords,cast,updateHead]
  | slice =>
    have z : lo = 0 := dom.2.2.1
    subst lo
    apply Run.more _ (loop 0 false)
    cases hi <;> simp [writeEntry,updateArm,updateWords,updateHead]
  | iterator =>
    have z : lo = 0 := dom.2.2.1
    subst lo
    cases hi with
    | zero =>
      have same := nativeUnique run (Run.exit (r := xs) (by simp [adjustStep]))
      subst out
      exact .more rfl (.exit rfl)
    | succ n =>
      apply Run.more (t := (1,0,0,0,false,xs))
      · simp [writeEntry,updateArm,updateWords]
      apply Run.more (t := (2,0,0,0,false,xs)) rfl
      apply Run.more (t := (3,0,0,0,true,xs))
      · simp [updateArm,updateWords]
      apply Run.more _ (loop 0 true)
      simp [updateArm,updateWords,updateHead]

def updateMeaning (kind : Adjust) (l : WriteLayout) (lang : ArrayLang) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int), fillDomain l.mode xs lo hi →
    hi ≤ storeCap lang → hi ≤ 2305843009213693951 → fits32 v → remainingSafe kind v hi lo xs →
    Total (updateArm kind l lo hi v) (writeEntry l hi xs) (changedOnly xs lo hi (fun _ => kind.eval v)) ∧
    ∀ out, IndexedExec (adjustBody kind hi v) lo xs out ↔
      Run (updateArm kind l lo hi v) (writeEntry l hi xs) out

theorem updateAgreement (kind : Adjust) (l : WriteLayout) (lang : ArrayLang) (ok : l.allowed lang = true) :
    updateMeaning kind l lang := by
  intro xs lo hi v dom cap width valid safe
  have bound : l = .interval ∨ l = .leading → hi ≤ 2147483647 := by
    intro kind
    rcases kind with rfl | rfl <;> cases lang <;> first | exact cap | contradiction
  obtain ⟨src,equiv⟩ := adjustAgreement lang l.mode kind xs lo hi v dom cap valid safe
  obtain ⟨out,run⟩ := src.1
  have exec := updateBegin kind lang l xs out lo hi v dom bound width run
  refine ⟨⟨⟨_,exec⟩,?_⟩,?_⟩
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
