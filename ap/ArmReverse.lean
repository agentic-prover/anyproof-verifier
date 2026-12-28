namespace AnyProof.Flow

/- PC in words, x0 (base-relative on entry, then accumulator), x8
   (relative address), x9 count and x10 value in clang, x1 count and
   x9 value in rustc, and the live condition bit. w1 is immutable in
   the clang code. Only the addressed word must be in the array. -/
def backCode (rust : Bool) : List Nat :=
  if rust then
    [0xb4000121,0xaa0003e8,0xd2800000,0xd1001108,0xb8a17909,0x8b090000,
     0xf1000421,0x54ffffa1,0xd65f03c0,0xd2800000,0xd65f03c0]
  else
    [0x7100043f,0x540001ab,0xaa0003e8,0xd2800000,0x2a0103e9,0x91000529,
     0x8b214908,0xd1001108,0xb89fc50a,0x8b0a0000,0xd1000529,0xf100053f,
     0x54ffff8c,0xd65f03c0,0xd2800000,0xd65f03c0]

def backStep (rust : Bool) (xs : List Int) : Step ArmState Int :=
  fun (pc,a,p,n,x,flag) => do
    let w := BitVec.ofNat 32 xs.length
    let op ← (backCode rust)[pc]?
    if op == 0x7100043f then return .inl (pc+1,a,p,n,x,decide (w.toInt < 1))
    if op == 0x540001ab then return .inl (if flag then pc+13 else pc+1,a,p,n,x,flag)
    if op == 0xb4000121 then return .inl (if n = 0 then pc+9 else pc+1,a,p,n,x,flag)
    if op == 0xaa0003e8 then return .inl (pc+1,a,a,n,x,flag)
    if op == 0xd2800000 then return .inl (pc+1,0,p,n,x,flag)
    if op == 0x2a0103e9 then return .inl (pc+1,a,p,w.toNat,x,flag)
    if op == 0x91000529 then return .inl (pc+1,a,p,(BitVec.ofNat 64 n + 1).toNat,x,flag)
    if op == 0x8b214908 then return .inl (pc+1,a,armPlus p (armBytes w.toNat),n,x,flag)
    if op == 0xd1001108 then return .inl (pc+1,a,armPlus p (-4),n,x,flag)
    if op == 0xb89fc50a then return .inl (pc+1,a,armPlus p (-4),n,← loadSigned xs p,flag)
    if op == 0xb8a17909 then return .inl (pc+1,a,p,n,← loadSigned xs (armPlus p (armBytes n)),flag)
    if op == 0x8b0a0000 || op == 0x8b090000 then return .inl (pc+1,armPlus a x,p,n,x,flag)
    if op == 0xd1000529 then return .inl (pc+1,a,p,armMinus n 1,x,flag)
    if op == 0xf100053f then return .inl (pc+1,a,p,n,x,decide ((BitVec.ofNat 64 n).toInt > 1))
    if op == 0x54ffff8c then return .inl (if flag then pc-4 else pc+1,a,p,n,x,flag)
    if op == 0xf1000421 then
      let left := armMinus n 1
      return .inl (pc+1,a,p,left,x,decide (left ≠ 0))
    if op == 0x54ffffa1 then return .inl (if flag then pc-3 else pc+1,a,p,n,x,flag)
    if op == 0xd65f03c0 then return .inr a
    none

def backHead (rust : Bool) (i : Nat) (a x : Int) (flag : Bool) : ArmState :=
  if rust then (if i = 0 then 8 else 4,a,-4,i,x,flag)
  else (if i = 0 then 13 else 8,a,(i : Int)*4-4,i+1,x,flag)

theorem backIteration (rust : Bool) (xs : List Int) (i : Nat) (h : i < xs.length)
    (limit : xs.length ≤ 4294967295) (valid : fits32 xs[i])
    (a b x r : Int) (flag : Bool) (add : checkedAdd64 a xs[i] = some b)
    (tail : ∀ f, Run (backStep rust xs) (backHead rust i b xs[i] f) r) :
    Run (backStep rust xs) (backHead rust (i+1) a x flag) r := by
  have plus : armPlus a xs[i] = b := by
    unfold checkedAdd64 at add
    split at add
    · rename_i good
      exact (plusExact a _ good.1 good.2).trans (Option.some.inj add)
    · cases add
  have read := signedRead xs i h valid
  cases rust with
  | true =>
    have addr : armPlus (-4) (armBytes (i+1)) = (i : Int)*4 := by
      rw [bytesExact _ (by omega),plusExact] <;> omega
    have dec : armMinus (i+1) 1 = i := by rw [minusExact] <;> omega
    apply Run.more (t := (5,a,-4,i+1,xs[i],flag))
    · simp [backStep,backCode,backHead,addr,read]
    apply Run.more (t := (6,b,-4,i+1,xs[i],flag))
    · simp [backStep,backCode,plus]
    apply Run.more (t := (7,b,-4,i,xs[i],decide (i ≠ 0)))
    · simp [backStep,backCode,dec]
    apply Run.more _ (tail (decide (i ≠ 0)))
    by_cases z : i = 0 <;> simp [backStep,backCode,backHead,z]
  | false =>
    have ptr : ((i+1 : Nat) : Int)*4-4 = (i : Int)*4 := by omega
    have prev : armPlus ((i : Int)*4) (-4) = (i : Int)*4-4 := by rw [plusExact] <;> omega
    have dec : armMinus (i+1+1) 1 = i+1 := by rw [minusExact] <;> omega
    have cmp : (BitVec.ofNat 64 (i+1)).toInt = ((i+1 : Nat) : Int) := by
      rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide)] <;> omega
    apply Run.more (t := (9,a,(i : Int)*4-4,i+1+1,xs[i],flag))
    · simp only [backHead, Bool.false_eq_true, if_false, Nat.succ_ne_zero, ptr]
      simp [backStep,backCode,read,prev]
    apply Run.more (t := (10,b,(i : Int)*4-4,i+1+1,xs[i],flag))
    · simp [backStep,backCode,plus]
    apply Run.more (t := (11,b,(i : Int)*4-4,i+1,xs[i],flag))
    · simp [backStep,backCode,dec]
    apply Run.more (t := (12,b,(i : Int)*4-4,i+1,xs[i],decide (i ≠ 0)))
    · simp only [backStep,backCode]
      by_cases z : i = 0 <;> simp [cmp,z] <;> omega
    apply Run.more _ (tail (decide (i ≠ 0)))
    by_cases z : i = 0 <;> simp [backStep,backCode,backHead,z]

theorem backSimulation (rust : Bool) (xs : List Int) (valid : ∀ x ∈ xs, fits32 x)
    (limit : xs.length ≤ 4294967295) (i : Nat) (bound : i ≤ xs.length) (a r : Int)
    (run : Run reverseStep (i,a,xs,([] : List Unit)) (r,xs,[])) (x : Int) (flag : Bool) :
    Run (backStep rust xs) (backHead rust i a x flag) r := by
  induction i generalizing a x flag with
  | zero =>
    cases run with
    | exit stop =>
      simp [reverseStep] at stop
      subst r
      cases rust <;> exact .exit rfl
    | more step _ => simp [reverseStep] at step
  | succ i ih =>
    have h : i < xs.length := bound
    cases add : checkedAdd64 a xs[i] with
    | none => cases run <;> simp [reverseStep,List.getElem?_eq_getElem h,add] at *
    | some b =>
      cases run with
      | exit stop => simp [reverseStep,List.getElem?_eq_getElem h,add] at stop
      | @more _ t _ step rest =>
        simp [reverseStep,List.getElem?_eq_getElem h,add] at step
        subst t
        exact backIteration rust xs i h limit (valid _ (List.getElem_mem h)) a b x r flag add
          (ih (by omega) b rest xs[i])

def backStart (rust : Bool) (xs : List Int) (p : Int) (n : Nat) (x : Int) (flag : Bool) : ArmState :=
  (0,0,p,if rust then (BitVec.ofNat 64 xs.length).toNat else n,x,flag)

theorem backRun (rust : Bool) (xs : List Int) (valid : ∀ x ∈ xs, fits32 x)
    (limit : xs.length ≤ 4294967295) (signed : rust = false → xs.length ≤ 2147483647)
    (run : Run reverseStep (xs.length,0,xs,([] : List Unit)) (xs.sum,xs,[]))
    (p : Int) (n : Nat) (x : Int) (flag : Bool) :
    Run (backStep rust xs) (backStart rust xs p n x flag) xs.sum := by
  by_cases empty : xs.length = 0
  · rw [List.length_eq_zero_iff.mp empty]
    cases rust
    · exact .more rfl (.more rfl (.more rfl (.exit rfl)))
    · exact .more rfl (.more rfl (.exit rfl))
  have tail := backSimulation rust xs valid limit xs.length (by omega) _ _ run x
  cases rust with
  | true =>
    apply Run.more (t := (1,0,p,xs.length,x,flag))
    · simp [backStep,backCode,backStart,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
        (show xs.length < 2^64 by omega),empty]
    have loop := tail flag
    simp only [backHead, if_true, empty, if_false] at loop
    exact .more rfl (.more rfl (.more rfl loop))
  | false =>
    have cap := signed rfl
    have w : (BitVec.ofNat 32 xs.length).toNat = xs.length := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt] <;> omega
    have cmp : (BitVec.ofNat 32 xs.length).toInt = (xs.length : Int) := by
      rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide)] <;> omega
    apply Run.more (t := (1,0,p,n,x,false))
    · simp [backStart,backStep,backCode,cmp] <;> omega
    apply Run.more (t := (2,0,p,n,x,false)) rfl
    apply Run.more (t := (3,0,0,n,x,false)) rfl
    apply Run.more (t := (4,0,0,n,x,false)) rfl
    apply Run.more (t := (5,0,0,xs.length,x,false))
    · simp [backStep,backCode,w]
    apply Run.more (t := (6,0,0,xs.length+1,x,false))
    · simp [backStep,backCode,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega
    apply Run.more (t := (7,0,(xs.length : Int)*4,xs.length+1,x,false))
    · have shift := plusExact 0 (↑(xs.length*4) : Int) (by omega) (by omega)
      simp only [backStep,backCode,w,bytesExact _ limit,shift]
      simp
    apply Run.more _ (tail false)
    have dec := plusExact ((xs.length : Int)*4) (-4) (by omega) (by omega)
    simp [backStep,backCode,backHead,empty,dec] <;> omega

def backAgreement (lang : ArrayLang) : Prop :=
  ∀ xs : List Int, (∀ x ∈ xs, fits32 x) → xs.length ≤ arrayCap lang →
    ∀ (p : Int) (n : Nat) (x : Int) (flag : Bool),
      let rust := lang == .rust
      let machine := backStep rust xs
      let start := backStart rust xs p n x flag
      Total machine start (fun r => r = xs.sum) ∧
      ∀ r, Run reverseStep (xs.length,0,xs,([] : List Unit)) (r,xs,[]) ↔ Run machine start r

theorem backSound (lang : ArrayLang) : backAgreement lang := by
  intro xs valid cap p n x flag
  have src := reverseSound lang xs valid cap Unit []
  obtain ⟨⟨a,ys,events⟩,run⟩ := src.1
  obtain ⟨eq,_,frame⟩ := src.2 _ run
  change a = xs.sum at eq
  change (ys,events) = (xs,([] : List Unit)) at frame
  obtain ⟨e,f⟩ := Prod.mk.inj frame
  subst ys events a
  have limit : xs.length ≤ 4294967295 := by
    unfold arrayCap at cap
    split at cap <;> omega
  have signed : (lang == .rust) = false → xs.length ≤ 2147483647 := by
    intro h
    simpa [arrayCap,h] using cap
  have target := backRun (lang == .rust) xs valid limit signed run p n x flag
  refine ⟨⟨⟨_,target⟩,fun _ other => nativeUnique other target⟩, ?_⟩
  intro r
  constructor
  · intro other
    have same : r = xs.sum := (src.2 _ other).1
    exact same.symm ▸ target
  · intro other
    rw [nativeUnique other target]
    exact run

end AnyProof.Flow
