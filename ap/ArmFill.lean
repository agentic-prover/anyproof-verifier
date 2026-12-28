namespace AnyProof.Flow

inductive WriteLayout where
  | interval | leading | slice | iterator
  deriving BEq

def WriteLayout.mode : WriteLayout → FillMode
  | .interval => .interval
  | .leading => .leading
  | .slice | .iterator => .whole

def WriteLayout.allowed (l : WriteLayout) (lang : ArrayLang) : Bool :=
  match l with
  | .interval | .leading => lang == .c || lang == .cpp
  | .slice | .iterator => lang == .rust

def WriteLayout.symbol (l : WriteLayout) (lang : ArrayLang) (fn crate stamp : Bytes) : Bytes :=
  if lang == .cpp then ascii "__Z" ++ component fn ++
    ascii (if l == .interval then "Piiii" else "Piii")
  else armSymbol lang fn crate stamp

def WriteLayout.code : WriteLayout → List Nat
  | .interval => [0x6b02003f,0x540000ea,0x93407c49,0x8b21c808,0xcb21c129,
                  0xb8004503,0xf1000529,0x54ffffc1,0xd65f03c0]
  | .leading => [0x7100043f,0x540000ab,0x2a0103e8,0xb8004402,0xf1000508,0x54ffffc1,0xd65f03c0]
  | .slice => [0xb4000081,0xb8004402,0xf1000421,0x54ffffc1,0xd65f03c0]
  | .iterator => [0xb4000141,0xd2800008,0xf100003f,0x1a9f07e9,0xaa0903ea,
                  0xb8287802,0xaa0903e8,0x91000529,0xeb01015f,0x54ffff63,0xd65f03c0]

/- Relative byte offsets in a single aligned, exclusively accessible array.
   Reject unaligned and out-of-range stores. The base is assumed nonwrapping. -/
def write32 (xs : List Int) (p : Nat) (v : Int) : Option (List Int) :=
  if p % 4 = 0 ∧ p / 4 < xs.length then some (xs.set (p / 4) (BitVec.ofInt 32 v).toInt)
  else none

theorem writeExact (xs : List Int) (i : Nat) (v : Int) (safe : i < xs.length) (valid : fits32 v) :
    write32 xs (i*4) v = some (xs.set i v) := by
  have value : (BitVec.ofInt 32 v).toInt = v :=
    BitVec.toInt_ofInt_eq_self (by decide) valid.1 (by have := valid.2; omega)
  simp [write32,safe,value]

def reg64 (n : Nat) := (BitVec.ofNat 64 n).toNat

theorem regExact (n : Nat) (h : n < 2^64) : reg64 n = n :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)

/- PC in words, offset and count (x8/x9, x0/x8 or x0/x1 respectively),
   scratch x10, live branch predicate and heap. The iterator uses x8/x9
   as current and next index. Only the fixed instruction words below execute. -/
abbrev WriteState := Nat × Nat × Nat × Nat × Bool × List Int

def writeArm (l : WriteLayout) (lo hi : Nat) (v : Int) : Step WriteState (List Int) :=
  fun (pc,p,n,x,f,xs) => do
    let op ← l.code[pc]?
    if op == 0x6b02003f then return .inl (pc+1,p,n,x,decide (armWiden lo ≥ armWiden hi),xs)
    if op == 0x540000ea then return .inl (if f then pc+7 else pc+1,p,n,x,f,xs)
    if op == 0x93407c49 then return .inl (pc+1,p,(armWiden hi).toNat,x,f,xs)
    if op == 0x8b21c808 then return .inl (pc+1,reg64 ((armWiden lo).toNat*4),n,x,f,xs)
    if op == 0xcb21c129 then return .inl (pc+1,p,armMinus n (armWiden lo).toNat,x,f,xs)
    if op == 0x7100043f then return .inl (pc+1,p,n,x,decide (armWiden hi < 1),xs)
    if op == 0x540000ab then return .inl (if f then pc+5 else pc+1,p,n,x,f,xs)
    if op == 0x2a0103e8 then return .inl (pc+1,p,(BitVec.ofNat 32 hi).toNat,x,f,xs)
    if op == 0xb4000081 then return .inl (if n = 0 then pc+4 else pc+1,p,n,x,f,xs)
    if op == 0xb8004503 || op == 0xb8004402 then
      return .inl (pc+1,reg64 (p+4),n,x,f,← write32 xs p v)
    if op == 0xf1000529 || op == 0xf1000508 || op == 0xf1000421 then
      let k := armMinus n 1
      return .inl (pc+1,p,k,x,decide (k ≠ 0),xs)
    if op == 0x54ffffc1 then return .inl (if f then pc-2 else pc+1,p,n,x,f,xs)
    if op == 0xb4000141 then return .inl (if hi = 0 then pc+10 else pc+1,p,n,x,f,xs)
    if op == 0xd2800008 then return .inl (pc+1,0,n,x,f,xs)
    if op == 0xf100003f then return .inl (pc+1,p,n,x,decide (hi ≠ 0),xs)
    if op == 0x1a9f07e9 then return .inl (pc+1,p,if f then 1 else 0,x,f,xs)
    if op == 0xaa0903ea then return .inl (pc+1,p,n,n,f,xs)
    if op == 0xb8287802 then return .inl (pc+1,p,n,x,f,← write32 xs (reg64 (p*4)) v)
    if op == 0xaa0903e8 then return .inl (pc+1,n,n,x,f,xs)
    if op == 0x91000529 then return .inl (pc+1,p,reg64 (n+1),x,f,xs)
    if op == 0xeb01015f then return .inl (pc+1,p,n,x,decide (x < hi),xs)
    if op == 0x54ffff63 then return .inl (if f then pc-5 else pc+1,p,n,x,f,xs)
    if op == 0xd65f03c0 then return .inr xs
    none

def writeHead (hi i : Nat) (xs : List Int) (x : Nat) (f : Bool) : WriteLayout → WriteState
  | .interval => (if i < hi then 5 else 8,i*4,hi-i,x,f,xs)
  | .leading => (if i < hi then 3 else 6,i*4,hi-i,x,f,xs)
  | .slice => (if i < hi then 1 else 4,i*4,hi-i,x,f,xs)
  | .iterator => (if i < hi then 4 else 10,i,i+1,x,f,xs)

set_option maxHeartbeats 1200000 in
theorem writeIteration (l : WriteLayout) (lo hi i : Nat) (v : Int) (xs out : List Int)
    (go : i < hi) (safe : i < xs.length) (width : hi ≤ 2305843009213693951) (valid : fits32 v)
    (tail : ∀ x f, Run (writeArm l lo hi v) (writeHead hi (i+1) (xs.set i v) x f l) out)
    (x : Nat) (f : Bool) :
    Run (writeArm l lo hi v) (writeHead hi i xs x f l) out := by
  have write := writeExact xs i v safe valid
  have inc : reg64 (i*4+4) = (i+1)*4 := by rw [regExact] <;> omega
  have dec : armMinus (hi-i) 1 = hi-(i+1) := by rw [minusExact] <;> omega
  have cmp : (hi-(i+1) ≠ 0) ↔ i+1 < hi := by omega
  cases l with
  | iterator =>
    have addr : reg64 (i*4) = i*4 := regExact _ (by omega)
    have next : reg64 (i+1+1) = i+1+1 := regExact _ (by omega)
    apply Run.more (t := (5,i,i+1,i+1,f,xs))
    · simp [writeArm,WriteLayout.code,writeHead,go]
    apply Run.more (t := (6,i,i+1,i+1,f,xs.set i v))
    · simp [writeArm,WriteLayout.code,addr,write]
    apply Run.more (t := (7,i+1,i+1,i+1,f,xs.set i v)) rfl
    apply Run.more (t := (8,i+1,i+1+1,i+1,f,xs.set i v))
    · simp [writeArm,WriteLayout.code,next]
    apply Run.more (t := (9,i+1,i+1+1,i+1,decide (i+1 < hi),xs.set i v)) rfl
    apply Run.more _ (tail (i+1) (decide (i+1 < hi)))
    simp [writeArm,WriteLayout.code,writeHead]
  | interval | leading | slice =>
    all_goals
      simp only [writeHead,if_pos go]
      first
      | apply Run.more (t := (6,(i+1)*4,hi-i,x,f,xs.set i v))
        · solve | simp [writeArm,WriteLayout.code,write,inc]
      | apply Run.more (t := (4,(i+1)*4,hi-i,x,f,xs.set i v))
        · solve | simp [writeArm,WriteLayout.code,write,inc]
      | apply Run.more (t := (2,(i+1)*4,hi-i,x,f,xs.set i v))
        · solve | simp [writeArm,WriteLayout.code,write,inc]
      refine .more rfl (.more ?_ (tail x (decide (i+1 < hi))))
      simp [writeArm,WriteLayout.code,writeHead,dec,cmp]

theorem writeLift (l : WriteLayout) (lo hi : Nat) (v : Int) {s : Nat × List Int} {out : List Int}
    (width : hi ≤ 2305843009213693951) (valid : fits32 v)
    (run : Run (writeSweep hi (fun _ _ => v)) s out) (x : Nat) (f : Bool) :
    Run (writeArm l lo hi v) (writeHead hi s.1 s.2 x f l) out := by
  induction run generalizing x f with
  | @exit s r done =>
    obtain ⟨i,xs⟩ := s
    by_cases h : i < hi
    · cases read : xs[i]? <;> simp [writeSweep,h,read] at done
    · simp [writeSweep,h] at done
      subst r
      cases l <;> apply Run.exit <;> simp [writeArm,WriteLayout.code,writeHead,h]
  | @more s t r step _ ih =>
    obtain ⟨i,xs⟩ := s
    by_cases h : i < hi
    · by_cases good : i < xs.length
      · simp [writeSweep,h,List.getElem?_eq_getElem good] at step
        subst t
        exact writeIteration l lo hi i v xs r h good width valid ih x f
      · simp [writeSweep,h,List.getElem?_eq_none (by omega : xs.length ≤ i)] at step
    · simp [writeSweep,h] at step

def writeEntry (l : WriteLayout) (hi : Nat) (xs : List Int) : WriteState :=
  (0,0,match l with | .slice => hi | _ => 0,0,false,xs)

set_option maxHeartbeats 900000 in
theorem writeBegin (l : WriteLayout) (xs out : List Int) (lo hi : Nat) (v : Int)
    (dom : fillDomain l.mode xs lo hi) (bound : l = .interval ∨ l = .leading → hi ≤ 2147483647)
    (width : hi ≤ 2305843009213693951) (valid : fits32 v)
    (run : Run (writeSweep hi (fun _ _ => v)) (lo,xs) out) :
    Run (writeArm l lo hi v) (writeEntry l hi xs) out := by
  have loop := writeLift l lo hi v width valid run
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
      · simp [writeArm,writeEntry,WriteLayout.code,a,b,neg]
      apply Run.more (t := (2,0,0,0,false,xs)) rfl
      apply Run.more (t := (3,0,hi,0,false,xs))
      · simp [writeArm,WriteLayout.code,b]
      apply Run.more (t := (4,lo*4,hi,0,false,xs))
      · simp [writeArm,WriteLayout.code,a,ptr]
      apply Run.more _ (loop 0 false)
      simp [writeArm,WriteLayout.code,a,sub,writeHead,h]
    · have he : hi = lo := by omega
      subst hi
      have same := nativeUnique run (Run.exit (r := xs) (by simp [writeSweep]))
      subst out
      apply Run.more (t := (1,0,0,0,true,xs))
      · simp [writeArm,writeEntry,WriteLayout.code]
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
        simp [writeArm,writeEntry,WriteLayout.code,b] <;> omega
      apply Run.more (t := (2,0,0,0,false,xs)) rfl
      apply Run.more _ (loop 0 false)
      simp [writeArm,WriteLayout.code,cast,writeHead]
  | slice =>
    have z : lo = 0 := dom.2.2.1
    subst lo
    apply Run.more _ (loop 0 false)
    cases hi <;> simp [writeEntry,writeArm,WriteLayout.code,writeHead]
  | iterator =>
    have z : lo = 0 := dom.2.2.1
    subst lo
    cases hi with
    | zero =>
      have same := nativeUnique run (Run.exit (r := xs) (by simp [writeSweep]))
      subst out
      exact .more rfl (.exit rfl)
    | succ n =>
      apply Run.more (t := (1,0,0,0,false,xs))
      · simp [writeEntry,writeArm,WriteLayout.code]
      apply Run.more (t := (2,0,0,0,false,xs)) rfl
      apply Run.more (t := (3,0,0,0,true,xs))
      · simp [writeArm,WriteLayout.code]
      apply Run.more _ (loop 0 true)
      simp [writeArm,WriteLayout.code,writeHead]

def writeMeaning (l : WriteLayout) (lang : ArrayLang) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int), fillDomain l.mode xs lo hi →
    hi ≤ storeCap lang → hi ≤ 2305843009213693951 → fits32 v →
    Total (writeArm l lo hi v) (writeEntry l hi xs) (changedOnly xs lo hi (fun _ _ => v)) ∧
    ∀ out, Run (storeStep lang hi v) (.test lo xs) out ↔
      Run (writeArm l lo hi v) (writeEntry l hi xs) out

theorem writeAgreement (l : WriteLayout) (lang : ArrayLang) (ok : l.allowed lang = true) :
    writeMeaning l lang := by
  intro xs lo hi v dom cap width valid
  have bound : l = .interval ∨ l = .leading → hi ≤ 2147483647 := by
    intro kind
    rcases kind with rfl | rfl <;> cases lang <;> first | exact cap | contradiction
  obtain ⟨src,equiv⟩ := nativeFillSound lang l.mode xs lo hi v dom cap valid
  obtain ⟨out,run⟩ := src.1
  have exec := writeBegin l xs out lo hi v dom bound width valid ((equiv out).mpr run)
  refine ⟨⟨⟨_,exec⟩,?_⟩,?_⟩
  · intro result other
    rw [nativeUnique other exec]
    exact src.2 _ run
  · intro result
    constructor
    · intro other
      rw [nativeUnique other run]
      exact exec
    · intro other
      rw [nativeUnique other exec]
      exact run

end AnyProof.Flow
