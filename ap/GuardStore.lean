namespace AnyProof.Flow

inductive GuardLayout where
  | leadingWhile | leadingFor | intervalWhile | intervalFor
  deriving BEq

def GuardLayout.mode : GuardLayout → FillMode
  | .leadingWhile | .leadingFor => .leading
  | .intervalWhile | .intervalFor => .interval

/- The PC counts instructions. Index i is x8 in prefixes and x2 in ranges.
   n is x9 or x8 (next index or saved bound), t is x10 or x9.
   The last two natural numbers record the unsigned comparison operands. -/
abbrev GuardState := Nat × Nat × Nat × Nat × Nat × Nat × List Int

def GuardLayout.body : GuardLayout → List Nat
  | .leadingWhile => [0xb4000102,0xd2800008,0xeb08003f,0x540000c0,0xb8287803,0x91000508,
                      0xeb08005f,0x54ffff61,0xd65f03c0]
  | .leadingFor => [0xb4000182,0xd2800008,0xf100005f,0x1a9f07e9,0xeb01011f,0x54000102,
                    0xaa0903ea,0xb8287803,0x91000529,0xaa0a03e8,0xeb02015f,0x54ffff23,0xd65f03c0]
  | .intervalWhile => [0xeb03005f,0x54000122,0xeb01005f,0x9a818048,0xeb02011f,0x540000c0,
                       0xb8227804,0x91000442,0xeb02007f,0x54ffff61,0xd65f03c0]
  | .intervalFor => [0xeb03005f,0x54000142,0x9a822448,0xeb01005f,0x54000102,0xaa0803e9,
                     0xb8227804,0x91000508,0xaa0903e2,0xeb03013f,0x54ffff23,0xd65f03c0]

def GuardLayout.code (l : GuardLayout) : List Nat :=
  l.body ++ [0xa9bf7bfd,0x910003fd] ++
    (if l.mode == .leading then [0x90000002,0x91000042,0xaa0803e0]
     else [0x90000008,0x91000108,0xaa0203e0,0xaa0803e2]) ++ [0x94000000]

/- No step is defined at or beyond the panic entry. A run reaching it
   cannot witness Total. Instruction fetch uses the checked text prefix. -/
def guardStep (l : GuardLayout) (len hi : Nat) (v : Int) : Step GuardState (List Int) :=
  fun (pc,i,n,t,a,b,xs) => do
    let op ← l.body[pc]?
    let cmp := fun (x y : Nat) => some (Sum.inl (pc+1,i,n,t,x,y,xs) : Sum GuardState (List Int))
    let jump := fun (k : Nat) => some (Sum.inl (k,i,n,t,a,b,xs) : Sum GuardState (List Int))
    if op == 0xb4000102 then return ← jump (if hi = 0 then pc+8 else pc+1)
    if op == 0xb4000182 then return ← jump (if hi = 0 then pc+12 else pc+1)
    if op == 0xd2800008 then return .inl (pc+1,0,n,t,a,b,xs)
    if op == 0xeb08003f then return ← cmp len i
    if op == 0xeb08005f || op == 0xeb02007f then return ← cmp hi i
    if op == 0xeb03005f then return ← cmp i hi
    if op == 0xeb01011f || op == 0xeb01005f then return ← cmp i len
    if op == 0xeb02011f then return ← cmp n i
    if op == 0xeb02015f || op == 0xeb03013f then return ← cmp t hi
    if op == 0xf100005f then return ← cmp hi 0
    if op == 0x540000c0 then return ← jump (if a = b then pc+6 else pc+1)
    if op == 0x54000102 then return ← jump (if a ≥ b then pc+8 else pc+1)
    if op == 0x54000122 then return ← jump (if a ≥ b then pc+9 else pc+1)
    if op == 0x54000142 then return ← jump (if a ≥ b then pc+10 else pc+1)
    if op == 0x54ffff61 then return ← jump (if a ≠ b then pc-5 else pc+1)
    if op == 0x54ffff23 then return ← jump (if a < b then pc-7 else pc+1)
    if op == 0x9a818048 then return .inl (pc+1,i,if a > b then i else len,t,a,b,xs)
    if op == 0x9a822448 then return .inl (pc+1,i,if a < b then reg64 (i+1) else i,t,a,b,xs)
    if op == 0x1a9f07e9 then return .inl (pc+1,i,if a ≠ b then 1 else 0,t,a,b,xs)
    if op == 0xaa0903ea || op == 0xaa0803e9 then return .inl (pc+1,i,n,n,a,b,xs)
    if op == 0xaa0a03e8 || op == 0xaa0903e2 then return .inl (pc+1,t,n,t,a,b,xs)
    if op == 0x91000442 then return .inl (pc+1,reg64 (i+1),n,t,a,b,xs)
    if op == 0x91000508 then
      if l == .leadingWhile then return .inl (pc+1,reg64 (i+1),n,t,a,b,xs)
      else return .inl (pc+1,i,reg64 (n+1),t,a,b,xs)
    if op == 0x91000529 then return .inl (pc+1,i,reg64 (n+1),t,a,b,xs)
    if op == 0xb8287803 || op == 0xb8227804 then
      return .inl (pc+1,i,n,t,a,b,← write32 xs (reg64 (i*4)) v)
    if op == 0xd65f03c0 then return .inr xs
    none

def guardHead (len hi i t a b : Nat) (xs : List Int) : GuardLayout → GuardState
  | .leadingWhile => (if i < hi then 2 else 8,i,0,t,a,b,xs)
  | .intervalWhile => (if i < hi then 4 else 10,i,len,t,a,b,xs)
  | .leadingFor => (if i < hi then 4 else 12,i,i+1,t,a,b,xs)
  | .intervalFor => (if i < hi then 3 else 11,i,i+1,t,a,b,xs)


set_option maxHeartbeats 1500000 in
theorem guardIteration (l : GuardLayout) (len hi i : Nat) (v : Int) (xs out : List Int)
    (go : i < hi) (safe : i < xs.length) (bound : hi ≤ len)
    (width : len ≤ 2305843009213693951) (valid : fits32 v)
    (tail : ∀ t a b, Run (guardStep l len hi v) (guardHead len hi (i+1) t a b (xs.set i v) l) out)
    (t a b : Nat) :
    Run (guardStep l len hi v) (guardHead len hi i t a b xs l) out := by
  have write := writeExact xs i v safe valid
  have addr : reg64 (i*4) = i*4 := regExact _ (by omega)
  have inc : reg64 (i+1) = i+1 := regExact _ (by omega)
  have next : reg64 (i+1+1) = i+1+1 := regExact _ (by omega)
  have ne : len ≠ i := by omega
  have lt : i < len := by omega
  have cmp : hi ≠ i+1 ↔ i+1 < hi := by omega
  cases l with
  | leadingWhile =>
    simp only [guardHead,if_pos go]
    apply Run.more (t := (3,i,0,t,len,i,xs)) rfl
    apply Run.more (t := (4,i,0,t,len,i,xs))
    · change some (Sum.inl (if len = i then 9 else 4,_,_,_,_,_,_)) = _
      rw [if_neg ne]
    apply Run.more (t := (5,i,0,t,len,i,xs.set i v))
    · simp [guardStep,GuardLayout.body,addr,write]
    apply Run.more (t := (6,i+1,0,t,len,i,xs.set i v))
    · simp [guardStep,GuardLayout.body,inc] <;> decide
    apply Run.more (t := (7,i+1,0,t,hi,i+1,xs.set i v)) rfl
    apply Run.more _ (tail t (hi) (i+1))
    simp [guardStep,GuardLayout.body,guardHead,cmp]
  | intervalWhile =>
    simp only [guardHead,if_pos go]
    apply Run.more (t := (5,i,len,t,len,i,xs)) rfl
    apply Run.more (t := (6,i,len,t,len,i,xs))
    · change some (Sum.inl (if len = i then 11 else 6,_,_,_,_,_,_)) = _
      rw [if_neg ne]
    apply Run.more (t := (7,i,len,t,len,i,xs.set i v))
    · simp [guardStep,GuardLayout.body,addr,write]
    apply Run.more (t := (8,i+1,len,t,len,i,xs.set i v))
    · simp [guardStep,GuardLayout.body,inc] <;> decide
    apply Run.more (t := (9,i+1,len,t,hi,i+1,xs.set i v)) rfl
    apply Run.more _ (tail t (hi) (i+1))
    simp [guardStep,GuardLayout.body,guardHead,cmp]
  | leadingFor =>
    simp only [guardHead,if_pos go]
    apply Run.more (t := (5,i,i+1,t,i,len,xs)) rfl
    apply Run.more (t := (6,i,i+1,t,i,len,xs))
    · change some (Sum.inl (if i ≥ len then 13 else 6,_,_,_,_,_,_)) = _
      rw [if_neg (Nat.not_le.mpr lt)]
    apply Run.more (t := (7,i,i+1,i+1,i,len,xs)) rfl
    apply Run.more (t := (8,i,i+1,i+1,i,len,xs.set i v))
    · simp [guardStep,GuardLayout.body,addr,write]
    apply Run.more (t := (9,i,i+1+1,i+1,i,len,xs.set i v))
    · simp [guardStep,GuardLayout.body,next] <;> decide
    apply Run.more (t := (10,i+1,i+1+1,i+1,i,len,xs.set i v)) rfl
    apply Run.more (t := (11,i+1,i+1+1,i+1,i+1,hi,xs.set i v)) rfl
    apply Run.more _ (tail (i+1) (i+1) (hi))
    simp [guardStep,GuardLayout.body,guardHead]
  | intervalFor =>
    simp only [guardHead,if_pos go]
    apply Run.more (t := (4,i,i+1,t,i,len,xs)) rfl
    apply Run.more (t := (5,i,i+1,t,i,len,xs))
    · change some (Sum.inl (if i ≥ len then 12 else 5,_,_,_,_,_,_)) = _
      rw [if_neg (Nat.not_le.mpr lt)]
    apply Run.more (t := (6,i,i+1,i+1,i,len,xs)) rfl
    apply Run.more (t := (7,i,i+1,i+1,i,len,xs.set i v))
    · simp [guardStep,GuardLayout.body,addr,write]
    apply Run.more (t := (8,i,i+1+1,i+1,i,len,xs.set i v))
    · simp [guardStep,GuardLayout.body,next] <;> decide
    apply Run.more (t := (9,i+1,i+1+1,i+1,i,len,xs.set i v)) rfl
    apply Run.more (t := (10,i+1,i+1+1,i+1,i+1,hi,xs.set i v)) rfl
    apply Run.more _ (tail (i+1) (i+1) (hi))
    simp [guardStep,GuardLayout.body,guardHead]

theorem guardLift (l : GuardLayout) (len hi : Nat) (v : Int) {s : Nat × List Int} {out : List Int}
    (bound : hi ≤ len) (width : len ≤ 2305843009213693951) (valid : fits32 v)
    (run : Run (writeSweep hi (fun _ _ => v)) s out) (t a b : Nat) :
    Run (guardStep l len hi v) (guardHead len hi s.1 t a b s.2 l) out := by
  induction run generalizing t a b with
  | @exit s r done =>
    obtain ⟨i,xs⟩ := s
    by_cases h : i < hi
    · cases read : xs[i]? <;> simp [writeSweep,h,read] at done
    · simp [writeSweep,h] at done
      subst r
      cases l <;> apply Run.exit <;> simp [guardStep,GuardLayout.body,guardHead,h]
  | @more s u r step _ ih =>
    obtain ⟨i,xs⟩ := s
    by_cases h : i < hi
    · by_cases good : i < xs.length
      · simp [writeSweep,h,List.getElem?_eq_getElem good] at step
        subst u
        exact guardIteration l len hi i v xs r h good bound width valid ih t a b
      · simp [writeSweep,h,List.getElem?_eq_none (by omega : xs.length ≤ i)] at step
    · simp [writeSweep,h] at step

def guardEntry (lo : Nat) (xs : List Int) : GuardState := (0,lo,0,0,0,0,xs)

set_option maxHeartbeats 1000000 in
theorem guardBegin (l : GuardLayout) (xs out : List Int) (lo hi : Nat) (v : Int)
    (dom : fillDomain l.mode xs lo hi)
    (width : xs.length ≤ 2305843009213693951) (valid : fits32 v)
    (run : Run (writeSweep hi (fun _ _ => v)) (lo,xs) out) :
    Run (guardStep l xs.length hi v) (guardEntry lo xs) out := by
  have loop := guardLift l xs.length hi v dom.2.1 width valid run
  have bound := dom.2.1
  by_cases h : lo < hi
  · have lt : lo < xs.length := by omega
    have nh : ¬ lo ≥ hi := by omega
    cases l with
    | leadingWhile =>
      have z : lo = 0 := dom.2.2
      subst lo
      apply Run.more (t := (1,0,0,0,0,0,xs))
      · simp [guardEntry,guardStep,GuardLayout.body,Nat.ne_of_gt h]
      apply Run.more _ (loop 0 0 0)
      simp [guardStep,GuardLayout.body,guardHead,h]
    | leadingFor =>
      have z : lo = 0 := dom.2.2
      subst lo
      apply Run.more (t := (1,0,0,0,0,0,xs))
      · simp [guardEntry,guardStep,GuardLayout.body,Nat.ne_of_gt h]
      apply Run.more (t := (2,0,0,0,0,0,xs)) rfl
      apply Run.more (t := (3,0,0,0,hi,0,xs)) rfl
      apply Run.more _ (loop 0 hi 0)
      simp [guardStep,GuardLayout.body,guardHead,h,Nat.ne_of_gt h]
    | intervalWhile =>
      apply Run.more (t := (1,lo,0,0,lo,hi,xs)) rfl
      apply Run.more (t := (2,lo,0,0,lo,hi,xs))
      · simp [guardStep,GuardLayout.body,nh]
      apply Run.more (t := (3,lo,0,0,lo,xs.length,xs)) rfl
      apply Run.more _ (loop 0 lo xs.length)
      simp [guardStep,GuardLayout.body,guardHead,h,show ¬ xs.length < lo by omega]
    | intervalFor =>
      have inc : reg64 (lo+1) = lo+1 := regExact _ (by omega)
      apply Run.more (t := (1,lo,0,0,lo,hi,xs)) rfl
      apply Run.more (t := (2,lo,0,0,lo,hi,xs))
      · simp [guardStep,GuardLayout.body,nh]
      apply Run.more _ (loop 0 lo hi)
      simp [guardStep,GuardLayout.body,guardHead,h,inc]
  · have same := nativeUnique run (Run.exit (r := xs) (by simp [writeSweep,h]))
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
      apply Run.more (t := (10,lo,0,0,lo,hi,xs))
      · simp [guardStep,GuardLayout.body,show hi ≤ lo by omega]
      exact .exit rfl
    | intervalFor =>
      apply Run.more (t := (1,lo,0,0,lo,hi,xs)) rfl
      apply Run.more (t := (11,lo,0,0,lo,hi,xs))
      · simp [guardStep,GuardLayout.body,show hi ≤ lo by omega]
      exact .exit rfl

/- Reachability includes every finite prefix, including the entry state.
   The checked text places the panic prologue immediately after body. -/
inductive GuardReach (step : Step GuardState (List Int)) (start : GuardState) : GuardState → Prop
  | here : GuardReach step start start
  | advance {s t} : GuardReach step start s → step s = some (.inl t) → GuardReach step start t

theorem guardNoPanic {l : GuardLayout} {len hi : Nat} {v : Int} {start s : GuardState}
    {out : List Int} (run : Run (guardStep l len hi v) start out)
    (reach : GuardReach (guardStep l len hi v) start s) : s.1 < l.body.length := by
  have suffix : Run (guardStep l len hi v) s out := by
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
  have fault : guardStep l len hi v (pc,i,n,t,a,b,xs) = none := by
    change l.body[pc]? = none at missing
    simp [guardStep,missing]
  cases suffix with
  | exit done => rw [fault] at done; cases done
  | more move _ => rw [fault] at move; cases move

def guardMeaning (l : GuardLayout) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int), fillDomain l.mode xs lo hi →
    xs.length ≤ 2305843009213693951 → fits32 v →
    Total (guardStep l xs.length hi v) (guardEntry lo xs) (changedOnly xs lo hi (fun _ _ => v)) ∧
    (∀ s, GuardReach (guardStep l xs.length hi v) (guardEntry lo xs) s → s.1 < l.body.length) ∧
    ∀ out, Run (storeStep .rust hi v) (.test lo xs) out ↔
      Run (guardStep l xs.length hi v) (guardEntry lo xs) out

theorem guardAgreement (l : GuardLayout) : guardMeaning l := by
  intro xs lo hi v dom width valid
  have cap : hi ≤ storeCap .rust := by
    have := dom.2.1
    change hi ≤ 18446744073709551615
    omega
  obtain ⟨src,equiv⟩ := nativeFillSound .rust l.mode xs lo hi v dom cap valid
  obtain ⟨out,run⟩ := src.1
  have exec := guardBegin l xs out lo hi v dom width valid ((equiv out).mpr run)
  refine ⟨⟨⟨_,exec⟩,?_⟩,fun _ => guardNoPanic exec,?_⟩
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

/- Canonical rustc Mach-O. The two page relocations and the call are
   confined to the panic block. No relocation may rewrite a live word.
   Source location data is opaque metadata, never used to infer a bound. -/
def guardedObject (bodySize : Nat) (instructions : List Nat) (fn crate stamp panicHash file : Bytes)
    (line column minos sdk : Nat) (panicFirst : Bool) : Bytes :=
  let code := wordsLE instructions
  let size := code.length
  let data := (size+file.length+7)/8*8
  let seg := data+56
  let reloc := 568+seg
  let symbols := reloc+48
  let sym := armSymbol .rust fn crate stamp
  let panicName := ascii "__ZN4core9panicking18panic_bounds_check17h" ++ panicHash ++ [69]
  let localStart := sym.length+panicName.length+3
  let first := if panicFirst then panicName else sym
  let second := if panicFirst then sym else panicName
  let strings := [0] ++ first ++ [0] ++ second ++ [0] ++
    ["ltmp3","ltmp2","l___unnamed_2","ltmp1","l___unnamed_1","ltmp0"].flatMap (fun s => ascii s ++ [0])
  let table := zfill strings ((strings.length+7)/8*8)
  let page := bodySize*4+8
  let field := fun s => zfill (ascii s) 16
  wordsLE [0xfeedfacf,0x0100000c,0,1,5,536,8192,0,25,392,0,0,0,0,0,0,
           seg,0,568,0,seg,0,7,7,4,0] ++
  field "__text" ++ field "__TEXT" ++
  wordsLE [0,0,size,0,568,2,reloc,3,0x80000400,0,0,0] ++
  field (if file.length == 8 then "__literal8" else "__const") ++ field "__TEXT" ++
  wordsLE [size,0,file.length,0,568+size,0,0,0,if file.length == 8 then 4 else 0,0,0,0] ++
  field "__const" ++ field "__DATA" ++
  wordsLE [data,0,24,0,568+data,3,reloc+24,1,0,0,0,0] ++
  field "__compact_unwind" ++ field "__LD" ++
  wordsLE [data+24,0,32,0,568+data+24,3,reloc+32,1,0x02000000,0,0,0,
           50,24,1,minos,sdk,0,46,16,reloc+40,8,2,24,symbols,8,symbols+128,table.length,
           11,80,0,6,6,1,7,1] ++ List.replicate 48 0 ++
  zfill (code ++ file) data ++
  wordsLE [0,0,file.length,0,line,column,0,0,size,0x04000000,0,0,0,0,
           size-4,0x2d000007,page+4,0x4c000001,page,0x3d000001,
           0,0x0e000003,0,0x06000001] ++ [7,2,page,page+4,0,0,0,0] ++
  wordsLE [localStart+46,0x10e,0,0, localStart+32,0x30e,data,0,
           localStart+26,0x20e,size,0, localStart+12,0x20e,size,0,
           localStart+6,0x30e,data,0, localStart,0x40e,data+24,0,
           if panicFirst then panicName.length+2 else 1,0x10f,0,0,
           if panicFirst then 1 else sym.length+2,1,0,0] ++ table

def guardedImage (l : GuardLayout) := guardedObject l.body.length l.code

end AnyProof.Flow
