namespace AnyProof.Flow

/- The cursor and the element have separate widths. The C-family
   cursor is a nonnegative signed int. A Rust cursor is a 64-bit usize.
   A failed check denotes a fault, including on a wrapping increment. -/
def storeCap (lang : ArrayLang) : Nat :=
  if lang == .rust then 18446744073709551615 else 2147483647

def storeNext (lang : ArrayLang) (i : Nat) : Nat :=
  if lang == .rust then (BitVec.ofNat 64 (i+1)).toNat
  else (BitVec.ofNat 32 (i+1)).toNat

theorem storeNextExact (lang : ArrayLang) (i : Nat) (safe : i < storeCap lang) :
    storeNext lang i = i+1 := by
  unfold storeCap at safe
  unfold storeNext
  split <;> rename_i h <;> simp [h] at safe <;>
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt] <;> omega

inductive StorePC where
  | test (i : Nat) (buf : List Int)
  | store (i : Nat) (buf : List Int)
  | advance (i : Nat) (buf : List Int)

def storeStep (lang : ArrayLang) (stop : Nat) (v : Int) : Step StorePC (List Int)
  | .test i buf => if i < stop then some (.inl (.store i buf)) else some (.inr buf)
  | .store i buf =>
    if i < buf.length then some (.inl (.advance i (buf.set i (BitVec.ofInt 32 v).toInt)))
    else none
  | .advance i buf =>
    if i < storeCap lang then some (.inl (.test (storeNext lang i) buf)) else none

theorem storeSimulation (lang : ArrayLang) (stop : Nat) (limit : stop ≤ storeCap lang)
    (v : Int) (valid : fits32 v) {s : Nat × List Int} {out : List Int}
    (run : Run (writeSweep stop (fun _ _ => v)) s out) :
    Run (storeStep lang stop v) (.test s.1 s.2) out := by
  have value : (BitVec.ofInt 32 v).toInt = v :=
    BitVec.toInt_ofInt_eq_self (by decide) valid.1 (by have := valid.2; omega)
  induction run with
  | @exit s r done =>
    obtain ⟨i,buf⟩ := s
    by_cases h : i < stop
    · cases read : buf[i]? <;> simp [writeSweep,h,read] at done
    · exact .exit (by simpa [storeStep,writeSweep,h] using done)
  | @more s t r step _ ih =>
    obtain ⟨i,buf⟩ := s
    by_cases h : i < stop
    · by_cases good : i < buf.length
      · simp [writeSweep,h,List.getElem?_eq_getElem good] at step
        subst t
        have safe : i < storeCap lang := by omega
        apply Run.more (t := .store i buf) (by simp [storeStep,h])
        apply Run.more (t := .advance i (buf.set i v)) (by simp [storeStep,good,value])
        exact .more (by simp [storeStep,safe,storeNextExact lang i safe]) ih
      · simp [writeSweep,h,List.getElem?_eq_none (by omega : buf.length ≤ i)] at step
    · simp [writeSweep,h] at step

def nativeFillMeaning (lang : ArrayLang) (m : FillMode) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int),
    fillDomain m xs lo hi → hi ≤ storeCap lang → fits32 v →
    Total (storeStep lang hi v) (.test lo xs) (changedOnly xs lo hi (fun _ _ => v)) ∧
    ∀ out, Run (writeSweep hi (fun _ _ => v)) (lo,xs) out ↔
      Run (storeStep lang hi v) (.test lo xs) out

theorem nativeFillSound (lang : ArrayLang) (m : FillMode) : nativeFillMeaning lang m := by
  intro xs lo hi v dom limit valid
  have sweep := sweepSound xs lo hi (fun _ _ => v) dom.1 dom.2.1
  obtain ⟨out,run⟩ := sweep.1
  have target := storeSimulation lang hi limit v valid run
  refine ⟨⟨⟨_,target⟩,?_⟩,?_⟩
  · intro result other
    rw [nativeUnique other target]
    exact sweep.2 _ run
  · intro result
    constructor
    · exact fun other => storeSimulation lang hi limit v valid other
    · intro other
      rw [nativeUnique other target]
      exact run

/- The source rule never uses List.set, bitvectors or a program counter. -/
def indexedNativeMeaning (lang : ArrayLang) (m : FillMode) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int), fillDomain m xs lo hi →
    hi ≤ storeCap lang → fits32 v → ∀ out,
    IndexedExec (fillBody hi v) lo xs out ↔ Run (storeStep lang hi v) (.test lo xs) out

theorem indexedNativeAgreement (lang : ArrayLang) (m : FillMode) : indexedNativeMeaning lang m := by
  intro xs lo hi v dom cap valid out
  exact (fillLowering lo hi v xs out).trans
    ((nativeFillSound lang m xs lo hi v dom cap valid).2 out)

def storeLength : StorePC → Nat
  | .test _ xs | .store _ xs | .advance _ xs => xs.length

def liveStep (v : Int) (s : StorePC) := storeStep .java (storeLength s) v s

theorem sameLength {s t : StorePC} {n : Nat} {v : Int}
    (move : storeStep .java n v s = some (.inl t)) : storeLength t = storeLength s := by
  cases s <;> simp only [storeStep] at move <;> split at move <;>
    cases move <;> simp [storeLength]

theorem cachedRun {s : StorePC} {n : Nat} {v : Int} {out : List Int}
    (len : storeLength s = n) (run : Run (storeStep .java n v) s out) :
    Run (liveStep v) s out := by
  induction run with
  | exit done => exact .exit (by simp [liveStep,len,done])
  | more move _ ih =>
    exact .more (by unfold liveStep; rw [len]; exact move) (ih ((sameLength move).trans len))

theorem cachedLengthSound (xs : List Int) (v : Int) (out : List Int)
    (limit : xs.length ≤ storeCap .java) (valid : fits32 v) :
    Run (storeStep .java xs.length v) (.test 0 xs) out ↔ Run (liveStep v) (.test 0 xs) out := by
  obtain ⟨result,run⟩ := (nativeFillSound .java .whole xs 0 xs.length v
    (by simp [fillDomain]) limit valid).1.1
  constructor
  · exact cachedRun rfl
  · intro live
    rw [nativeUnique live (cachedRun rfl run)]
    exact run

structure StoreStyle where
  exported : Bool
  conditional : Bool
  postIncrement : Bool
  bare : Bool
  utility : Bool
  cache : Bytes

def nativeFillTokens (lang : ArrayLang) (m : FillMode) (owner : Bytes) (f : FillNames)
    (style : StoreStyle) (assignment : List Bytes) : List Bytes :=
  let w := ascii
  let i := f.idx
  let xs := f.buf
  let start := if m == .interval then f.lo else w "0"
  let bounds := (if m == .interval then [f.lo] else []) ++ (if m == .whole then [] else [f.hi])
  let store := [xs,w "[",i,w "]"] ++ assignment ++ [f.val,w ";"]
  if lang == .rust then
    let limit := if m == .whole then [xs,w ".",w "len",w "(",w ")"] else [f.hi]
    let body := if style.conditional then
        [w "let",w "mut",i,w "=",start,w ";",w "while",i,w "<"] ++ limit ++
        [w "{"] ++ store ++ [i,w "+=",w "1",w ";"]
      else [w "for",i,w "in",start,w ".",w "."] ++ limit ++ [w "{"] ++ store
    (if style.exported then [w "pub"] else []) ++
      [w "fn",f.fn,w "(",xs,w ":",w "&",w "mut",w "[",w "i32",w "]",w ","] ++
      bounds.flatMap (fun n => [n,w ":",w "usize",w ","]) ++
      [f.val,w ":",w "i32",w ")",w "{"] ++ body ++ [w "}",w "}"]
  else
    let java := lang == .java
    let head := if java then
        (if style.utility then
          [w "public",w "final",w "class",owner,w "{",w "private",owner,w "(",w ")",w "{",w "}"]
        else [w "class",owner,w "{"]) ++ (if style.exported then [w "public"] else []) ++
        [w "static",w "void",f.fn,w "(",w "int",w "[",w "]",xs]
      else (if style.exported then [w "static"] else []) ++ [w "void",f.fn,w "(",w "int",w "*",xs]
    let limit := if m == .whole then [xs,w ".",w "length"] else [f.hi]
    let init := [w "int",i,w "=",start] ++
      (if style.cache.isEmpty then [] else [w ",",style.cache,w "="] ++ limit) ++ [w ";"]
    let limit := if style.cache.isEmpty then limit else [style.cache]
    let inc := if style.postIncrement then [i,w "++"] else [w "++",i]
    let body := if style.conditional then
        init ++ [w "while",w "(",i,w "<"] ++ limit ++ [w ")",w "{"] ++ store ++ inc ++ [w ";"]
      else [w "for",w "("] ++ init ++ [i,w "<"] ++ limit ++ [w ";"] ++ inc ++ [w ")"] ++
        (if style.bare then [] else [w "{"]) ++ store
    head ++ (bounds ++ [f.val]).flatMap (fun n => [w ",",w "int",n]) ++ [w ")",w "{"] ++
      body ++ (if style.bare then [] else [w "}"]) ++ [w "}"] ++ (if java then [w "}"] else [])

def storeRules (lang : ArrayLang) (m : FillMode) (f : FillNames) : List Bytes :=
  let lower := if m == .interval then f.lo ++ ascii " <= " else []
  let size := ascii "len(" ++ f.buf ++ ascii ")"
  if lang == .c || lang == .cpp then
    [ascii "0 <= " ++ lower ++ f.hi, ascii "writable(" ++ f.buf ++ ascii ", " ++ f.hi ++ ascii ")"]
  else
    (if lang == .java then [f.buf ++ ascii " != null"] else []) ++
    (if m == .whole then [] else
      [(if lang == .java then ascii "0 <= " else []) ++ lower ++ f.hi ++ ascii " <= " ++ size])

def storeClaim (m : FillMode) (f : FillNames) : Bytes :=
  let start := if m == .interval then f.lo else ascii "0"
  let stop := if m == .whole then ascii "len(" ++ f.buf ++ ascii ")" else f.hi
  f.buf ++ ascii " == fill_range(old(" ++ f.buf ++ ascii "), " ++ start ++
    ascii ", " ++ stop ++ ascii ", " ++ f.val ++ ascii ")"

/- Remove at most one complete ASCII Java documentation comment. Never
   join two tokens or allow Unicode escape processing inside a comment. -/
def afterFillDoc : Bytes → Option Bytes
  | [] => none
  | 42::47::rest => some rest
  | b::rest => if b == 92 || b > 126 || (b < 32 && ![9,10,13].contains b) then none
               else afterFillDoc rest

def fillSource (lang : ArrayLang) (source : Bytes) : Option (List Bytes) := do
  if lang != .java || !source.contains 47 then arrayTokens (source.length+1) source
  else
    let before := source.takeWhile (· != 47)
    let 47::42::42::body := source.drop before.length | none
    let rest ← afterFillDoc (42::body)
    guard (!rest.contains 47)
    arrayTokens (source.length+1) (before ++ [32] ++ rest)

def storeShape (lang : ArrayLang) (m : FillMode) (owner : Bytes) (f : FillNames)
    (style : StoreStyle) (source symbol : Bytes) (assignment : List Bytes) : Bool :=
  let dialect := match lang with
    | .c => AffineVC.Dialect.c
    | .cpp => .cpp
    | .java => .java
    | .rust => .rust
  let ids := [f.buf,f.idx] ++ fillArgs m f
  let reserved := ["old","fill_range","len","writable","result","i32","usize"]
  AffineVC.functionAllowed dialect f.fn && ids.all (AffineVC.bindingAllowed dialect) &&
    ids.eraseDups.length == ids.length &&
    !(ids.any fun n => reserved.any (fun k => n == ascii k)) &&
    (lang != .java || AffineVC.bindingAllowed dialect owner) &&
    (m != .whole || lang == .java || lang == .rust) &&
    (!style.bare || (lang == .java && !style.conditional)) &&
    (style.cache.isEmpty || (lang == .java && m == .whole && !style.conditional &&
      AffineVC.bindingAllowed dialect style.cache && !ids.contains style.cache)) &&
    (lang != .rust || (!style.postIncrement && (style.conditional ||
      (source.zip source.tail).any (fun p => p == (46,46))))) &&
    symbol == (if lang == .java then owner ++ [46] ++ f.fn else f.fn) &&
    (!style.utility || lang == .java) &&
    fillSource lang source == some (nativeFillTokens lang m owner f style assignment)

def storeAccept (lang : ArrayLang) (m : FillMode) (owner : Bytes) (f : FillNames)
    (style : StoreStyle) (source symbol claim : Bytes) (rules : List Bytes) : Bool :=
  storeShape lang m owner f style source symbol [ascii "="] &&
    rules == storeRules lang m f && claim == storeClaim m f

end AnyProof.Flow
