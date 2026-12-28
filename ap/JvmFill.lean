namespace AnyProof.Flow

inductive FillLayout where
  | cached | live | leading | interval
  deriving BEq

def FillLayout.mode : FillLayout → FillMode
  | .cached | .live => .whole
  | .leading => .leading
  | .interval => .interval

def FillLayout.code : FillLayout → Bytes
  | .cached => [3,61,42,190,62,28,29,162,0,13,42,28,27,79,132,2,1,167,255,244,177]
  | .live => [3,61,28,42,190,162,0,13,42,28,27,79,132,2,1,167,255,243,177]
  | .leading => [3,62,29,27,162,0,13,42,29,28,79,132,3,1,167,255,244,177]
  | .interval => [27,54,4,21,4,28,162,0,14,42,21,4,29,79,132,4,1,167,255,242,177]

def FillLayout.header : FillLayout → String × Nat × Nat × Nat
  | .cached => ("([II)V",4,5,14)
  | .live => ("([II)V",3,2,15)
  | .leading => ("([III)V",4,2,14)
  | .interval => ("([IIII)V",5,3,16)

/- Closed javac -g:none images. Reject extra members, exception handlers,
   unexpected stack maps and trailing data. No class loading is needed. -/
def decodeStore (stack extra : Nat) (layout : FillLayout) (image owner fn : Bytes) (pub cond utility : Bool) : Option Bytes := do
  let (desc,locals,entry,delta) := layout.header
  let 202::254::186::190::0::0::0::ver::0::n::bs := image | none
  guard (52 ≤ ver && ver ≤ 67 && 1 < n && n ≤ 64)
  let (p,tail) ← readPool (n-1) bs
  let 0::access::0::self::0::base::0::0::0::0::0::2::methods := tail | none
  guard (access == (if utility then 49 else 32))
  guard (readClass p self == some owner && readClass p base == some (ascii "java/lang/Object"))
  let 0::ctorFlags::0::init::0::unit::afterInit := methods | none
  guard (ctorFlags == (if utility then 2 else 0))
  guard (readUtf p init == some (ascii "<init>") && readUtf p unit == some (ascii "()V"))
  let ([(ctor,[0,1,0,1,0,0,0,5,42,183,0,target,177,0,0,0,0])],rest) ← attributes p afterInit | none
  guard (ctor == ascii "Code")
  objectInit p target
  let 0::flags::0::method::0::ty::afterFn := rest | none
  guard (flags == (if pub then 9 else 8))
  guard (readUtf p method == some fn && readUtf p ty == some (ascii desc))
  let ([(attr,body)],[0,0]) ← attributes p afterFn | none
  let 0::depth::0::slots::0::0::0::size::data := body | none
  guard (attr == ascii "Code" && slots == locals && depth == stack)
  let 0::0::nested := data.drop size | none
  let ([(tag,map)],[]) ← attributes p nested | none
  let delta := delta + extra
  let frames := if layout == .cached then [0,2,253,0,5,1,1,249,0,delta]
    else [0,2,252,0,entry,1] ++ (if cond then [delta] else [250,0,delta])
  guard (tag == ascii "StackMapTable" && map == frames)
  return data.take size

def decodeFill := decodeStore 3 0

/- Only one non-null reference exists. Writes update its heap object.
   The signed value and nonnegative index slots have distinct types. -/
inductive Cell where
  | array | idx (n : Nat) | val (v : Int) | empty
open Cell
abbrev FillVM := Nat × List Int × List Cell × List Cell

def fillJStep (code : Bytes) : Step FillVM (List Int) :=
  fun (pc,xs,locals,s) => do
    let op ← code[pc]?
    let next := fun (k : Nat) (stack : List Cell) =>
      some (Sum.inl (pc+k,xs,locals,stack) : Sum FillVM (List Int))
    match op,s with
    | 3,_ => next 1 (idx 0 :: s)
    | 42,_ => next 1 ((← locals[0]?) :: s)
    | 190,array :: tail => next 1 (idx xs.length :: tail)
    | 21,_ => next 2 ((← locals[← code[pc+1]?]?) :: s)
    | 27,_ | 28,_ | 29,_ => next 1 ((← locals[op-26]?) :: s)
    | 54,x :: tail => return .inl (pc+2,xs,locals.set (← code[pc+1]?) x,tail)
    | 61,x :: tail | 62,x :: tail => return .inl (pc+1,xs,locals.set (op-59) x,tail)
    | 162,idx stop :: idx i :: tail =>
      let jump := 256 * (← code[pc+1]?) + (← code[pc+2]?)
      next (if i < stop then 3 else jump) tail
    | 79,val v :: idx i :: array :: tail =>
      if i < xs.length then return .inl (pc+1,xs.set i v,locals,tail) else none
    | 132,_ =>
      let j ← code[pc+1]?
      let idx i ← locals[j]? | none
      guard (code[pc+2]? == some 1)
      if i < 2147483647 then return .inl (pc+3,xs,locals.set j (idx (i+1)),s) else none
    | 167,_ =>
      let back := 65536 - (256 * (← code[pc+1]?) + (← code[pc+2]?))
      guard (back ≤ pc)
      return .inl (pc-back,xs,locals,s)
    | 177,[] => return .inr xs
    | _,_ => none

def FillLayout.start (lo hi : Nat) (v : Int) : FillLayout → List Cell
  | .cached => [array,val v,empty,empty]
  | .live => [array,val v,empty]
  | .leading => [array,idx hi,val v,empty]
  | .interval => [array,idx lo,idx hi,val v,empty]

def FillLayout.loop (lo hi i : Nat) (v : Int) (xs : List Int) : FillLayout → FillVM
  | .cached => (5,xs,[array,val v,idx i,idx hi],[])
  | .live => (2,xs,[array,val v,idx i],[])
  | .leading => (2,xs,[array,idx hi,val v,idx i],[])
  | .interval => (3,xs,[array,idx lo,idx hi,val v,idx i],[])

theorem fillBranch (l : FillLayout) (lo hi i : Nat) (v : Int) (xs : List Int)
    (len : l = .live → xs.length = hi) (done : ¬ i < hi) :
    Run (fillJStep l.code) (l.loop lo hi i v xs) xs := by
  cases l with
  | cached =>
    refine .more rfl (.more rfl (.more ?_ (.exit (s := (20,xs,[array,val v,idx i,idx hi],[])) rfl)))
    · change some (Sum.inl (7 + (if i < hi then 3 else 13),xs,_,[])) = _
      rw [if_neg done]
  | live =>
    have size := len rfl
    refine .more rfl (.more rfl (.more rfl (.more ?_ (.exit (s := (18,xs,[array,val v,idx i],[])) rfl))))
    · change some (Sum.inl (5 + (if i < xs.length then 3 else 13),xs,_,[])) = _
      rw [size, if_neg done]
  | leading =>
    refine .more rfl (.more rfl (.more ?_ (.exit (s := (17,xs,[array,idx hi,val v,idx i],[])) rfl)))
    · change some (Sum.inl (4 + (if i < hi then 3 else 13),xs,_,[])) = _
      rw [if_neg done]
  | interval =>
    refine .more rfl (.more rfl (.more ?_ (.exit (s := (20,xs,[array,idx lo,idx hi,val v,idx i],[])) rfl)))
    · change some (Sum.inl (6 + (if i < hi then 3 else 14),xs,_,[])) = _
      rw [if_neg done]

set_option maxHeartbeats 1200000 in
theorem fillIteration (l : FillLayout) (lo hi i : Nat) (v : Int) (xs out : List Int)
    (len : l = .live → xs.length = hi) (go : i < hi) (safe : i < xs.length)
    (width : i < 2147483647)
    (tail : Run (fillJStep l.code) (l.loop lo hi (i+1) v (xs.set i v)) out) :
    Run (fillJStep l.code) (l.loop lo hi i v xs) out := by
  cases l with
  | cached =>
    refine .more rfl (.more rfl (.more (t := (10,xs,[array,val v,idx i,idx hi],[])) ?_ (.more rfl (.more rfl (.more rfl (.more (t := (14,xs.set i v,[array,val v,idx i,idx hi],[])) ?_ (.more (t := (17,xs.set i v,[array,val v,idx (i+1),idx hi],[])) ?_ (.more rfl tail))))))))
    · change some (Sum.inl (7 + (if i < hi then 3 else 13),xs,_,[])) = _
      rw [if_pos go]
    · change (if i < xs.length then some (Sum.inl (14,xs.set i v,[array,val v,idx i,idx hi],[])) else none) = _
      rw [if_pos safe]
    · change (if i < 2147483647 then some (Sum.inl (17,xs.set i v,[array,val v,idx (i+1),idx hi],[])) else none) = _
      rw [if_pos width]
  | live =>
    have size := len rfl
    refine .more rfl (.more rfl (.more rfl (.more (t := (8,xs,[array,val v,idx i],[])) ?_ (.more rfl (.more rfl (.more rfl (.more (t := (12,xs.set i v,[array,val v,idx i],[])) ?_ (.more (t := (15,xs.set i v,[array,val v,idx (i+1)],[])) ?_ (.more rfl tail)))))))))
    · change some (Sum.inl (5 + (if i < xs.length then 3 else 13),xs,_,[])) = _
      rw [size, if_pos go]
    · change (if i < xs.length then some (Sum.inl (12,xs.set i v,[array,val v,idx i],[])) else none) = _
      rw [if_pos safe]
    · change (if i < 2147483647 then some (Sum.inl (15,xs.set i v,[array,val v,idx (i+1)],[])) else none) = _
      rw [if_pos width]
  | leading =>
    refine .more rfl (.more rfl (.more (t := (7,xs,[array,idx hi,val v,idx i],[])) ?_ (.more rfl (.more rfl (.more rfl (.more (t := (11,xs.set i v,[array,idx hi,val v,idx i],[])) ?_ (.more (t := (14,xs.set i v,[array,idx hi,val v,idx (i+1)],[])) ?_ (.more rfl tail))))))))
    · change some (Sum.inl (4 + (if i < hi then 3 else 13),xs,_,[])) = _
      rw [if_pos go]
    · change (if i < xs.length then some (Sum.inl (11,xs.set i v,[array,idx hi,val v,idx i],[])) else none) = _
      rw [if_pos safe]
    · change (if i < 2147483647 then some (Sum.inl (14,xs.set i v,[array,idx hi,val v,idx (i+1)],[])) else none) = _
      rw [if_pos width]
  | interval =>
    refine .more rfl (.more rfl (.more (t := (9,xs,[array,idx lo,idx hi,val v,idx i],[])) ?_ (.more rfl (.more rfl (.more rfl (.more (t := (14,xs.set i v,[array,idx lo,idx hi,val v,idx i],[])) ?_ (.more (t := (17,xs.set i v,[array,idx lo,idx hi,val v,idx (i+1)],[])) ?_ (.more rfl tail))))))))
    · change some (Sum.inl (6 + (if i < hi then 3 else 14),xs,_,[])) = _
      rw [if_pos go]
    · change (if i < xs.length then some (Sum.inl (14,xs.set i v,[array,idx lo,idx hi,val v,idx i],[])) else none) = _
      rw [if_pos safe]
    · change (if i < 2147483647 then some (Sum.inl (17,xs.set i v,[array,idx lo,idx hi,val v,idx (i+1)],[])) else none) = _
      rw [if_pos width]

theorem fillLift (l : FillLayout) (lo hi : Nat) (v : Int) {s : Nat × List Int} {out : List Int}
    (limit : hi ≤ 2147483647) (len : l = .live → s.2.length = hi)
    (run : Run (writeSweep hi (fun _ _ => v)) s out) :
    Run (fillJStep l.code) (l.loop lo hi s.1 v s.2) out := by
  induction run with
  | @exit s r done =>
    obtain ⟨i,xs⟩ := s
    by_cases h : i < hi
    · cases read : xs[i]? <;> simp [writeSweep,h,read] at done
    · simp [writeSweep,h] at done
      subst r
      exact fillBranch l lo hi i v xs len h
  | @more s t r step _ ih =>
    obtain ⟨i,xs⟩ := s
    by_cases h : i < hi
    · by_cases good : i < xs.length
      · simp [writeSweep,h,List.getElem?_eq_getElem good] at step
        subst t
        exact fillIteration l lo hi i v xs r len h good (by omega)
          (ih (by intro e; simpa using len e))
      · simp [writeSweep,h,List.getElem?_eq_none (by omega : xs.length ≤ i)] at step
    · simp [writeSweep,h] at step

def FillClassMeaning (l : FillLayout) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int),
    fillDomain l.mode xs lo hi → xs.length ≤ 2147483647 → fits32 v →
    Total (fillJStep l.code) (0,xs,l.start lo hi v,[]) (changedOnly xs lo hi (fun _ _ => v)) ∧
    ∀ out, Run (storeStep .java hi v) (.test lo xs) out ↔
      Run (fillJStep l.code) (0,xs,l.start lo hi v,[]) out

theorem fillAgreement (l : FillLayout) : FillClassMeaning l := by
  intro xs lo hi v dom size valid
  have limit := Nat.le_trans dom.2.1 size
  obtain ⟨source,equiv⟩ := nativeFillSound .java l.mode xs lo hi v dom limit valid
  obtain ⟨out,run⟩ := source.1
  have loop := fillLift l lo hi v limit (s := (lo,xs))
    (by intro e; subst l; exact dom.2.2.2.symm) ((equiv out).mpr run)
  have exec : Run (fillJStep l.code) (0,xs,l.start lo hi v,[]) out := by
    cases l with
    | interval => exact .more rfl (.more rfl loop)
    | leading =>
      have h : lo = 0 := dom.2.2
      subst lo
      exact .more rfl (.more rfl loop)
    | live =>
      have h : lo = 0 := dom.2.2.1
      subst lo
      exact .more rfl (.more rfl loop)
    | cached =>
      have h : lo = 0 := dom.2.2.1
      have k : hi = xs.length := dom.2.2.2
      subst lo; subst hi
      exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl loop))))
  refine ⟨⟨⟨_,exec⟩,?_⟩,?_⟩
  · intro result other
    rw [nativeUnique other exec]
    exact source.2 _ run
  · intro result
    constructor
    · intro other
      rw [nativeUnique other run]
      exact exec
    · intro other
      rw [nativeUnique other exec]
      exact run

end AnyProof.Flow
