namespace AnyProof.Flow

/- The buffer is the same logical object before and after a write.
   A failed bounds check is a fault, never a successful no-op. -/
def writeSweep {E : Type} (stop : Nat) (update : Nat → E → E) :
    Step (Nat × List E) (List E) := fun (i,buf) => do
  if i < stop then
    let old ← buf[i]?
    return .inl (i+1,buf.set i (update i old))
  else return .inr buf

/- Big-step semantics for a guarded indexed assignment. The control state
   can include several locals. A source write is specified extensionally:
   one position changes, and every other lookup (including absence) agrees.
   An invalid access or an infinite loop has no terminating derivation. -/
structure IndexedBody (S E : Type) where
  guard : S → List E → Bool
  index : S → Nat
  value : S → E → E
  advance : S → S

inductive IndexedExec {S E : Type} (b : IndexedBody S E) : S → List E → List E → Prop where
  | stop {s xs} (done : b.guard s xs = false) : IndexedExec b s xs xs
  | write {s xs ys out old}
      (active : b.guard s xs = true) (read : xs[b.index s]? = some old)
      (effect : ∀ j : Nat, ys[j]? = if b.index s = j then some (b.value s old) else xs[j]?)
      (rest : IndexedExec b (b.advance s) ys out) : IndexedExec b s xs out

def lowerIndexed {S E : Type} (b : IndexedBody S E) :
    Step (S × List E) (List E) := fun (s,xs) => do
  if b.guard s xs then
    let old ← xs[b.index s]?
    return .inl (b.advance s,xs.set (b.index s) (b.value s old))
  else return .inr xs

theorem indexedTranslation {S E : Type} (b : IndexedBody S E) (state : S × List E) (out : List E) :
    IndexedExec b state.1 state.2 out ↔ Run (lowerIndexed b) state out := by
  constructor
  · obtain ⟨s,xs⟩ := state
    intro exec
    change IndexedExec b s xs out at exec
    induction exec with
    | stop done => exact .exit (by simp [lowerIndexed,done])
    | @write s xs ys out old active read effect _ ih =>
      have same : ys = xs.set (b.index s) (b.value s old) := by
        apply List.ext_getElem?
        intro j
        have bound : b.index s < xs.length := by
          apply Classical.byContradiction
          intro h
          simp [List.getElem?_eq_none (Nat.le_of_not_lt h)] at read
        simp [effect,List.getElem?_set,bound]
      subst ys
      exact .more (by simp [lowerIndexed,active,read]) ih
  · intro run
    induction run with
    | @exit state out done =>
      obtain ⟨s,xs⟩ := state
      cases h : b.guard s xs with
      | false =>
        simp [lowerIndexed,h] at done
        subst out
        exact .stop h
      | true => cases r : xs[b.index s]? <;> simp [lowerIndexed,h,r] at done
    | @more state t out step _ ih =>
      obtain ⟨s,xs⟩ := state
      cases h : b.guard s xs with
      | false => simp [lowerIndexed,h] at step
      | true =>
        by_cases bound : b.index s < xs.length
        · have r := List.getElem?_eq_getElem bound
          simp [lowerIndexed,h,r] at step
          subst t
          exact .write h r (by intro j; simp [List.getElem?_set,bound]) ih
        · simp [lowerIndexed,h,List.getElem?_eq_none (Nat.le_of_not_lt bound)] at step

def fillBody (hi : Nat) (v : Int) : IndexedBody Nat Int :=
  ⟨fun i _ => decide (i < hi), id, fun _ _ => v, Nat.succ⟩

theorem fillLowering (lo hi : Nat) (v : Int) (xs out : List Int) :
    IndexedExec (fillBody hi v) lo xs out ↔ Run (writeSweep hi (fun _ _ => v)) (lo,xs) out := by
  have same : lowerIndexed (fillBody hi v) = writeSweep hi (fun _ _ => v) := by
    funext ⟨i,buf⟩
    simp [lowerIndexed,fillBody,writeSweep]
  rw [← same]
  exact indexedTranslation _ (lo,xs) out

def changedOnly {E : Type} (original : List E) (lo hi : Nat) (update : Nat → E → E)
    (buf : List E) : Prop :=
  buf.length = original.length ∧ ∀ j : Nat,
    buf[j]? = if lo ≤ j ∧ j < hi then original[j]?.map (update j) else original[j]?

theorem sweepSound {E : Type} (original : List E) (lo hi : Nat) (update : Nat → E → E)
    (ordered : lo ≤ hi) (bound : hi ≤ original.length) :
    Total (writeSweep hi update) (lo,original) (changedOnly original lo hi update) := by
  apply invariantSound
    (inv := fun s => lo ≤ s.1 ∧ s.1 ≤ hi ∧ changedOnly original lo s.1 update s.2)
    (rank := fun s => hi-s.1)
  · rintro ⟨i,buf⟩ ⟨low,high,length,reads⟩
    change lo ≤ i at low
    change i ≤ hi at high
    change buf.length = original.length at length
    by_cases h : i < hi
    · have valid : i < buf.length := by omega
      simp only [writeSweep,h,if_true,List.getElem?_eq_getElem valid,Option.bind_some,
                 Option.bind_eq_bind,pure]
      refine ⟨⟨by omega,by omega,by simpa using length,?_⟩,by omega⟩
      intro j
      rw [List.getElem?_set]
      by_cases same : i = j
      · subst j
        have old := reads i
        simp only [Nat.lt_irrefl,and_false,if_false,List.getElem?_eq_getElem valid] at old
        rw [← old]
        simp [low,valid]
      · rw [if_neg same,reads j]
        have eq : (lo ≤ j ∧ j < i+1) ↔ (lo ≤ j ∧ j < i) := by omega
        simp only [eq]
    · have done : i = hi := by omega
      subst i
      simp [writeSweep]
      exact ⟨length,reads⟩
  · exact ⟨Nat.le_refl _,ordered,rfl,fun j => by simp [show ¬(lo ≤ j ∧ j < lo) by omega]⟩

inductive FillMode where
  | whole | leading | interval
  deriving BEq

def fillHeader (mode : FillMode) : Units :=
  let beginCode : Units := [(151,0),(116,1),(0,0),(0,0),(0,0),(0,0)]
  let call : Units := [(171,1),(0,0),(0,0),(0,0)]
  beginCode ++ (match mode with
    | .whole => [(116,3),(0,0),(0,0),(0,0),(0,0),(124,0)] ++ call ++ call
    | .leading => [(124,1)] ++ call
    | .interval => [(124,1),(124,2),(171,2),(0,0),(0,0),(0,0)]) ++ [(68,0)]

def fillSlot : FillMode → Nat
  | .whole => 1 | .leading => 2 | .interval => 3

def fillWords (mode : FillMode) : Units :=
  let v := fillSlot mode
  fillHeader mode ++ [(93,7),(0,0),(125,v+1),(124,v),(124,0),(124,v+1),
    (60,0),(0,0),(140,9),(4,0),(121,0)]

inductive FillCell where
  | ref | rangeFn | lenFn
  | value (x : Int)
  | cursor (i stop : Nat)
  | span (i stop : Nat)

open FillCell
abbrev FillState := Nat × List Int × Option Nat × List FillCell

/- One reference points to the input object throughout. The return
   carries the final contents and the Python None result. -/
def fillStep (mode : FillMode) (words : Units) (lo hi : Nat) (v : Int) :
    Step FillState (List Int × Option Int) := fun (pc,buf,localI,s) => do
  let (op,arg) ← words[pc]?
  let push := fun (next : Nat) (st : List FillCell) =>
    some (Sum.inl (next,buf,localI,st) : Sum FillState (List Int × Option Int))
  match op,arg,s with
  | 151,0,_ => push (pc+1) s
  | 116,1,_ => push (pc+5) (rangeFn::s)
  | 116,3,_ => push (pc+5) (lenFn::s)
  | 124,0,_ => push (pc+1) (ref::s)
  | 124,k,_ =>
    if k = fillSlot mode then push (pc+1) (value v::s)
    else if k = fillSlot mode + 1 then push (pc+1) (value (← localI)::s)
    else if k = 1 && mode == .interval then push (pc+1) (value lo::s)
    else if k = fillSlot mode - 1 then push (pc+1) (value hi::s)
    else none
  | 171,1,ref::lenFn::tail => push (pc+4) (value buf.length::tail)
  | 171,1,value n::rangeFn::tail => push (pc+4) (span 0 n.toNat::tail)
  | 171,2,value n::value m::rangeFn::tail => push (pc+4) (span m.toNat n.toNat::tail)
  | 68,0,span i n::tail => push (pc+1) (cursor i n::tail)
  | 93,k,cursor i n::tail =>
    if i < n then push (pc+2) (value i::cursor (i+1) n::tail)
    else
      guard (words[pc+2+k]? == some (4,0))
      push (pc+3+k) tail
  | 125,k,value j::tail =>
    guard (k == fillSlot mode + 1)
    return .inl (pc+1,buf,some j.toNat,tail)
  | 60,0,value j::ref::value x::tail =>
    guard (0 ≤ j ∧ j.toNat < buf.length)
    return .inl (pc+2,buf.set j.toNat x,localI,tail)
  | 140,k,_ =>
    guard (k ≤ pc+1)
    push (pc+1-k) s
  | 121,0,[] => return .inr (buf,none)
  | _,_,_ => none

def fillMachine (m : FillMode) := fillStep m (fillWords m)

def fillHead (m : FillMode) (i hi : Nat) (buf : List Int) (prior : Option Nat) : FillState :=
  ((fillHeader m).length,buf,prior,[cursor i hi])

theorem fillSimulation (m : FillMode) (lo hi : Nat) (v : Int) {state : Nat × List Int}
    {out : List Int} (run : Run (writeSweep hi (fun _ _ => v)) state out) (prior : Option Nat) :
    Run (fillMachine m lo hi v) (fillHead m state.1 hi state.2 prior) (out,none) := by
  induction run generalizing prior with
  | @exit s r stop =>
    obtain ⟨i,buf⟩ := s
    by_cases h : i < hi
    · cases get : buf[i]? <;> simp [writeSweep,h,get] at stop
    · simp [writeSweep,h] at stop
      subst r
      apply Run.more (t := ((fillHeader m).length+10,buf,prior,[]))
      · cases m <;> simp [fillMachine,fillHead,fillStep,fillWords,fillHeader,h,guard]
      · cases m <;> exact .exit rfl
  | @more s t r step _ ih =>
    obtain ⟨i,buf⟩ := s
    by_cases h : i < hi
    · by_cases valid : i < buf.length
      · simp [writeSweep,h,List.getElem?_eq_getElem valid] at step
        subst t
        have tail := ih (some i)
        let pc := (fillHeader m).length
        have enter : fillMachine m lo hi v (fillHead m i hi buf prior) =
            some (.inl (pc+2,buf,prior,[value i,cursor (i+1) hi])) := by
          cases m <;> simp [fillMachine,fillHead,fillStep,fillWords,fillHeader,h,pc]
        have store : fillMachine m lo hi v
            (pc+6,buf,some i,[value i,ref,value v,cursor (i+1) hi]) =
            some (.inl (pc+8,buf.set i v,some i,[cursor (i+1) hi])) := by
          cases m <;> simp [fillMachine,fillStep,fillWords,fillHeader,guard,valid,pc]
        cases m <;> exact .more enter (.more rfl (.more rfl (.more rfl (.more rfl
          (.more store (.more rfl tail))))))
      · simp [writeSweep,h,List.getElem?_eq_none (by omega : buf.length ≤ i)] at step
    · simp [writeSweep,h] at step

def fillDomain (m : FillMode) (xs : List Int) (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ hi ≤ xs.length ∧ match m with
    | .whole => lo = 0 ∧ hi = xs.length
    | .leading => lo = 0
    | .interval => True

def fillCorrespondence (m : FillMode) (words : Units) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int), fillDomain m xs lo hi →
    let machine := fillStep m words lo hi v
    let start : FillState := (0,xs,none,[])
    Total machine start (fun out => out.2 = none ∧ changedOnly xs lo hi (fun _ _ => v) out.1) ∧
    ∀ out, IndexedExec (fillBody hi v) lo xs out ↔ Run machine start (out,none)

theorem fillSound (m : FillMode) : fillCorrespondence m (fillWords m) := by
  intro xs lo hi v dom
  obtain ⟨ordered,bound,mode⟩ := dom
  have source := sweepSound xs lo hi (fun _ _ => v) ordered bound
  obtain ⟨out,run⟩ := source.1
  have loop := fillSimulation m lo hi v run none
  have target : Run (fillMachine m lo hi v) (0,xs,none,[]) (out,none) := by
    cases m with
    | interval => exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl loop)))))
    | leading =>
      change lo = 0 at mode
      subst lo
      exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl loop))))
    | whole =>
      change lo = 0 ∧ hi = xs.length at mode
      obtain ⟨rfl,rfl⟩ := mode
      exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl loop))))))
  refine ⟨⟨⟨_,target⟩,?_⟩,?_⟩
  · intro result other
    rw [uniqueExecution other target]
    exact ⟨rfl,source.2 _ run⟩
  · intro result
    rw [fillLowering]
    constructor
    · intro other
      rw [uniqueExecution other run]
      exact target
    · intro other
      rw [(Prod.mk.inj (uniqueExecution other target)).1]
      exact run

structure FillNames where
  fn : Bytes
  buf : Bytes
  lo : Bytes
  hi : Bytes
  val : Bytes
  idx : Bytes

def fillArgs (m : FillMode) (f : FillNames) : List Bytes :=
  match m with
  | .whole => [f.val]
  | .leading => [f.hi,f.val]
  | .interval => [f.lo,f.hi,f.val]

def fillText (m : FillMode) (f : FillNames) (annotated : Bool) : Bytes :=
  let args := (fillArgs m f).flatMap (fun n => ascii ", " ++ n ++ ascii ": int")
  let spanText := match m with
    | .whole => ascii "len(" ++ f.buf ++ ascii ")"
    | .leading => f.hi
    | .interval => f.lo ++ ascii ", " ++ f.hi
  ascii "def " ++ f.fn ++ ascii "(" ++ f.buf ++ ascii ": list[int]" ++ args ++
    (if annotated then ascii ") -> None:" else ascii "):") ++ ascii "\n    for " ++
    f.idx ++ ascii " in range(" ++ spanText ++ ascii "):\n        " ++
    f.buf ++ ascii "[" ++ f.idx ++ ascii "] = " ++ f.val

def fillRules (m : FillMode) (f : FillNames) : List Bytes :=
  let bounds := match m with
    | .whole => []
    | .leading => [ascii "0 <= " ++ f.hi ++ ascii " <= len(" ++ f.buf ++ ascii ")"]
    | .interval => [ascii "0 <= " ++ f.lo ++ ascii " <= " ++ f.hi ++ ascii " <= len(" ++ f.buf ++ ascii ")"]
  [exactType f.buf] ++ (fillArgs m f).map (fun n => ascii "type(" ++ n ++ ascii ") is int") ++ bounds

def fillClaim (m : FillMode) (f : FillNames) : Bytes :=
  let lo := if m == .interval then f.lo else ascii "0"
  let hi := if m == .whole then ascii "len(" ++ f.buf ++ ascii ")" else f.hi
  ascii "result is None and len(" ++ f.buf ++ ascii ") == len(old(" ++ f.buf ++
    ascii ")) and all(" ++ f.buf ++ ascii "[j] == (" ++ f.val ++ ascii " if " ++ lo ++
    ascii " <= j < " ++ hi ++ ascii " else old(" ++ f.buf ++ ascii ")[j]) for j in range(len(" ++
    f.buf ++ ascii ")))"

def fillAccept (m : FillMode) (f : FillNames) (annotated : Bool) (src symbol claim : Bytes)
    (rules locals globals : List Bytes) (constants : List (Option Int)) (words : Units) : Bool :=
  let text := fillText m f annotated
  let ids := f.fn :: locals
  symbol == f.fn && ids.all identifier && ids.eraseDups.length == ids.length &&
    !(([f.fn,f.buf] ++ fillArgs m f).contains (ascii "j")) &&
    !(ids.any fun n => ["range","len","int","list","old","result","type","all"].any
      (fun k => n == ascii k)) &&
    locals == [f.buf] ++ fillArgs m f ++ [f.idx] &&
    globals == (if m == .whole then [ascii "range",ascii "len"] else [ascii "range"]) &&
    constants == [none] && words == fillWords m &&
    (src == text || src == text ++ [10]) && rules == fillRules m f && claim == fillClaim m f

end AnyProof.Flow
