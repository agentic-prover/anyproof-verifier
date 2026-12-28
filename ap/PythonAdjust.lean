namespace AnyProof.Flow
open FillCell

/- CPython 3.12, exact built-in integers and list. The two spellings use
   distinct stack protocols even when the arithmetic result is the same. -/
inductive PyAdjust where
  | add | sub | mul | floorDiv | remainder

def PyAdjust.eval (op : PyAdjust) (x v : Int) : Int :=
  match op with
  | .add => x + v
  | .sub => x - v
  | .mul => x * v
  | .floorDiv => x.fdiv v
  | .remainder => x.fmod v

def PyAdjust.divides : PyAdjust → Bool
  | .floorDiv | .remainder => true
  | _ => false

def PyAdjust.valid (op : PyAdjust) (v : Int) : Prop :=
  op.divides = true → v ≠ 0

def PyAdjust.code (op : PyAdjust) (aug : Bool) : Nat :=
  (match op with | .add => 0 | .sub => 10 | .mul => 5 | .floorDiv => 2 | .remainder => 6) + if aug then 13 else 0

def pyUpdateWords (m : FillMode) (op : PyAdjust) (aug : Bool) : Units :=
  let v := fillSlot m
  let arg := op.code aug
  fillHeader m ++ (if aug then
    [(93,15),(0,0),(125,v+1),(124,0),(124,v+1),(120,2),(120,2),(25,0),(0,0),
     (124,v),(122,arg),(0,0),(99,3),(99,2),(60,0),(0,0),(140,17),(4,0),(121,0)]
  else
    [(93,13),(0,0),(125,v+1),(124,0),(124,v+1),(25,0),(0,0),(124,v),(122,arg),
     (0,0),(124,0),(124,v+1),(60,0),(0,0),(140,15),(4,0),(121,0)])

/- The machine uses Euclidean division with a positive divisor. Normalize
   both signs together and restore the divisor's sign on the remainder. -/
def pyQuot (x v : Int) := if v < 0 then (-x) / (-v) else x / v
def pyRem (x v : Int) := if v < 0 then -((-x) % (-v)) else x % v

theorem pyDivModExact (x v : Int) :
    pyQuot x v = x.fdiv v ∧ pyRem x v = x.fmod v := by
  by_cases h : v < 0
  · have pos : 0 ≤ -v := by omega
    simp only [pyQuot,pyRem,if_pos h,← Int.fdiv_eq_ediv_of_nonneg _ pos,
      ← Int.fmod_eq_emod_of_nonneg _ pos,Int.neg_fdiv_neg,Int.neg_fmod_neg,Int.neg_neg,and_self]
  · have pos : 0 ≤ v := by omega
    simp [pyQuot,pyRem,h,Int.fdiv_eq_ediv_of_nonneg _ pos,Int.fmod_eq_emod_of_nonneg _ pos]

def pyBinary (arg : Nat) (x y : Int) : Option Int :=
  match arg with
  | 0 | 13 => some (x + y)
  | 10 | 23 => some (x - y)
  | 5 | 18 => some (x * y)
  | 2 | 15 => if y = 0 then none else some (pyQuot x y)
  | 6 | 19 => if y = 0 then none else some (pyRem x y)
  | _ => none

theorem pyBinaryExact (op : PyAdjust) (aug : Bool) (x y : Int) (valid : op.valid y) :
    pyBinary (op.code aug) x y = some (op.eval x y) := by
  cases op <;> cases aug <;> first | rfl | (
    have nz : y ≠ 0 := valid rfl
    simp [PyAdjust.code,PyAdjust.eval,pyBinary,nz,(pyDivModExact x y).1,(pyDivModExact x y).2])

theorem pyDivModLaw (x v : Int) (nz : v ≠ 0) :
    x = pyRem x v + v * pyQuot x v ∧
    (if 0 < v then 0 ≤ pyRem x v ∧ pyRem x v < v else v < pyRem x v ∧ pyRem x v ≤ 0) := by
  rw [(pyDivModExact x v).1, (pyDivModExact x v).2]
  refine ⟨(Int.fmod_add_mul_fdiv x v).symm, ?_⟩
  split
  · exact ⟨Int.fmod_nonneg_of_pos x (by omega), Int.fmod_lt_of_pos x (by omega)⟩
  · have pos : 0 < -v := by omega
    have lower := Int.fmod_nonneg_of_pos (-x) pos
    have upper := Int.fmod_lt_of_pos (-x) pos
    rw [Int.neg_fmod_neg] at lower upper
    omega

/- An empty range cannot reach BINARY_OP, even when the divisor is zero. -/
def pyDomain (op : PyAdjust) (lo hi : Nat) (v : Int) : Prop :=
  op.divides = true → v ≠ 0 ∨ lo = hi

theorem pyDomainExact (op : PyAdjust) (aug : Bool) (lo hi : Nat) (v : Int)
    (ordered : lo ≤ hi) :
    pyDomain op lo hi v ↔
      ∀ i, lo ≤ i → i < hi → ∀ x, pyBinary (op.code aug) x v = some (op.eval x v) := by
  constructor
  · intro dom i start stop x
    exact pyBinaryExact op aug x v (fun div => (dom div).resolve_right (by omega))
  · intro steps div
    by_cases eq : lo = hi
    · exact Or.inr eq
    left
    intro zero
    have first := steps lo (by omega) (by omega) 0
    subst v
    cases op <;> cases aug <;> simp [PyAdjust.divides,PyAdjust.code,pyBinary] at div first

def pyUpdateStep (m : FillMode) (words : Units) (lo hi : Nat) (v : Int) :
    Step FillState (List Int × Option Int) := fun (pc,buf,localI,s) => do
  let (ins,arg) ← words[pc]?
  let push := fun (size : Nat) (st : List FillCell) =>
    some (Sum.inl (pc+size,buf,localI,st) : Sum FillState (List Int × Option Int))
  match ins,arg,s with
  | 120,2,a::b::tail => push 1 (b::a::b::tail)
  | 99,3,a::b::c::tail => push 1 (c::b::a::tail)
  | 99,2,a::b::tail => push 1 (b::a::tail)
  | 25,0,value j::ref::tail =>
    guard (0 ≤ j)
    let x ← buf[j.toNat]?
    push 2 (value x::tail)
  | 122,k,value y::value x::tail => push 2 (value (← pyBinary k x y)::tail)
  | _,_,_ => fillStep m words lo hi v (pc,buf,localI,s)

def pyUpdateMachine (m : FillMode) (op : PyAdjust) (aug : Bool) :=
  pyUpdateStep m (pyUpdateWords m op aug)

theorem pyIteration (m : FillMode) (op : PyAdjust) (aug : Bool) (lo hi i : Nat) (v : Int)
    (prior : Option Nat) (buf out : List Int) (active : i < hi) (valid : i < buf.length) (ok : op.valid v)
    (tail : Run (pyUpdateMachine m op aug lo hi v)
      (fillHead m (i+1) hi (buf.set i (op.eval buf[i] v)) (some i)) (out,none)) :
    Run (pyUpdateMachine m op aug lo hi v) (fillHead m i hi buf prior) (out,none) := by
  let pc := (fillHeader m).length
  let iter := cursor (i+1) hi
  let machine := pyUpdateMachine m op aug lo hi v
  have enter : machine (fillHead m i hi buf prior) =
      some (.inl (pc+2,buf,prior,[value i,iter])) := by
    cases m <;> cases aug <;> simp [machine,pyUpdateMachine,pyUpdateStep,fillHead,fillStep,
      pyUpdateWords,fillHeader,active,pc,iter]
  cases aug
  · have read : machine (pc+5,buf,some i,[value i,ref,iter]) =
        some (.inl (pc+7,buf,some i,[value buf[i],iter])) := by
      cases m <;> simp [machine,pyUpdateMachine,pyUpdateStep,pyUpdateWords,fillHeader,pc,
        guard,List.getElem?_eq_getElem valid]
    have arithmetic : machine (pc+8,buf,some i,[value v,value buf[i],iter]) =
        some (.inl (pc+10,buf,some i,[value (op.eval buf[i] v),iter])) := by
      cases m <;> simp [machine,pyUpdateMachine,pyUpdateStep,pyUpdateWords,fillHeader,pc,pyBinaryExact op _ _ v ok]
    have store : machine (pc+12,buf,some i,[value i,ref,value (op.eval buf[i] v),iter]) =
        some (.inl (pc+14,buf.set i (op.eval buf[i] v),some i,[iter])) := by
      cases m <;> simp [machine,pyUpdateMachine,pyUpdateStep,fillStep,pyUpdateWords,fillHeader,pc,guard,valid]
    cases m <;> exact .more enter (.more rfl (.more rfl (.more rfl (.more read (.more rfl
      (.more arithmetic (.more rfl (.more rfl (.more store (.more rfl tail))))))))))
  · have read : machine (pc+7,buf,some i,[value i,ref,value i,ref,iter]) =
        some (.inl (pc+9,buf,some i,[value buf[i],value i,ref,iter])) := by
      cases m <;> simp [machine,pyUpdateMachine,pyUpdateStep,pyUpdateWords,fillHeader,pc,
        guard,List.getElem?_eq_getElem valid]
    have arithmetic : machine (pc+10,buf,some i,[value v,value buf[i],value i,ref,iter]) =
        some (.inl (pc+12,buf,some i,[value (op.eval buf[i] v),value i,ref,iter])) := by
      cases m <;> simp [machine,pyUpdateMachine,pyUpdateStep,pyUpdateWords,fillHeader,pc,pyBinaryExact op _ _ v ok]
    have store : machine (pc+14,buf,some i,[value i,ref,value (op.eval buf[i] v),iter]) =
        some (.inl (pc+16,buf.set i (op.eval buf[i] v),some i,[iter])) := by
      cases m <;> simp [machine,pyUpdateMachine,pyUpdateStep,fillStep,pyUpdateWords,fillHeader,pc,guard,valid]
    cases m <;> exact .more enter (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl
      (.more read (.more rfl (.more arithmetic (.more rfl (.more rfl (.more store (.more rfl tail))))))))))))

theorem pyUpdateSimulation (m : FillMode) (op : PyAdjust) (aug : Bool) (lo hi : Nat)
    (v : Int) {state : Nat × List Int} {out : List Int}
    (run : Run (writeSweep hi (fun _ x => op.eval x v)) state out) (prior : Option Nat)
    (safe : state.1 < hi → op.valid v) :
    Run (pyUpdateMachine m op aug lo hi v) (fillHead m state.1 hi state.2 prior) (out,none) := by
  induction run generalizing prior with
  | @exit s r stop =>
    obtain ⟨i,buf⟩ := s
    by_cases h : i < hi
    · cases get : buf[i]? <;> simp [writeSweep,h,get] at stop
    · simp [writeSweep,h] at stop
      subst r
      apply Run.more (t := ((fillHeader m).length + (if aug then 18 else 16),buf,prior,[]))
      · cases m <;> cases aug <;> simp [pyUpdateMachine,pyUpdateStep,fillHead,fillStep,
          pyUpdateWords,fillHeader,h,guard]
      · cases m <;> cases aug <;> exact .exit rfl
  | @more s t r step _ ih =>
    obtain ⟨i,buf⟩ := s
    by_cases h : i < hi
    · by_cases valid : i < buf.length
      · simp [writeSweep,h,List.getElem?_eq_getElem valid] at step
        subst t
        exact pyIteration m op aug lo hi i v prior buf r h valid (safe h) (ih (some i) (fun _ => safe h))
      · simp [writeSweep,h,List.getElem?_eq_none (by omega : buf.length ≤ i)] at step
    · simp [writeSweep,h] at step

def pyUpdateBody (op : PyAdjust) (hi : Nat) (v : Int) : IndexedBody Nat Int :=
  ⟨fun i _ => decide (i < hi), id, fun _ x => op.eval x v, Nat.succ⟩

def pyUpdateCorrespondence (m : FillMode) (op : PyAdjust) (words : Units) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int), fillDomain m xs lo hi →
    pyDomain op lo hi v →
    let machine := pyUpdateStep m words lo hi v
    let start : FillState := (0,xs,none,[])
    Total machine start (fun out => out.2 = none ∧ changedOnly xs lo hi (fun _ x => op.eval x v) out.1) ∧
    ∀ out, IndexedExec (pyUpdateBody op hi v) lo xs out ↔ Run machine start (out,none)

theorem pyUpdateSound (m : FillMode) (op : PyAdjust) (aug : Bool) :
    pyUpdateCorrespondence m op (pyUpdateWords m op aug) := by
  intro xs lo hi v dom rule
  have safe : lo < hi → op.valid v := fun active div => (rule div).resolve_right (by omega)
  obtain ⟨ordered,bound,mode⟩ := dom
  have source := sweepSound xs lo hi (fun _ x => op.eval x v) ordered bound
  obtain ⟨out,run⟩ := source.1
  have loop := pyUpdateSimulation m op aug lo hi v run none safe
  have target : Run (pyUpdateMachine m op aug lo hi v) (0,xs,none,[]) (out,none) := by
    cases m with
    | interval => cases aug <;> exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl loop)))))
    | leading =>
      change lo = 0 at mode
      subst lo
      cases aug <;> exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl loop))))
    | whole =>
      change lo = 0 ∧ hi = xs.length at mode
      obtain ⟨rfl,rfl⟩ := mode
      cases aug <;> exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl loop))))))
  refine ⟨⟨⟨_,target⟩,?_⟩,?_⟩
  · intro result other
    rw [uniqueExecution other target]
    exact ⟨rfl,source.2 _ run⟩
  · intro result
    have same : lowerIndexed (pyUpdateBody op hi v) = writeSweep hi (fun _ x => op.eval x v) := by
      funext ⟨i,buf⟩
      simp [lowerIndexed,pyUpdateBody,writeSweep]
    apply (indexedTranslation (pyUpdateBody op hi v) (lo,xs) result).trans
    rw [same]
    constructor
    · intro other
      rw [uniqueExecution other run]
      exact target
    · intro other
      rw [(Prod.mk.inj (uniqueExecution other target)).1]
      exact run

def PyAdjust.sign : PyAdjust → Bytes
  | .add => ascii "+"
  | .sub => ascii "-"
  | .mul => ascii "*"
  | .floorDiv => ascii "//"
  | .remainder => ascii "%"

def pyUpdateText (op : PyAdjust) (aug : Bool) (m : FillMode) (f : FillNames) (annotated : Bool) : Bytes :=
  let target := f.buf ++ ascii "[" ++ f.idx ++ ascii "]"
  let expr := if aug then op.sign ++ ascii "= " else ascii "= " ++ target ++ ascii " " ++ op.sign ++ ascii " "
  let args := (fillArgs m f).flatMap (fun n => ascii ", " ++ n ++ ascii ": int")
  let spanText := match m with
    | .whole => ascii "len(" ++ f.buf ++ ascii ")"
    | .leading => f.hi
    | .interval => f.lo ++ ascii ", " ++ f.hi
  ascii "def " ++ f.fn ++ ascii "(" ++ f.buf ++ ascii ": list[int]" ++ args ++
    (if annotated then ascii ") -> None:" else ascii "):") ++ ascii "\n    for " ++
    f.idx ++ ascii " in range(" ++ spanText ++ ascii "):\n        " ++
    target ++ ascii " " ++ expr ++ f.val

def pyUpdateClaim (op : PyAdjust) (m : FillMode) (f : FillNames) : Bytes :=
  let lo := if m == .interval then f.lo else ascii "0"
  let hi := if m == .whole then ascii "len(" ++ f.buf ++ ascii ")" else f.hi
  ascii "result is None and len(" ++ f.buf ++ ascii ") == len(old(" ++ f.buf ++
    ascii ")) and all(" ++ f.buf ++ ascii "[j] == (" ++ ascii "old(" ++ f.buf ++
    ascii ")[j] " ++ op.sign ++ ascii " " ++ f.val ++ ascii " if " ++ lo ++
    ascii " <= j < " ++ hi ++ ascii " else old(" ++ f.buf ++ ascii ")[j]) for j in range(len(" ++
    f.buf ++ ascii ")))"

def pyUpdateRules (op : PyAdjust) (m : FillMode) (f : FillNames) : List Bytes :=
  let lo := if m == .interval then f.lo else ascii "0"
  let hi := if m == .whole then ascii "len(" ++ f.buf ++ ascii ")" else f.hi
  fillRules m f ++ (if op.divides then [f.val ++ ascii " != 0 or " ++ lo ++ ascii " == " ++ hi] else [])

def pyUpdateAccept (op : PyAdjust) (aug : Bool) (m : FillMode) (f : FillNames) (annotated : Bool) (src symbol claim : Bytes)
    (rules locals globals : List Bytes) (constants : List (Option Int)) (words : Units) : Bool :=
  let text := pyUpdateText op aug m f annotated
  let ids := f.fn :: locals
  symbol == f.fn && ids.all identifier && ids.eraseDups.length == ids.length &&
    !(([f.fn,f.buf] ++ fillArgs m f).contains (ascii "j")) &&
    !(ids.any fun n => ["range","len","int","list","old","result","type","all"].any
      (fun k => n == ascii k)) &&
    locals == [f.buf] ++ fillArgs m f ++ [f.idx] &&
    globals == (if m == .whole then [ascii "range",ascii "len"] else [ascii "range"]) &&
    constants == [none] && words == pyUpdateWords m op aug &&
    (src == text || src == text ++ [10]) && rules == pyUpdateRules op m f && claim == pyUpdateClaim op m f

end AnyProof.Flow
