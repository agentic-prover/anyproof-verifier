namespace AnyProof.Flow

/- Straight-line local variables. Names point to locations, so rebinding
   allocates a new list while append updates every alias of the old one. -/
inductive ListEdit where
  | create (dst : Bytes) (items : List ItemTag)
  | bind (dst src : Bytes)
  | append (dst : Bytes) (item : ItemTag)
  | write (dst : Bytes) (index : Int) (item : ItemTag)

structure ListStore where
  names : List (Bytes × Nat)
  heap : List (Nat × List ItemTag)

def listPosition (size : Nat) (index : Int) : Option Nat :=
  let pos := if index < 0 then index + size else index
  if 0 ≤ pos ∧ pos < size then some pos.toNat else none

theorem listPositionBounds (size : Nat) (index : Int) :
    (∃ pos, listPosition size index = some pos ∧ pos < size) ↔
      -(size : Int) ≤ index ∧ index < size := by
  unfold listPosition
  dsimp
  split <;> split <;> simp <;> omega

theorem listPositionExact (size : Nat) (index : Int) (pos : Nat) :
    listPosition size index = some pos ↔
      pos < size ∧ (index = (pos : Int) ∨ index = (pos : Int) - size) := by
  unfold listPosition
  dsimp
  split <;> split <;> simp <;> omega

theorem listWriteFrame (xs : List ItemTag) (value : ItemTag) (i : Nat) (ok : i < xs.length) :
    (xs.set i value).length = xs.length ∧
    (xs.set i value)[i]? = some value ∧
    ∀ j, j ≠ i → (xs.set i value)[j]? = xs[j]? := by
  refine ⟨by simp, ?_, ?_⟩
  · simp [ok]
  · intro j ne
    simp [Ne.symm ne]

def listEditStep (s : ListStore) : ListEdit → Option ListStore
  | .create dst items =>
    let loc := s.heap.length
    some ⟨(dst, loc) :: s.names, (loc, items) :: s.heap⟩
  | .bind dst src => do
    let loc ← s.names.lookup src
    return ⟨(dst, loc) :: s.names, s.heap⟩
  | .append dst item => do
    let loc ← s.names.lookup dst
    let old ← s.heap.lookup loc
    return ⟨s.names, (loc, old ++ [item]) :: s.heap⟩
  | .write dst index item => do
    let loc ← s.names.lookup dst
    let old ← s.heap.lookup loc
    let pos ← listPosition old.length index
    return ⟨s.names, (loc, old.set pos item) :: s.heap⟩

def listLocalValue (edits : List ListEdit) (arg : Bytes) : Option (List ItemTag) := do
  let s ← edits.foldlM listEditStep ⟨[], []⟩
  let loc ← s.names.lookup arg
  s.heap.lookup loc

/- The prefix must execute successfully, so later failures cannot mask
   the first invalid write. Match the exact instruction and its live size. -/
def invalidListWrite (edits : List ListEdit) (pc : Nat) (dst : Bytes)
    (index : Int) (size : Nat) : Bool :=
  match edits[pc]?, listLocalValue (edits.take pc) dst with
  | some (.write name i _), some old =>
    name == dst && i == index && old.length == size &&
      (index < -(size : Int) || index ≥ size)
  | _, _ => false

def listEditBytes : ListEdit → Bytes
  | .create dst items => dst ++ ascii " = [" ++
      List.intercalate (ascii ", ") (items.map literalItem) ++ ascii "]"
  | .bind dst src => dst ++ ascii " = " ++ src
  | .append dst item => dst ++ ascii ".append(" ++ literalItem item ++ ascii ")"
  | .write dst index item => dst ++ ascii "[" ++ literalNumber index ++ ascii "] = " ++ literalItem item

def listEditValid (alias : Bytes) : ListEdit → Bool
  | .create dst _ | .append dst _ | .write dst _ _ => identifier dst && dst != alias
  | .bind dst src => identifier dst && identifier src && dst != alias && src != alias

def localCallAccept (source path modName helper alias caller : Bytes) (named annotated : Bool)
    (gap : Nat) (edits : List ListEdit) (arg : Bytes) (expected : Option Int) : Bool :=
  let w := ascii
  let header := w "from " ++ modName ++ w " import " ++ helper ++
    (if named then w " as " ++ alias else []) ++ List.replicate gap 10 ++
    w "def " ++ caller ++ w "()" ++ (if annotated then w " -> int" else []) ++ w ":\n    "
  let call := alias ++ w "(" ++ arg ++ w ")"
  let body := edits.flatMap (fun e => listEditBytes e ++ w "\n    ")
  let plain := header ++ body ++ match expected with
    | none => w "return " ++ call
    | some n => w "assert " ++ call ++ w " == " ++ literalNumber n
  [modName,helper,alias,caller,arg].all identifier && (named || helper == alias) &&
    alias != caller && alias != arg && edits.all (listEditValid alias) &&
    1 ≤ gap && gap ≤ 3 && path == modName ++ ascii ".py" &&
    (source == plain || source == plain ++ [10])

end AnyProof.Flow
