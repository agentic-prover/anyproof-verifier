namespace AnyProof.Flow

/- Docstrings are inert only in this restricted form. Consume the entire
   literal on its own line. Embedded terminators and escapes are excluded. -/
def documented (plain : Bytes) (doc : Option Bytes) : Option Bytes := do
  match doc with
  | none => return plain
  | some text =>
    guard (text.all (fun b => b == 10 || (32 ≤ b && b < 127 && b != 34 && b != 92)))
    let head := plain.takeWhile (· != 10)
    let quotes := [34,34,34]
    return head ++ ascii "\n    " ++ quotes ++ text ++ quotes ++ plain.drop head.length

def exactType (xs : Bytes) : Bytes :=
  ascii "type(" ++ xs ++ ascii ") is list and all(type(x) is int for x in " ++ xs ++ ascii ")"

def acceptedDomain (xs : Bytes) (rules : List Bytes) : Bool :=
  rules.isEmpty || rules == [exactType xs]

/- External state and output events are observable separately from the
   private locals. Only the closed integer traversal uses this transition. -/
def readOnlyAdd {Heap Event : Type} (s : Int × Heap × List Event) (item : Int) :=
  (s.1 + item, s.2)

theorem foldFrame {Heap Event : Type} (items : List Int) (a : Int) (h : Heap) (events : List Event) :
    items.foldl readOnlyAdd (a,h,events) = (a + items.sum,h,events) := by
  induction items generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    change xs.foldl readOnlyAdd (a + x,h,events) = _
    rw [ih]
    simp [Int.add_assoc]

def detailedRun (items : List Int) : Prop :=
  ∀ (Heap Event : Type) (h : Heap) (events : List Event),
    Total (indexed items (fun s n => some (readOnlyAdd s n))) (0,0,h,events)
      (fun r => r.1 = items.sum ∧ (items.length = 0 → r.1 = 0) ∧ r.2 = (h,events))

theorem detailedSound (items : List Int) : detailedRun items := by
  intro Heap Event h events
  have ok := indexedSound items (0,h,events) readOnlyAdd (fun s n => some (readOnlyAdd s n)) (by intros; rfl)
  refine ⟨ok.1, ?_⟩
  intro r run
  have eq := ok.2 r run
  rw [foldFrame] at eq
  subst r
  simp
  intro he
  rw [he]
  rfl

def detailContract (source name xs acc i claim : Bytes) (mode : Traversal) (annotated : Bool)
    (names : List Bytes) (constants : List (Option Int)) (words : Units)
    (doc : Option Bytes) (rules : List Bytes) : Prop :=
  let plain := declaration name xs acc i mode annotated
  agrees plain name xs acc i (ascii "result == sum(" ++ xs ++ ascii ")")
    mode annotated names constants words = true ∧
  (documented plain doc = some source ∨ documented plain doc = some (source.dropLast) ∧ source.getLast? = some 10) ∧
  acceptedDomain xs rules = true ∧
  [ascii "result == sum(" ++ xs ++ ascii ")", ascii "len(" ++ xs ++ ascii ") != 0 or result == 0",
   ascii "No side effects", ascii "No exceptions for valid inputs"].contains claim = true ∧
  ∀ items : List Int, detailedRun items

end AnyProof.Flow
