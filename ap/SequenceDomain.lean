namespace AnyProof.Flow

-- These tags model exact built-in types, independently of isinstance.
-- No conversion or overloaded arithmetic is performed on excluded objects.
inductive ItemTag where
  | integer (n : Int)
  | boolean (b : Bool)
  | intSubclass
  | other

inductive ArgumentTag where
  | plainList (items : List ItemTag)
  | listSubclass
  | other

def exactItem : ItemTag → Prop
  | .integer _ => True
  | _ => False

def exactArgument : ArgumentTag → Prop
  | .plainList items => ∀ item ∈ items, exactItem item
  | _ => False

def readItems : List ItemTag → Option (List Int)
  | [] => some []
  | .integer n :: rest => (readItems rest).map (n :: ·)
  | _ :: _ => none

def readArgument : ArgumentTag → Option (List Int)
  | .plainList items => readItems items
  | _ => none

theorem itemsExact (items : List ItemTag) :
    (∀ item ∈ items, exactItem item) ↔ ∃ xs, readItems items = some xs := by
  induction items with
  | nil => simp [readItems]
  | cons item rest ih =>
    rw [List.forall_mem_cons, ih]
    cases item <;> cases h : readItems rest <;> simp [exactItem, readItems, h]

theorem argumentExact (arg : ArgumentTag) :
    exactArgument arg ↔ ∃ xs, readArgument arg = some xs := by
  cases arg with
  | plainList items => exact itemsExact items
  | listSubclass | other => simp [exactArgument, readArgument]

theorem integerRoundTrip (xs : List Int) :
    readArgument (.plainList (xs.map ItemTag.integer)) = some xs := by
  change readItems (xs.map ItemTag.integer) = some xs
  induction xs with
  | nil => rfl
  | cons n rest ih => simp [readItems, ih]

def domainBinding (names : List Bytes) (xs rule : Bytes) : Bool :=
  !(names.any fun n => [ascii "type",ascii "all"].contains n) &&
  rule == ascii "type(" ++ xs ++ ascii ") is list and all(type(x) is int for x in " ++ xs ++ ascii ")"

theorem liftExact (P : List Int → Prop) (proof : ∀ xs, P xs) (arg : ArgumentTag) :
    exactArgument arg ↔ ∃ xs, readArgument arg = some xs ∧ P xs := by
  rw [argumentExact]
  constructor
  · rintro ⟨xs,h⟩
    exact ⟨xs,h,proof xs⟩
  · rintro ⟨xs,h,_⟩
    exact ⟨xs,h⟩

end AnyProof.Flow
