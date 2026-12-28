namespace AnyProof.Flow

/- A closed Python call grammar. Use a non-byte for noncanonical values so
   an unsupported tag or oversized numeral cannot match real source. -/
def literalDigits : Nat → Nat → Bytes
  | 0, _ => [256]
  | fuel+1, n =>
    (if n < 10 then [] else literalDigits fuel (n/10)) ++ [48+n%10]

def literalNumber (n : Int) : Bytes :=
  (if n < 0 then [45] else []) ++ literalDigits 20 n.natAbs

def literalItem : ItemTag → Bytes
  | .integer n => literalNumber n
  | .boolean true => ascii "True"
  | .boolean false => ascii "False"
  | .other => ascii "None"
  | .intSubclass => [256]

def listCallSource (modName helper alias caller : Bytes) (named annotated : Bool)
    (gap : Nat) (items : List ItemTag) (expected : Option Int) : Bytes :=
  let w := ascii
  let header := w "from " ++ modName ++ w " import " ++ helper ++
    (if named then w " as " ++ alias else []) ++ List.replicate gap 10 ++
    w "def " ++ caller ++ w "()" ++ (if annotated then w " -> int" else []) ++ w ":\n    "
  let call := alias ++ w "([" ++ List.intercalate (w ", ") (items.map literalItem) ++ w "])"
  header ++ match expected with
    | none => w "return " ++ call
    | some n => w "assert " ++ call ++ w " == " ++ literalNumber n

def listCallAccept (source path modName helper alias caller : Bytes) (named annotated : Bool)
    (gap : Nat) (items : List ItemTag) (expected : Option Int) : Bool :=
  let plain := listCallSource modName helper alias caller named annotated gap items expected
  [modName,helper,alias,caller].all identifier && (named || helper == alias) &&
    alias != caller && 1 ≤ gap && gap ≤ 3 && path == modName ++ ascii ".py" &&
    (source == plain || source == plain ++ [10])

theorem rejectedItem (items : List ItemTag) (i : Nat) (bad : ItemTag)
    (atIndex : items[i]? = some bad) (invalid : ¬ exactItem bad) :
    ¬ exactArgument (.plainList items) := by
  intro h
  exact invalid (h bad (List.mem_of_getElem? atIndex))

end AnyProof.Flow
