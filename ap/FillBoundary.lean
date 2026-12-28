namespace AnyProof.Flow

def updateListText (xs : List Int) : Bytes :=
  ascii "[" ++ List.intercalate (ascii ", ") (xs.map literalNumber) ++ ascii "]"

def updateArgs (m : FillMode) (lo hi v : Int) : List Int :=
  match m with
  | .whole => [v]
  | .leading => [hi,v]
  | .interval => [lo,hi,v]

def updateCaller (raw path modName helper alias caller localName : Bytes)
    (named : Bool) (gap : Nat) (m : FillMode) (xs : List Int)
    (lo hi v : Int) (expected : Option (List Int)) : Bool :=
  let args := updateArgs m lo hi v
  let implicitBounds := match m with
    | .whole => lo == 0 && hi == (xs.length : Int)
    | .leading => lo == 0
    | .interval => true
  let w := ascii
  let plain := w "from " ++ modName ++ w " import " ++ helper ++
    (if named then w " as " ++ alias else []) ++ List.replicate gap 10 ++
    w "def " ++ caller ++ w "():\n    " ++ localName ++ w " = " ++ updateListText xs ++
    w "\n    " ++ alias ++ w "(" ++ localName ++ w ", " ++
    List.intercalate (w ", ") (args.map literalNumber) ++ w ")" ++
    match expected with
    | none => []
    | some ys => w "\n    assert " ++ localName ++ w " == " ++ updateListText ys
  implicitBounds && [modName,helper,alias,caller,localName].all identifier &&
    (named || helper == alias) && alias != caller && alias != localName &&
    1 ≤ gap && gap ≤ 3 && path == modName ++ w ".py" &&
    (raw == plain || raw == plain ++ [10])

theorem updateResult (xs ys : List Int) (lo hi : Nat) (f : Nat → Int → Int)
    (size : ys.length = xs.length)
    (items : ∀ i : Fin xs.length, ys[i.val]? =
        if lo ≤ i.val ∧ i.val < hi then xs[i.val]?.map (f i.val) else xs[i.val]?)
    (out : List Int) (h : changedOnly xs lo hi f out) : out = ys := by
  apply List.ext_getElem?
  intro i
  by_cases within : i < xs.length
  · exact (h.2 i).trans (items ⟨i,within⟩).symm
  · rw [List.getElem?_eq_none (by rw [h.1]; omega),
        List.getElem?_eq_none (by rw [size]; omega)]

end AnyProof.Flow
