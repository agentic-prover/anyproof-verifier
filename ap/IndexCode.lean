namespace AffineVC

def readIndexCode (minor arity : Nat) (globals : Words) (constants : List (Option Int))
    (words : LoopWords) : Option IndexLoop := do
  let (initial,limit,124,k) ← readLoopOperands minor arity globals constants words | none
  guard (k == arity + 1)
  return ⟨initial,limit⟩

end AffineVC
