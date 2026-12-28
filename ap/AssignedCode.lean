/- Exact built-in integer addition. Require BINARY_OP ADD in the update
   position before reusing the existing checked integer loop template. -/
namespace AffineVC

def readAssignedCode {α : Type}
    (reader : Nat → Nat → Words → List (Option Int) → LoopWords → Option α)
    (minor arity : Nat) (globals : Words) (constants : List (Option Int))
    (words : LoopWords) : Option α := do
  let offset := words.length - (if minor == 12 then 7 else 6)
  let (122,0)::rest := words.drop offset | none
  reader minor arity globals constants (words.take offset ++ (122,13)::rest)

end AffineVC
