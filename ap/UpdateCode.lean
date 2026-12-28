/- The only variable instruction in the update suffix is BINARY_OP.
   Its literal and every other physical word are checked by readLoopCode. -/
namespace AffineVC

def readUpdatedCode (minor arity : Nat) (globals : Words) (constants : List (Option Int))
    (words : LoopWords) : Option CountedLoop := do
  let offset := words.length - (if minor == 12 then 7 else 6)
  let (122,op)::rest := words.drop offset | none
  guard ([0,10,23].contains op)
  let p ← readLoopCode minor arity globals constants (words.take offset ++ (122,13)::rest)
  guard (0 ≤ p.step && p.step ≤ 2147483647)
  return {p with step := if op == 0 then p.step else -p.step}

end AffineVC
