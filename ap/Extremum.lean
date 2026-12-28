/- Contract operators are mathematical extrema on two integers.
   Neither the source program nor a host-language builtin is executed. -/
namespace AffineVC

def readExtremum (names : Words) (claim : WordBytes) : Option (Bool × Expr × Expr) := do
  let lhs::[61,61]::op::[40]::args ← branchTokens (claim.length+1) claim | none
  guard (lhs == asciiWord "result" && !names.contains op)
  guard (op == asciiWord "min" || op == asciiWord "max")
  let (a, [44]::rest) ← branchTerm names args | none
  let (b, [[41]]) ← branchTerm names rest | none
  return (op == asciiWord "max", a, b)

def extremumPost (names : Words) (claim : WordBytes) (x y z result : Int) : Prop :=
  match readExtremum names claim with
  | some (true, a, b) => result = max (value x y z a) (value x y z b)
  | some (false, a, b) => result = min (value x y z a) (value x y z b)
  | none => False

def extremumContract (lang : Dialect) (owner name raw claim : WordBytes) (rules : Words) : Prop :=
  let fixed := lang != .python
  ∃ ids b, readBranch lang owner name raw = some (ids,b) ∧
    (∃ x y z, textRequires fixed ids rules x y z) ∧
    ∀ x y z, textRequires fixed ids rules x y z →
      branchExec fixed x y z b (extremumPost ids claim x y z)

end AffineVC
