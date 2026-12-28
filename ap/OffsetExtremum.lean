/- Read an offset after a whole two-argument min or max. The contract uses
   mathematical integers. The program must separately prove machine safety. -/
namespace AffineVC

def readOffset (names : Words) (claim : WordBytes) : Option (Bool × Expr × Expr × Expr) := do
  let lhs::[61,61]::op::[40]::args ← branchTokens (claim.length+1) claim | none
  guard (lhs == asciiWord "result" && !names.contains op)
  guard (op == asciiWord "min" || op == asciiWord "max")
  let (a, [44]::rest) ← branchTerm names args | none
  let (b, [41]::[45]::tail) ← branchTerm names rest | none
  let (c, []) ← branchTerm names tail | none
  return (op == asciiWord "max", a, b, c)

def offsetPost (names : Words) (claim : WordBytes) (x y z result : Int) : Prop :=
  match readOffset names claim with
  | some (true, a, b, c) => result = max (value x y z a) (value x y z b) - value x y z c
  | some (false, a, b, c) => result = min (value x y z a) (value x y z b) - value x y z c
  | none => False

def offsetContract (lang : Dialect) (owner name raw claim : WordBytes) (rules : Words) : Prop :=
  let fixed := lang != .python
  ∃ ids b, readBranch lang owner name raw = some (ids,b) ∧
    (∃ x y z, textRequires fixed ids rules x y z) ∧
    ∀ x y z, textRequires fixed ids rules x y z →
      branchExec fixed x y z b (offsetPost ids claim x y z)

end AffineVC
