/- Read the expected behavior independently of the program. The comparison
   in the contract may differ from the one that the implementation uses. -/
namespace AffineVC

def readPiece (names : Words) (claim : WordBytes) : Option Branch := do
  let lhs::[61,61]::[40]::start ← branchTokens (claim.length+1) claim | none
  guard (lhs == asciiWord "result")
  let (t, kw::condition) ← branchTerm names start | none
  guard (kw == asciiWord "if")
  let (g, el::rest) ← branchGuard names condition | none
  guard (el == asciiWord "else")
  let (f, [[41]]) ← branchTerm names rest | none
  return ⟨g,t,f⟩

def pieceHolds (x y z result : Int) (expected : Branch) : Prop :=
  (atomHolds x y z expected.test → result = value x y z expected.yes) ∧
  (¬atomHolds x y z expected.test → result = value x y z expected.no)

def piecePost (names : Words) (claim : WordBytes) (x y z result : Int) : Prop :=
  match readPiece names claim with
  | some expected => pieceHolds x y z result expected
  | none => False

def pieceContract (lang : Dialect) (owner name raw claim : WordBytes) (rules : Words) : Prop :=
  let fixed := lang != .python
  ∃ ids b, readBranch lang owner name raw = some (ids,b) ∧
    (∃ x y z, textRequires fixed ids rules x y z) ∧
    ∀ x y z, textRequires fixed ids rules x y z →
      branchExec fixed x y z b (piecePost ids claim x y z)

end AffineVC
