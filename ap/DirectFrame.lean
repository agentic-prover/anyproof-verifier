/- Straight-line return. Check the complete declaration and the decoded stack
   expression independently before assigning external behavior to the body. -/
namespace AffineVC

def readDirectFrame (raw name : WordBytes) : Option (Words × Expr) := do
  guard (!raw.contains 9 && !raw.contains 13)
  let (ids,tail) ← callHeader .python [] name false (← callLines 12 raw)
  let (e,[]) ← branchTerm ids tail | none
  return (ids,e)

def directFrame (raw name kind claim : WordBytes) (rules : Words) (minor : Nat)
    (constants : List (Option Int)) (words : LoopWords) : Prop :=
  acceptedFrameText kind claim = true ∧ (minor = 11 ∨ minor = 12) ∧
  (∃ ids e tail, readDirectFrame raw name = some (ids,e) ∧ words = (151,0)::tail ∧
    frameReturn minor ids.length constants tail = some e ∧
    (∃ x y z, textRequires false ids rules x y z) ∧
    ∀ x y z, textRequires false ids rules x y z →
      (frameReturn minor ids.length constants tail).map (value x y z) = some (value x y z e)) ∧
    framePreserved minor words

end AffineVC
