/- In mathematical contract text, an exact quotient by two can be stated
   equivalently by multiplying the return value by two. -/
namespace AffineVC
open AnyProof.Flow

def exactIndexClaim (ids : Words) (n : WordBytes) (divided : Bool) :
    Option (WordBytes × IndexLoop) := do
  guard (ids.contains n)
  let product := n ++ asciiWord " * (" ++ n ++ asciiWord " - 1)"
  let text := if divided then asciiWord "result == " ++ product ++ asciiWord " / 2"
              else asciiWord "2 * result == " ++ product
  return (text,⟨.lit 0,← variableOrInt ids n⟩)

theorem triangleTwice (n : Nat) : 2 * triangle n = (n : Int) * (n-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Int.natCast_succ, triangleNext, Int.mul_add, ih, Int.add_sub_cancel,
        Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
    omega

def exactIndexExec (fixed : Bool) (x y z : Int) (p : IndexLoop) : Prop :=
  let n := value x y z p.limit
  indexExec fixed false x y z p ∧
  ∀ (Heap Event : Type) (h : Heap) (es : List Event),
    Total (runningStep fixed (branchValue fixed x y z p.limit) id)
      (0,branchValue fixed x y z p.init,h,es)
      (fun out => 2 * out.1 = n * (n-1))

theorem exactIndexSound {fixed : Bool} {x y z : Int} {p : IndexLoop}
    (zero : p.init = .lit 0) (pos : 0 ≤ value x y z p.limit)
    (ok : indexExec fixed false x y z p) : exactIndexExec fixed x y z p := by
  refine ⟨ok, ?_⟩
  intro Heap Event h es
  obtain ⟨run,post⟩ := ok.2.2 Heap Event h es
  refine ⟨run, ?_⟩
  intro out other
  have twice := triangleTwice (value x y z p.limit).toNat
  rw [Int.toNat_of_nonneg pos] at twice
  rw [post out other,zero]
  simpa [value] using twice

end AffineVC
