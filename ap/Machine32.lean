
/- Evaluate the same parsed expression using actual fixed-width operations.
   Unsigned bit patterns are interpreted as signed only at the boundary. -/
namespace AffineVC

def wordEval (x y z : BitVec 32) : Expr → BitVec 32
  | .x => x
  | .y => y
  | .z => z
  | .lit k => BitVec.ofInt 32 k
  | .plus a b => wordEval x y z a + wordEval x y z b
  | .minus a b => wordEval x y z a - wordEval x y z b
  | .neg a => -wordEval x y z a
  | .left k a => BitVec.ofInt 32 k * wordEval x y z a
  | .right a k => wordEval x y z a * BitVec.ofInt 32 k

def machineResult (x y z : Int) (e : Expr) : Int :=
  (wordEval (BitVec.ofInt 32 x) (BitVec.ofInt 32 y) (BitVec.ofInt 32 z) e).toInt

theorem wordCorrespondence (x y z : Int) (e : Expr) :
    wordEval (BitVec.ofInt 32 x) (BitVec.ofInt 32 y) (BitVec.ofInt 32 z) e =
      BitVec.ofInt 32 (value x y z e) := by
  induction e <;> simp only [wordEval, value, Int.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_neg, *]

theorem safeFits (x y z : Int) (e : Expr) (h : safe x y z e) : fits (value x y z e) := by
  cases e <;> simp only [safe] at h <;> first | exact h | exact h.2 | exact h.2.2

theorem machineAgreement (x y z : Int) (e : Expr) (h : safe x y z e) :
    machineResult x y z e = value x y z e := by
  unfold machineResult
  rw [wordCorrespondence]
  obtain ⟨lo, hi⟩ := safeFits x y z e h
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · exact lo
  · change value x y z e < 2147483648
    omega

end AffineVC
