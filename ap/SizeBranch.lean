/- C++17, 64-bit std::size_t. Header and preprocessing assumptions are external.
   The expression grammar below permits only variables, zero and one subtraction. -/
namespace AffineVC

def sizeWord (x y : BitVec 64) : Expr → BitVec 64
  | .x => x
  | .y => y
  | .z => BitVec.ofInt 64 0
  | .lit k => BitVec.ofInt 64 k
  | .plus a b => sizeWord x y a + sizeWord x y b
  | .minus a b => sizeWord x y a - sizeWord x y b
  | .neg a => -sizeWord x y a
  | .left k a => BitVec.ofInt 64 k * sizeWord x y a
  | .right a k => sizeWord x y a * BitVec.ofInt 64 k

def fitsSize (n : Int) : Prop := 0 ≤ n ∧ n < 18446744073709551616

def sizeValue (x y : Int) (e : Expr) : Int :=
  (sizeWord (BitVec.ofInt 64 x) (BitVec.ofInt 64 y) e).toNat

theorem sizeAgreement {x y : Int} {e : Expr} (h : fitsSize (value x y 0 e)) :
    sizeValue x y e = value x y 0 e := by
  have same : sizeWord (BitVec.ofInt 64 x) (BitVec.ofInt 64 y) e = BitVec.ofInt 64 (value x y 0 e) := by
    clear h
    induction e <;> simp only [sizeWord, value, Int.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_neg, *]
  unfold sizeValue
  rw [same, BitVec.toNat_ofInt, Int.emod_eq_of_lt h.1 (by exact h.2), Int.toNat_of_nonneg h.1]

def sizeTest (x y : Int) (g : GuardAtom) : Prop :=
  let l := sizeValue x y g.lhs
  let r := sizeValue x y g.rhs
  match g.op with
  | .eq => l = r
  | .ne => l ≠ r
  | .lt => l < r
  | .le => l ≤ r
  | .gt => l > r
  | .ge => l ≥ r

def sizeRun (x y : Int) (b : Branch) (post : Int → Prop) : Prop :=
  (sizeTest x y b.test → fitsSize (value x y 0 b.yes) ∧ post (sizeValue x y b.yes)) ∧
  (¬sizeTest x y b.test → fitsSize (value x y 0 b.no) ∧ post (sizeValue x y b.no))

def sizeVC (x y : Int) (b : Branch) (post : Int → Prop) : Prop :=
  fitsSize (value x y 0 b.test.lhs) ∧ fitsSize (value x y 0 b.test.rhs) ∧
  (atomHolds x y 0 b.test → fitsSize (value x y 0 b.yes) ∧ post (value x y 0 b.yes)) ∧
  (¬atomHolds x y 0 b.test → fitsSize (value x y 0 b.no) ∧ post (value x y 0 b.no))

theorem sizeSound {x y : Int} {b : Branch} {post : Int → Prop}
    (vc : sizeVC x y b post) : sizeRun x y b post := by
  obtain ⟨l,r,yes,no⟩ := vc
  have agree : sizeTest x y b.test = atomHolds x y 0 b.test := by
    unfold sizeTest atomHolds
    rw [sizeAgreement l, sizeAgreement r]
  unfold sizeRun
  rw [agree]
  constructor
  · intro h
    rw [sizeAgreement (yes h).1]
    exact yes h
  · intro h
    rw [sizeAgreement (no h).1]
    exact no h

def sizeVar : Expr → Bool
  | .x | .y => true
  | _ => false

def sizeArm : Expr → Bool
  | .lit 0 => true
  | .minus a b => sizeVar a && sizeVar b
  | e => sizeVar e

def dropSizeComments : Nat → WordBytes → Option WordBytes
  | 0, _ => none
  | fuel+1, raw => do
    let body := raw.dropWhile (fun c => [9,10,13,32].contains c)
    match body with
    | 47::47::tail =>
      let line := tail.takeWhile (· != 10)
      guard (!line.contains 13)
      dropSizeComments fuel (tail.drop line.length)
    | _ => return body

def readSize (name raw : WordBytes) : Option (Words × Branch) := do
  let header := asciiWord "#include <cstddef>" ++ [10]
  guard (raw.take header.length == header && !raw.contains 92 &&
         raw.all (fun b => [9,10,13].contains b || (32 <= b && b < 127)))
  let src ← dropSizeComments 9 (raw.drop header.length)
  let ty := [asciiWord "std", [58], [58], asciiWord "size_t"]
  let ts ← branchTokens (src.length+1) src
  guard (ts.take 10 == ty ++ [name,[40]] ++ ty)
  let a::[44]::more := ts.drop 10 | none
  guard (more.take 4 == ty)
  let b::[41]::body := more.drop 4 | none
  guard (a != b && a != asciiWord "result" && b != asciiWord "result")
  let p ← branchBody .cpp [a,b] body
  guard (sizeVar p.test.lhs && sizeVar p.test.rhs && sizeArm p.yes && sizeArm p.no)
  return ([a,b],p)

def sizeContract (name raw claim : WordBytes) (rules : Words) : Prop :=
  ∃ ids b, readSize name raw = some (ids,b) ∧
    (∃ x y, fitsSize x ∧ fitsSize y ∧ textRequires false ids rules x y 0) ∧
    ∀ x y, fitsSize x → fitsSize y → textRequires false ids rules x y 0 →
      sizeRun x y b (piecePost ids claim x y 0)

end AffineVC
