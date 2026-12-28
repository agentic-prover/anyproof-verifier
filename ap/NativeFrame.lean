/- Observable behavior of the guarded primitive-integer fragment only.
   Runtime initialization, instrumentation and compiler-inserted activity are
   not language-level operations in this model. -/
namespace AffineVC

inductive NativeEvent where
  | store | io | allocate | call | exception

abbrev Outcome := BitVec 32 × List NativeEvent

def binaryOutcome (op : BitVec 32 → BitVec 32 → BitVec 32) (a b : Outcome) : Outcome :=
  (op a.1 b.1, a.2 ++ b.2)

def observedWord (x y z : BitVec 32) : Expr → Outcome
  | .x => (x, [])
  | .y => (y, [])
  | .z => (z, [])
  | .lit k => (BitVec.ofInt 32 k, [])
  | .plus a b => binaryOutcome (· + ·) (observedWord x y z a) (observedWord x y z b)
  | .minus a b => binaryOutcome (· - ·) (observedWord x y z a) (observedWord x y z b)
  | .neg a => let p := observedWord x y z a; (-p.1, p.2)
  | .left k a => binaryOutcome (· * ·) (BitVec.ofInt 32 k, []) (observedWord x y z a)
  | .right a k => binaryOutcome (· * ·) (observedWord x y z a) (BitVec.ofInt 32 k, [])

theorem observedAgreement (x y z : BitVec 32) (e : Expr) :
    observedWord x y z e = (wordEval x y z e, []) := by
  induction e <;> simp [observedWord, binaryOutcome, wordEval, *]

noncomputable def observedBranch (x y z : Int) (b : Branch) : Int × List NativeEvent := by
  classical
  let eval := observedWord (BitVec.ofInt 32 x) (BitVec.ofInt 32 y) (BitVec.ofInt 32 z)
  let arm := if branchTest true x y z b.test then b.yes else b.no
  exact ((eval arm).1.toInt, (eval b.test.lhs).2 ++ (eval b.test.rhs).2 ++ (eval arm).2)

def nativeOutcome (x y z : Int) (b : Branch) : Prop :=
  ∃ r, observedBranch x y z b = (r, []) ∧ branchExec true x y z b (fun v => v = r)

theorem nativeNormal {x y z : Int} {b : Branch} {post : Int → Prop}
    (exec : branchExec true x y z b post) : nativeOutcome x y z b := by
  obtain ⟨l,r,yes,no⟩ := exec
  by_cases h : branchTest true x y z b.test
  · refine ⟨machineResult x y z b.yes, ?_, l, r, fun _ => ⟨(yes h).1,rfl⟩, ?_⟩
    · simp [observedBranch, observedAgreement, machineResult, h]
    · exact fun nh => False.elim (nh h)
  · refine ⟨machineResult x y z b.no, ?_, l, r, ?_, fun _ => ⟨(no h).1,rfl⟩⟩
    · simp [observedBranch, observedAgreement, machineResult, h]
    · exact fun pos => False.elim (h pos)

def nativeText (kind claim : WordBytes) : Bool :=
  (kind == asciiWord "effects" &&
    [asciiWord "No side effects", asciiWord "none", asciiWord "no mutation, state write or I/O",
     asciiWord "No side effects, allocations or library calls",
     asciiWord "pure: no allocation, no library calls"].contains claim) ||
  (kind == asciiWord "raises" &&
    [asciiWord "No exceptions for valid inputs", asciiWord "None for valid inputs"].contains claim)

def nativeContract (lang : Dialect) (owner name raw kind claim : WordBytes) (rules : Words) : Prop :=
  lang ≠ .python ∧ nativeText kind claim = true ∧
  ∃ ids b, readBranch lang owner name raw = some (ids,b) ∧
    (∃ x y z, textRequires true ids rules x y z) ∧
    ∀ x y z, textRequires true ids rules x y z → nativeOutcome x y z b

theorem frameFromPiece {lang : Dialect} {owner name raw kind claim equation : WordBytes} {rules : Words}
    (fixed : (lang != .python) = true) (accepted : nativeText kind claim = true)
    (checked : pieceContract lang owner name raw equation rules) :
    nativeContract lang owner name raw kind claim rules := by
  unfold pieceContract at checked
  rw [fixed] at checked
  obtain ⟨ids,b,parsed,point,run⟩ := checked
  exact ⟨by intro h; subst lang; contradiction, accepted, ids,b,parsed,point,
         fun x y z h => nativeNormal (run x y z h)⟩

end AffineVC
