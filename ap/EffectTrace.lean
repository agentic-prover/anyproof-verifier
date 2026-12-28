/- External effects of a restricted CPython integer frame. Private operand
   stack, program counter and interpreter bookkeeping are not external state.
   No assumptions are made about the effects of unclassified instructions. -/
namespace AffineVC

abbrev CodeUnit := Nat × Nat

def localIntegerWord (minor : Nat) (word : CodeUnit) : Bool :=
  match word with
  | (0, 0) | (151, 0) | (9, 0) | (11, 0) | (83, 0) => true
  | (100, _) | (124, _) | (114, _) | (115, _) | (110, _) => true
  | (121, _) => minor == 12
  | (122, k) => [0,5,10].contains k
  | (107, k) => if minor == 11 then k < 6 else [2,26,40,55,68,92].contains k
  | _ => false

/- Overapproximate all control flow, including every possible branch and
   finite prefix. An unknown operation can change the heap or emit any event. -/
inductive ExternalTrace (minor : Nat) (words : List CodeUnit) {Heap Event : Type} :
    Heap → Heap → List Event → Prop where
  | empty (h) : ExternalTrace minor words h h []
  | localStep {h h' events w} (fetch : w ∈ words) (ok : localIntegerWord minor w = true)
      (rest : ExternalTrace minor words h h' events) : ExternalTrace minor words h h' events
  | unknownStep {h next h' events w} (fetch : w ∈ words) (other : localIntegerWord minor w = false)
      (emitted : List Event) (rest : ExternalTrace minor words next h' events) :
      ExternalTrace minor words h h' (emitted ++ events)

def framePreserved (minor : Nat) (words : List CodeUnit) : Prop :=
  ∀ (Heap Event : Type) (h h' : Heap) (events : List Event),
    ExternalTrace minor words h h' events → h' = h ∧ events = []

theorem frameSound {minor : Nat} {words : List CodeUnit}
    (closed : words.all (localIntegerWord minor) = true) : framePreserved minor words := by
  intro Heap Event h h' events run
  induction run with
  | empty => exact ⟨rfl,rfl⟩
  | localStep _ _ _ ih => exact ih
  | unknownStep fetch other _ _ _ =>
    have ok := List.all_eq_true.mp closed _ fetch
    rw [other] at ok
    contradiction

/- The split point between the comparison operands is only a witness.
   Each operand must consume its entire slice and leave exactly one term. -/
def frameReturn (minor arity : Nat) (constants : List (Option Int)) (words : LoopWords) : Option Expr := do
  if let [(121,k)] := words then
    guard (minor == 12)
    return .lit (← constants[k]?.join)
  let (e, [(83,0)]) ← stackTerm arity constants (words.length+1) [] words | none
  return e

def frameBranch (minor arity : Nat) (constants : List (Option Int)) (words : LoopWords) : Option Branch := do
  guard ((minor == 11 || minor == 12) && arity > 0 && arity <= 3)
  let (151,0)::tail := words | none
  let split := tail.takeWhile (fun w => w.1 != 107)
  let (107,k)::rest := tail.drop split.length | none
  let ops := if minor == 11 then [0,1,2,3,4,5] else [2,26,40,55,68,92]
  let op ← [GuardOp.lt, .le, .eq, .ne, .gt, .ge][ops.idxOf k]?
  let caches := if minor == 11 then 2 else 1
  guard (rest.take caches == List.replicate caches (0,0))
  let (114,delta)::arms := rest.drop caches | none
  let yes ← frameReturn minor arity constants (arms.take delta)
  let no ← frameReturn minor arity constants (arms.drop delta)
  (List.range split.length).findSome? fun i => do
    let (l, []) ← stackTerm arity constants (i+1) [] (split.take i) | none
    let (r, []) ← stackTerm arity constants (split.length+1) [] (split.drop i) | none
    return ⟨⟨l,op,r⟩,yes,no⟩

/- A normal outcome exists for either selected arm. The arithmetic is total
   over exact integers. The independent physicalReturn proof must also succeed. -/
theorem branchNormal (b : Branch) (x y z : Int) :
    ∃ r, branchExec false x y z b (fun v => v = r) := by
  by_cases h : branchTest false x y z b.test
  · exact ⟨branchValue false x y z b.yes, by simp [branchExec, branchSafe, h]⟩
  · exact ⟨branchValue false x y z b.no, by simp [branchExec, branchSafe, h]⟩

def acceptedFrameText (kind claim : WordBytes) : Bool :=
  (kind == asciiWord "effects" &&
    [asciiWord "no mutation, state write or I/O", asciiWord "No side effects",
     asciiWord "none"].contains claim) ||
  (kind == asciiWord "raises" &&
    [asciiWord "No exceptions for valid inputs", asciiWord "None for valid inputs"].contains claim)

def effectContract (raw name kind claim : WordBytes) (rules : Words) (minor : Nat) (constants : List (Option Int)) (words : List CodeUnit) : Prop :=
  acceptedFrameText kind claim = true ∧
  (minor = 11 ∨ minor = 12) ∧ words ≠ [] ∧
  (∃ ids b, readBranch .python [] name raw = some (ids,b) ∧
    frameBranch minor ids.length constants words = some b ∧
    (∃ x y z, textRequires false ids rules x y z) ∧
    ∀ x y z, ∃ r, branchExec false x y z b (fun v => v = r)) ∧ framePreserved minor words

end AffineVC
