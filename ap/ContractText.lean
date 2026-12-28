
/- Read the contract separately from the solver encoding. Guard boundaries
   and comparison direction are part of the checked input. -/
namespace AffineVC
inductive GuardOp where
  | eq | ne | lt | le | gt | ge

structure GuardAtom where
  lhs : Expr
  op : GuardOp
  rhs : Expr

def guardOp : WordBytes → Option (GuardOp × WordBytes)
  | 61::61::rest => some (.eq, rest)
  | 33::61::rest => some (.ne, rest)
  | 60::61::rest => some (.le, rest)
  | 62::61::rest => some (.ge, rest)
  | 60::rest => some (.lt, rest)
  | 62::rest => some (.gt, rest)
  | _ => none

def nextOperand (raw : WordBytes) : WordBytes × WordBytes :=
  let term := raw.takeWhile (fun c => ![33,60,61,62].contains c)
  (term, raw.drop term.length)

def guardTail (names : Words) : Nat → Expr → WordBytes → Option (List GuardAtom)
  | 0, _, _ => none
  | fuel+1, lhs, raw => do
    let (op, rest) ← guardOp raw
    let (term, tail) := nextOperand rest
    let rhs ← readArithmetic names term
    let atom : GuardAtom := ⟨lhs, op, rhs⟩
    if tail.isEmpty then return [atom]
    return atom :: (← guardTail names fuel rhs tail)

def readGuard (names : Words) (raw : WordBytes) : Option (List GuardAtom) := do
  let (term, rest) := nextOperand raw
  guardTail names 4 (← readArithmetic names term) rest

def readEquation (names : Words) (raw : WordBytes) : Option Expr := do
  let (lhs, rest) := nextOperand raw
  guard ((← tokenize (lhs.length+1) lhs) == [[114,101,115,117,108,116]])
  let 61::61::rhs := rest | none
  readArithmetic names rhs

def atomHolds (x y z : Int) (g : GuardAtom) : Prop :=
  let a := value x y z g.lhs
  let b := value x y z g.rhs
  match g.op with
  | .eq => a = b
  | .ne => a ≠ b
  | .lt => a < b
  | .le => a ≤ b
  | .gt => a > b
  | .ge => a ≥ b

def conjunction : List Prop → Prop
  | [] => True
  | [p] => p
  | p::ps => p ∧ conjunction ps

def textRequires (fixed : Bool) (names : Words) (rules : Words) (x y z : Int) : Prop :=
  match rules.mapM (readGuard names) with
  | none => False
  | some clauses =>
    let inputs := if fixed then ([fits x, fits y, fits z].take names.length) else []
    conjunction (inputs ++ clauses.map (fun atoms => conjunction (atoms.map (atomHolds x y z))))
end AffineVC
