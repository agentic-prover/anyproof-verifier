
/- Read the exact ASCII output comparison independently of the host AST. -/
namespace AffineVC
inductive LimitOp where
  | lt | le | gt | ge

inductive LimitSide where
  | result
  | input (e : Expr)

inductive OutputBound where
  | single (a : LimitSide) (op : LimitOp) (b : LimitSide)
  | chain (a : LimitSide) (op : LimitOp) (op' : LimitOp) (b : LimitSide)

def limitValue (x y z result : Int) : LimitSide → Int
  | .result => result
  | .input e => value x y z e

def limitRelation (a b : Int) : LimitOp → Prop
  | .lt => a < b
  | .le => a ≤ b
  | .gt => a > b
  | .ge => a ≥ b

def holdsBound (x y z result : Int) : OutputBound → Prop
  | .single a op b => limitRelation (limitValue x y z result a) (limitValue x y z result b) op
  | .chain a op op' b =>
    limitRelation (limitValue x y z result a) result op ∧
    limitRelation result (limitValue x y z result b) op'

def readLimitSide (names : Words) (raw : WordBytes) : Option LimitSide := do
  if (← tokenize (raw.length+1) raw) == [asciiWord "result"] then return .result
  return .input (← readArithmetic names raw)

def limitSplit (raw : WordBytes) : WordBytes × WordBytes :=
  let first := raw.takeWhile (fun c => c != 60 && c != 62)
  (first, raw.drop first.length)

def readLimitOp : WordBytes → Option (LimitOp × WordBytes)
  | 60::61::rest => some (.le, rest)
  | 62::61::rest => some (.ge, rest)
  | 60::rest => some (.lt, rest)
  | 62::rest => some (.gt, rest)
  | _ => none

def readBound (names : Words) (raw : WordBytes) : Option OutputBound := do
  let (lhs, tail) := limitSplit raw
  let a ← readLimitSide names lhs
  let (op, next) ← readLimitOp tail
  let (mid, rest) := limitSplit next
  let b ← readLimitSide names mid
  if rest.isEmpty then
    match a, b with
    | .result, .input _ | .input _, .result => return .single a op b
    | _, _ => none
  else
    let (op', rhs) ← readLimitOp rest
    let c ← readLimitSide names rhs
    match a, b, c with
    | .input _, .result, .input _ => return .chain a op op' c
    | _, _, _ => none
end AffineVC
