
/- A byte grammar for a shared arithmetic fragment. Each parse must consume
   the entire expression. Fuel limits affect acceptance only. -/
namespace AffineVC
abbrev WordBytes := List Nat
abbrev Words := List WordBytes
abbrev ParseResult := Option (Expr × Words)
def digit (b : Nat) : Bool := 48 <= b && b <= 57
def letter (b : Nat) : Bool :=
  (65 <= b && b <= 90) || (97 <= b && b <= 122) || b == 95

def tokenize : Nat → WordBytes → Option Words
  | 0, _ => none
  | _+1, [] => some []
  | n+1, b::bs => do
    if [9,10,12,13,32].contains b then tokenize n bs
    else if letter b || digit b then
      let word := (b::bs).takeWhile (fun c => letter c || digit c)
      return word :: (← tokenize n ((b::bs).drop word.length))
    else if [40,41,42,43,45].contains b then return [b] :: (← tokenize n bs)
    else none

def variableOrInt (names : Words) (w : WordBytes) : Option Expr :=
  if w.isEmpty then none
  else if w.all digit then
    if w.head? == some 48 && w.length > 1 then none
    else some (.lit (Int.ofNat (w.foldl (fun v b => 10*v + (b-48)) 0)))
  else match names.idxOf w with
    | 0 => if names[0]? == some w then some .x else none
    | 1 => if names[1]? == some w then some .y else none
    | 2 => if names[2]? == some w then some .z else none
    | _ => none

def combineOp (op : Nat) (a b : Expr) : Option Expr :=
  match op, a, b with
  | 43, _, _ => some (.plus a b)
  | 45, _, _ => some (.minus a b)
  | 42, .lit k, _ => some (.left k b)
  | 42, _, .lit k => some (.right a k)
  | _, _, _ => none

def chainOp (term : Words → ParseResult) (ops : List Nat) :
    Nat → Expr → Words → ParseResult
  | 0, _, _ => none
  | n+1, a, [op]::ts => do
    if ops.contains op then
      let (b, rest) ← term ts
      chainOp term ops n (← combineOp op a b) rest
    else return (a, [op]::ts)
  | _+1, a, ts => some (a, ts)

def chain (term : Words → ParseResult) (ops : List Nat) (ts : Words) : ParseResult := do
  let (a, rest) ← term ts
  chainOp term ops (rest.length+1) a rest

def primary (names : Words) : Nat → Words → ParseResult
  | 0, _ => none
  | _+1, [] => none
  | n+1, [45]::ts => do
    let (a, rest) ← primary names n ts
    return (.neg a, rest)
  | n+1, [40]::ts => do
    let (a, [41]::rest) ← chain (chain (primary names n) [42]) [43,45] ts | none
    return (a, rest)
  | _+1, w::ts => do return (← variableOrInt names w, ts)

def readArithmetic (names : Words) (raw : WordBytes) : Option Expr := do
  let ts ← tokenize (raw.length+1) raw
  let (a, []) ← chain (chain (primary names (ts.length+1)) [42]) [43,45] ts | none
  return a
end AffineVC
