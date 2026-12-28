/- Decode the unquickened CPython counted-loop fragment. The templates
   fix both jump targets, cache widths and the single built-in range call. -/
namespace AffineVC
abbrev LoopWords := List (Nat × Nat)

def stackTerm (arity : Nat) (constants : List (Option Int)) :
    Nat → List Expr → LoopWords → Option (Expr × LoopWords)
  | 0, _, _ => none
  | n+1, stack, words => do
    match words, stack with
    | (100,k)::rest, s =>
      stackTerm arity constants n (.lit (← constants[k]?.join)::s) rest
    | (124,k)::rest, s =>
      guard (k < arity)
      let e ← [Expr.x, Expr.y, Expr.z][k]?
      stackTerm arity constants n (e::s) rest
    | (11,0)::rest, a::s => stackTerm arity constants n (.neg a::s) rest
    | (122,k)::(0,0)::rest, b::a::s =>
      let op ← match k with
        | 0 => some 43
        | 5 => some 42
        | 10 => some 45
        | _ => none
      stackTerm arity constants n ((← combineOp op a b)::s) rest
    | other, [e] => return (e, other)
    | _, _ => none

def readLoopOperands (minor arity : Nat) (globals : Words) (constants : List (Option Int))
    (words : LoopWords) : Option (Expr × Expr × Nat × Nat) := do
  guard ((minor == 11 || minor == 12) && arity > 0 && arity <= 3 &&
         globals == [asciiWord "range"])
  let (151,0)::start := words | none
  let (initial, (125,a)::(116,1)::afterGlobal) ← stackTerm arity constants words.length [] start | none
  guard (a == arity)
  let caches := if minor == 12 then 4 else 5
  guard (afterGlobal.take caches == List.replicate caches (0,0))
  let (limit, call) ← stackTerm arity constants words.length [] (afterGlobal.drop caches)
  let invoke := if minor == 12 then [(171,1),(0,0),(0,0),(0,0),(68,0),(93,7),(0,0)]
                else [(166,1),(0,0),(171,1),(0,0),(0,0),(0,0),(0,0),(68,0),(93,7)]
  guard (call.take invoke.length == invoke)
  let (125,i)::(124,b)::(load,k)::(122,13)::(0,0)::(125,c)::rest := call.drop invoke.length | none
  guard (i == arity+1 && b == a && c == a)
  let back := if minor == 12 then [(140,9),(4,0)] else [(140,8)]
  guard (rest == back ++ [(124,a),(83,0)])
  return (initial,limit,load,k)

def readLoopCode (minor arity : Nat) (globals : Words) (constants : List (Option Int))
    (words : LoopWords) : Option CountedLoop := do
  let (initial,limit,100,k) ← readLoopOperands minor arity globals constants words | none
  return ⟨initial,limit,← constants[k]?.join⟩

end AffineVC
