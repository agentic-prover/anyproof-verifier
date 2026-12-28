
/- Straight-line Python suites. Bind a fresh name to the parsed expression
   in the current environment, never to text from the host expander. -/
namespace AffineVC
abbrev LocalEnv := List (WordBytes × Expr)

def localAtom (names : Words) (env : LocalEnv) : Nat → Words → ParseResult
  | 0, _ => none
  | _+1, [] => none
  | n+1, [45]::ts => do
    let (a, rest) ← localAtom names env n ts
    return (.neg a, rest)
  | n+1, [40]::ts => do
    let (a, [41]::rest) ← chain (chain (localAtom names env n) [42]) [43,45] ts | none
    return (a, rest)
  | _+1, w::ts => do
    if let some (_, e) := env.find? (fun p => p.1 == w) then return (e, ts)
    return (← variableOrInt names w, ts)

def localValue (names : Words) (env : LocalEnv) (raw : WordBytes) : Option Expr := do
  let ts ← tokenize (raw.length+1) raw
  let (e, []) ← chain (chain (localAtom names env (ts.length+1)) [42]) [43,45] ts | none
  return e

def bindLocal (names : Words) (env : LocalEnv) (line : WordBytes) : Option LocalEnv := do
  let left := line.takeWhile (fun b => b != 61)
  let 61::rhs := line.drop left.length | none
  let id := pyTrim left
  guard (validName id && !names.contains id && id != asciiWord "result")
  guard (env.length < 11 && !env.any (fun p => p.1 == id))
  return (id, ← localValue names env rhs) :: env

def localSuite (name header : WordBytes) (names : Words) :
    Words → LocalEnv → WordBytes → Nat → Option Expr
  | [], _, _, _ => none
  | raw::rest, env, indent, quote => do
    let line := if raw.getLast? == some 13 then raw.dropLast else raw
    guard (!line.contains 13 && !line.contains 10)
    let text := pyTrim line
    if quote != 0 then
      guard (!text.contains 92)
      localSuite name header names rest env indent (← pyDoc quote text)
    else if text.isEmpty || text.head? == some 35 then
      localSuite name header names rest env indent 0
    else
      let spaces := line.takeWhile pySpace
      guard (!spaces.isEmpty && (indent.isEmpty || indent == spaces))
      let q := text.head?.getD 0
      if (q == 34 || q == 39) && text.take 3 == [q,q,q] then
        guard (env.isEmpty && indent.isEmpty && !text.contains 92)
        localSuite name header names rest env spaces (← pyDoc q (text.drop 3))
      else
        let code := pyTrim (line.takeWhile (fun b => b != 35))
        if let some rhs := pyReturn code then
          guard (!env.isEmpty)
          -- Reject extra statements and duplicate definitions after the return.
          guard ((pyWalk name header rest .found 0 (some rhs)).isSome)
          localValue names env rhs
        else
          localSuite name header names rest (← bindLocal names env code) spaces 0

def selectLocals (name header : WordBytes) (names lines : Words) : Option Expr := do
  let pre := lines.takeWhile (fun l => pyDefinition l != some name)
  let raw::rest := lines.drop pre.length | none
  let line := if raw.getLast? == some 13 then raw.dropLast else raw
  guard (!line.contains 13 && !line.contains 10)
  let code := pyTrim (line.takeWhile (fun b => b != 35))
  guard ((← pySuite code header).isEmpty)
  -- A closed prefix must be outside a docstring and contain no prior target.
  guard ((pyWalk name header pre .outside 0 (some [])).isSome)
  localSuite name header names rest [] [] 0
end AffineVC
