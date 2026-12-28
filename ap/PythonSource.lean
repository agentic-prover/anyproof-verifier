
/- A restricted physical-line reader for static Python modules. Indentation
   separates function bodies. No source text is evaluated. -/
namespace AffineVC
def pySpace (b : Nat) := b == 32 || b == 9
def pyTrim (s : WordBytes) := ((s.dropWhile pySpace).reverse.dropWhile pySpace).reverse

def pyDefinition (line : WordBytes) : Option WordBytes := do
  guard (line.take 3 == asciiWord "def" && (line[3]?.any pySpace))
  let rest := (line.drop 3).dropWhile pySpace
  let id := rest.takeWhile (fun b => letter b || digit b)
  guard (validName id && ((rest.drop id.length).dropWhile pySpace).head? == some 40)
  return id

def pySuite (line header : WordBytes) : Option WordBytes := do
  guard (line.take header.length == header)
  let tail := line.drop header.length
  let ann := tail.takeWhile (fun b => b != 58)
  let 58::body := tail.drop ann.length | none
  let tokens ← scanDeclaration (ann.length+1) ann
  guard (tokens.isEmpty || tokens == [[45],[62],asciiWord "int"])
  return pyTrim body

def pyReturn (line : WordBytes) : Option WordBytes := do
  guard (line.take 6 == asciiWord "return")
  let c ← line[6]?
  guard (pySpace c || c == 40 || c == 45)
  let expr := pyTrim (line.drop 6)
  guard (!expr.isEmpty)
  return expr

inductive PyMode where
  | outside | other | waiting | found
  deriving BEq

/-- Standalone triple-quoted documentation, with no escape processing.
    Reject embedded delimiters rather than interpreting Python strings. -/
def pyDoc (q : Nat) (text : WordBytes) : Option Nat := do
  let mark := [q,q,q]
  let before := text.takeWhile (fun c => c != q)
  let rest := text.drop before.length
  if rest.isEmpty then return q
  guard (rest == mark)
  return 0

def pyWalk (name header : WordBytes) :
    Words → PyMode → Nat → Option WordBytes → Option WordBytes
  | [], mode, quote, result =>
    if quote == 0 && mode != .waiting then result else none
  | raw::lines, mode, quote, result => do
    guard (!raw.contains 10)
    let line := if raw.getLast? == some 13 then raw.dropLast else raw
    guard (!line.contains 13)
    let text := pyTrim line
    if quote != 0 then
      guard (!text.contains 92)
      pyWalk name header lines mode (← pyDoc quote text) result
    else if text.isEmpty || text.head? == some 35 then
      pyWalk name header lines mode 0 result
    else
      let indented := line.head?.any pySpace
      let q := text.head?.getD 0
      if (q == 34 || q == 39) && text.take 3 == [q,q,q] then
        guard (!text.contains 92 && (if indented then mode == .waiting || mode == .other
                                      else mode != .waiting))
        pyWalk name header lines (if indented then mode else .outside)
          (← pyDoc q (text.drop 3)) result
      else
        let code := pyTrim (line.takeWhile (fun b => b != 35))
        guard (!code.contains 92 && !code.contains 34 && !code.contains 39)
        if indented then
          if mode == .other then pyWalk name header lines mode 0 result
          else
            guard (mode == .waiting)
            pyWalk name header lines .found 0 (some (← pyReturn code))
        else
          guard (mode != .waiting)
          if code == asciiWord "from __future__ import annotations" then
            pyWalk name header lines .outside 0 result
          else
            let id ← pyDefinition code
            if id != name then pyWalk name header lines .other 0 result
            else
              guard result.isNone
              let body ← pySuite code header
              if body.isEmpty then pyWalk name header lines .waiting 0 none
              else pyWalk name header lines .found 0 (some (← pyReturn body))

def selectPython (name header : WordBytes) (lines : Words) : Option WordBytes :=
  pyWalk name header lines .outside 0 none
end AffineVC
