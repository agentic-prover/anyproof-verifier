/- Restricted C11 and C++17 leading block comments. Only a continuation
   surrounded by spaces is allowed, so splicing cannot form a delimiter.
   The first closing delimiter ends the comment, even inside quoted text. -/
namespace AffineVC

def nativeDocTail : Nat → WordBytes → Option WordBytes
  | 0, _ => none
  | _+1, [] => none
  | _+1, 42::47::rest => some rest
  | _+1, 47::42::_ => none
  | _+1, 63::63::_ => none
  | _+1, 92::_ => none
  | fuel+1, 32::92::10::32::rest => nativeDocTail fuel (32::rest)
  | fuel+1, b::rest =>
    if b == 9 || b == 10 || (32 <= b && b < 127) then nativeDocTail fuel rest else none

def nativeDoc (raw : WordBytes) : Option WordBytes := do
  let 47::42::rest := raw.dropWhile (fun b => [9,10,32].contains b) | none
  let body ← nativeDocTail 1025 rest
  guard ((body.dropWhile (fun b => [9,10,13,32].contains b)).head? != some 47)
  return body

end AffineVC
