/- Recognize one restricted Java documentation comment as whitespace.
   Reject Unicode escape introducers before tokenization, embedded slash,
   unterminated comments and further comment delimiters. -/
namespace AffineVC

def javaDocument (raw : WordBytes) : Option WordBytes := do
  guard (raw.all fun b => (b == 9 || b == 10 || b == 13 || (32 <= b && b < 127)) && b != 92)
  let beforeDoc := raw.takeWhile (· != 47)
  let 47::42::42::tail := raw.drop beforeDoc.length | none
  let body := tail.takeWhile (· != 47)
  let 47::suffix := tail.drop body.length | none
  guard (body.getLast? == some 42 && !suffix.contains 47)
  return beforeDoc ++ [32] ++ suffix

def documentedJava (raw : WordBytes) (check : WordBytes → Prop) : Prop :=
  ∃ source, javaDocument raw = some source ∧ check source

end AffineVC
