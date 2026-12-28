/- An eventful or unknown operation cannot have a clean observation.
   The only local operations in this fragment are reads of value arguments,
   the literal zero and subtraction of two such arguments. -/
namespace AffineVC

inductive SizeEvent where
  | externalRead | write | io | allocation | call | exception | unknown

def sizeEvents : Expr → List SizeEvent
  | .x | .y | .lit 0 => []
  | .minus a b => sizeEvents a ++ sizeEvents b
  | _ => [.unknown]

def sizeLocal (b : Branch) : Prop :=
  sizeEvents b.test.lhs ++ sizeEvents b.test.rhs = [] ∧
  sizeEvents b.yes = [] ∧ sizeEvents b.no = []

def sizeNormal (x y : Int) (b : Branch) : Prop :=
  ∃ r, fitsSize r ∧ sizeRun x y b (fun v => v = r)

theorem sizeReturns {x y : Int} {b : Branch} {post : Int → Prop}
    (run : sizeRun x y b post) : sizeNormal x y b := by
  by_cases h : sizeTest x y b.test
  · have safe := (run.1 h).1
    exact ⟨value x y 0 b.yes, safe, fun _ => ⟨safe,sizeAgreement safe⟩, fun n => False.elim (n h)⟩
  · have safe := (run.2 h).1
    exact ⟨value x y 0 b.no, safe, fun p => False.elim (h p), fun _ => ⟨safe,sizeAgreement safe⟩⟩

def sizeText (kind claim : WordBytes) : Bool :=
  (kind == asciiWord "effects" &&
    [asciiWord "No side effects", asciiWord "none", asciiWord "no mutation, state write or I/O",
     asciiWord "none: pure function, no mutable state read or written"].contains claim) ||
  (kind == asciiWord "raises" &&
    [asciiWord "No exceptions", asciiWord "never", asciiWord "No exceptions for valid inputs",
     asciiWord "None for valid inputs"].contains claim)

def sizeFrame (name raw kind claim : WordBytes) (rules : Words) : Prop :=
  sizeText kind claim = true ∧
  ∃ ids b, readSize name raw = some (ids,b) ∧ sizeLocal b ∧
    (∃ x y, fitsSize x ∧ fitsSize y ∧ textRequires false ids rules x y 0) ∧
    ∀ x y, fitsSize x → fitsSize y → textRequires false ids rules x y 0 → sizeNormal x y b

theorem sizeFrameSound {name raw kind claim equation : WordBytes} {rules ids : Words} {b : Branch}
    (accepted : sizeText kind claim = true) (parsed : readSize name raw = some (ids,b))
    (quiet : sizeLocal b) (receipt : sizeContract name raw equation rules) :
    sizeFrame name raw kind claim rules := by
  obtain ⟨other,branch,h,point,run⟩ := receipt
  rw [parsed] at h
  cases Option.some.inj h
  exact ⟨accepted,ids,b,parsed,quiet,point,fun x y a c d => sizeReturns (run x y a c d)⟩

end AffineVC
