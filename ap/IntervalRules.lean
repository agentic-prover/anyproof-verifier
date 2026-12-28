namespace AnyProof.Flow

inductive InputInterval where
  | point (x : Int)
  | span (a : Int) (openLeft : Bool) (b : Int) (openRight : Bool)

def InputInterval.contains (r : InputInterval) (x : Int) : Prop :=
  match r with
  | .point n => x = n
  | .span a l b h => (if l then a < x else a ≤ x) ∧ (if h then x < b else x ≤ b)

def InputInterval.closed : InputInterval → Int × Int
  | .point n => (n, n)
  | .span a l b h => (if l then a + 1 else a, if h then b - 1 else b)

theorem InputInterval.normalize (r : InputInterval) (a b : Int)
    (limits : r.closed = (a,b)) : ∀ x, r.contains x ↔ a ≤ x ∧ x ≤ b := by
  intro x
  cases r with
  | point n =>
    simp [InputInterval.closed] at limits
    simp only [InputInterval.contains]
    omega
  | span m l n h =>
    cases l <;> cases h <;>
      simp [InputInterval.closed] at limits <;>
      simp [InputInterval.contains] <;> omega

-- A non-byte prevents the ten-digit renderer from silently truncating a numeral.
def intervalNumber (n : Int) : Bytes :=
  if n.natAbs < 10000000000 then rangeText n else [256]

def InputInterval.rule (r : InputInterval) (term : Bytes) : Bytes :=
  match r with
  | .point n => term ++ ascii " == " ++ intervalNumber n
  | .span a l b h =>
    intervalNumber a ++ (if l then ascii " < " else ascii " <= ") ++ term ++
    (if h then ascii " < " else ascii " <= ") ++ intervalNumber b

def intervalRules (lang : ArrayLang) (m : FillMode) (f : FillNames)
    (cell operand : InputInterval) : List Bytes :=
  let lo := if m == .interval then f.lo else ascii "0"
  let hi := if m == .whole then ascii "len(" ++ f.buf ++ ascii ")" else f.hi
  if [f.fn,f.buf,f.idx,f.lo,f.hi,f.val].contains (ascii "each") then []
  else storeRules lang m f ++
    [cell.rule (ascii "each(" ++ f.buf ++ ascii ", " ++ lo ++ ascii ", " ++ hi ++ ascii ")"),
     operand.rule f.val]

def exactIntervals (lang : ArrayLang) (m : FillMode) (f : FillNames)
    (cell operand : InputInterval) (a b c d : Int) (rules : List Bytes) : Prop :=
  intervalRules lang m f cell operand = rules ∧
  (∀ x, cell.contains x ↔ a ≤ x ∧ x ≤ b) ∧
  (∀ v, operand.contains v ↔ c ≤ v ∧ v ≤ d)

end AnyProof.Flow
