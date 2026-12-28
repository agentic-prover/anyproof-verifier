namespace AnyProof.Flow

inductive SignedCmp where
  | lt | le | gt | ge

def SignedCmp.text : SignedCmp → Bytes
  | .lt => ascii " < "
  | .le => ascii " <= "
  | .gt => ascii " > "
  | .ge => ascii " >= "

def SignedCmp.test (op : SignedCmp) (x y : Int) : Prop :=
  match op with
  | .lt => x < y
  | .le => x ≤ y
  | .gt => x > y
  | .ge => x ≥ y

inductive SignedRange where
  | interval (r : InputInterval)
  | compare (op : SignedCmp) (n : Int) (literalFirst : Bool)
  | both (left right : SignedRange)

def SignedRange.rule (name : Bytes) : SignedRange → Bytes
  | .interval r => r.rule name
  | .compare op n first =>
    if first then intervalNumber n ++ op.text ++ name
    else name ++ op.text ++ intervalNumber n
  | .both l r => l.rule name ++ ascii " and " ++ r.rule name

def SignedRange.holds (x : Int) : SignedRange → Prop
  | .interval r => r.contains x
  | .compare op n first => if first then op.test n x else op.test x n
  | .both l r => l.holds x ∧ r.holds x

def signedInput (r : Option SignedRange) (x : Int) : Prop :=
  fits32 x ∧ (match r with | none => True | some s => s.holds x)

def clip32 (l h : Int) : Int × Int :=
  (max (-2147483648) l, min 2147483647 h)

def SignedRange.bounds : SignedRange → Int × Int
  | .interval r => clip32 r.closed.1 r.closed.2
  | .compare .lt n false | .compare .gt n true => clip32 (-2147483648) (n-1)
  | .compare .le n false | .compare .ge n true => clip32 (-2147483648) n
  | .compare .gt n false | .compare .lt n true => clip32 (n+1) 2147483647
  | .compare .ge n false | .compare .le n true => clip32 n 2147483647
  | .both l r => (max l.bounds.1 r.bounds.1, min l.bounds.2 r.bounds.2)

theorem SignedRange.boundsExact (r : SignedRange) (x : Int) :
    (fits32 x ∧ r.holds x) ↔ r.bounds.1 ≤ x ∧ x ≤ r.bounds.2 := by
  induction r with
  | interval t =>
    have eq := t.normalize t.closed.1 t.closed.2 rfl x
    simp only [SignedRange.holds, SignedRange.bounds, clip32, fits32, eq]
    omega
  | compare op n first =>
    cases op <;> cases first <;>
      simp [SignedRange.bounds, SignedRange.holds, SignedCmp.test, clip32, fits32] <;> omega
  | both a b left right =>
    have shared : (fits32 x ∧ a.holds x ∧ b.holds x) ↔
        (fits32 x ∧ a.holds x) ∧ (fits32 x ∧ b.holds x) :=
      ⟨fun h => ⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩, fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
    simp only [SignedRange.holds, SignedRange.bounds, shared, left, right]
    omega

def signedBounds : Option SignedRange → Int × Int
  | none => (-2147483648,2147483647)
  | some r => r.bounds

theorem signedNormalize (r : Option SignedRange) (a b : Int) (limits : signedBounds r = (a,b)) :
    ∀ x, signedInput r x ↔ a ≤ x ∧ x ≤ b := by
  intro x
  cases r with
  | none =>
    simp [signedBounds] at limits
    simp [signedInput, fits32]
    omega
  | some t =>
    change t.bounds = (a,b) at limits
    have eq := t.boundsExact x
    rw [limits] at eq
    exact eq

def signedRules (lang : ArrayLang) (m : FillMode) (f : FillNames)
    (cell operand : Option SignedRange) (operandFirst : Bool) : List Bytes :=
  let lo := if m == .interval then f.lo else ascii "0"
  let hi := if m == .whole then ascii "len(" ++ f.buf ++ ascii ")" else f.hi
  let xs := cell.toList.map (SignedRange.rule
    (ascii "each(" ++ f.buf ++ ascii ", " ++ lo ++ ascii ", " ++ hi ++ ascii ")"))
  let vs := operand.toList.map (SignedRange.rule f.val)
  if [f.fn,f.buf,f.idx,f.lo,f.hi,f.val].contains (ascii "each") then []
  else storeRules lang m f ++ (if operandFirst then vs ++ xs else xs ++ vs)

-- Require equivalence, since the same translation is used for both a universal
-- postcondition and an existential overflow witness.
def exactSignedRules (lang : ArrayLang) (m : FillMode) (f : FillNames)
    (cell operand : Option SignedRange) (operandFirst : Bool)
    (a b c d : Int) (rules : List Bytes) : Prop :=
  signedRules lang m f cell operand operandFirst = rules ∧
  (∀ x, signedInput cell x ↔ a ≤ x ∧ x ≤ b) ∧
  (∀ v, signedInput operand v ↔ c ≤ v ∧ v ≤ d)

end AnyProof.Flow
