namespace AnyProof.Flow

inductive PairAtom where
  | cell | scalar | lit (n : Int)


def PairAtom.text (cell scalar : Bytes) : PairAtom → Bytes
  | .cell => cell
  | .scalar => scalar
  | .lit n => intervalNumber n

def PairAtom.eval (x v : Int) : PairAtom → Int
  | .cell => x
  | .scalar => v
  | .lit n => n

inductive PairExpr where
  | atom (a : PairAtom)
  | add (l r : PairAtom) | sub (l r : PairAtom)

def PairExpr.text (cell scalar : Bytes) : PairExpr → Bytes
  | .atom a => a.text cell scalar
  | .add l r => l.text cell scalar ++ ascii " + " ++ r.text cell scalar
  | .sub l r => l.text cell scalar ++ ascii " - " ++ r.text cell scalar

def PairExpr.eval (x v : Int) : PairExpr → Int
  | .atom a => a.eval x v
  | .add l r => l.eval x v + r.eval x v
  | .sub l r => l.eval x v - r.eval x v

inductive PairClause where
  | single (cell : Bool) (r : SignedRange)
  | relation (l : PairExpr) (op : Option SignedCmp) (r : PairExpr)

def PairClause.text (cell scalar : Bytes) : PairClause → Bytes
  | .single side r => r.rule (if side then cell else scalar)
  | .relation l op r =>
    l.text cell scalar ++ (match op with | none => ascii " == " | some c => c.text) ++
      r.text cell scalar

def PairClause.holds (x v : Int) : PairClause → Prop
  | .single side r => r.holds (if side then x else v)
  | .relation l none r => l.eval x v = r.eval x v
  | .relation l (some c) r => c.test (l.eval x v) (r.eval x v)

def pairRules (lang : ArrayLang) (m : FillMode) (f : FillNames) (cs : List PairClause) : List Bytes :=
  let lo := if m == .interval then f.lo else ascii "0"
  let hi := if m == .whole then ascii "len(" ++ f.buf ++ ascii ")" else f.hi
  let cells := ascii "each(" ++ f.buf ++ ascii ", " ++ lo ++ ascii ", " ++ hi ++ ascii ")"
  if [f.fn,f.buf,f.idx,f.lo,f.hi,f.val].contains (ascii "each") then []
  else storeRules lang m f ++ cs.map (PairClause.text cells f.val)

def pairInput (cs : List PairClause) (x v : Int) : Prop :=
  fits32 x ∧ fits32 v ∧ ∀ c ∈ cs, c.holds x v

def pairMeaning (lang : ArrayLang) (m : FillMode) (op : Adjust) (cs : List PairClause) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int), fits32 v →
    (∀ j, lo ≤ j → j < hi → ∀ x, xs[j]? = some x → pairInput cs x v) →
    remainingSafe op v hi lo xs ∧
    (fillDomain m xs lo hi → hi ≤ storeCap lang →
      Total (adjustStep lang op v hi) (lo,xs) (changedOnly xs lo hi (fun _ => op.eval v)) ∧
      ∀ out, IndexedExec (adjustBody op hi v) lo xs out ↔ Run (adjustStep lang op v hi) (lo,xs) out)

theorem pairAgreement (lang : ArrayLang) (m : FillMode) (op : Adjust) (cs : List PairClause)
    (safe : ∀ x v, pairInput cs x v → fits32 (op.eval v x)) : pairMeaning lang m op cs := by
  intro xs lo hi v typed cells
  have h : remainingSafe op v hi lo xs := fun j l u x read => safe x v (cells j l u x read)
  exact ⟨h, fun dom cap => adjustAgreement lang m op xs lo hi v dom cap typed h⟩

theorem pairFailure (lang : ArrayLang) (m : FillMode) (op : Adjust) (cs : List PairClause)
    (x v y : Int) (ok : pairInput cs x v) (eq : op.eval v x = y) (bad : ¬ fits32 y) :
    fillDomain m [x] 0 1 ∧ 1 ≤ storeCap lang ∧ adjustStep lang op v 1 (0,[x]) = none ∧
    ¬ pairMeaning lang m op cs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases m <;> simp [fillDomain]
  · unfold storeCap; split <;> decide
  · have reject : ¬ (0 < storeCap lang ∧ -2147483648 ≤ y ∧ y ≤ 2147483647) :=
      fun h => bad h.2
    simp [adjustStep,eq,reject]
  · intro h
    have cells : ∀ j : Nat, 0 ≤ j → j < 1 → ∀ z, [x][j]? = some z → pairInput cs z v := by
      intro j _ below z read
      have zero : j = 0 := by omega
      subst j
      simp at read
      subst z
      exact ok
    exact bad (eq ▸ (h [x] 0 1 v ok.2.1 cells).1 0 (by decide) (by decide) x rfl)

end AnyProof.Flow
