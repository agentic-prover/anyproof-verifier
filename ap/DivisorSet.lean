namespace AnyProof.Flow

-- The outer list preserves separate requires clauses. The inner list preserves
-- comparison order and "and" separators inside each clause.
structure DivSet where
  groups : List (List DivGuard)

def DivSet.rules (s : DivSet) (name : Bytes) : List Bytes :=
  s.groups.map fun group =>
    List.intercalate (ascii " and ") (group.map fun g => g.rule name)

def DivSet.holds (s : DivSet) (v : Int) : Prop :=
  ∀ group ∈ s.groups, ∀ g ∈ group, g.holds v

theorem DivSet.safe (s : DivSet) (op : PyAdjust) (exclude : ¬s.holds 0) :
    ∀ (lo hi : Nat) (v : Int), s.holds v → pyDomain op lo hi v := by
  intro lo hi v accepted _
  left
  intro zero
  exact exclude (zero ▸ accepted)

end AnyProof.Flow
