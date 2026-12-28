namespace AnyProof.Flow

theorem emptyCall (cs : List PairClause) (v : Int) :
    callDomain cs [] 0 0 v ↔ operandInput cs v := by
  simp [callDomain]

theorem singleCall (cs : List PairClause) (x v : Int) :
    callDomain cs [x] 0 1 v ↔ operandInput cs v ∧ pairInput cs x v := by
  constructor
  · intro h
    exact ⟨h.1, h.2 0 (by decide) (by decide) x rfl⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro j _ lt z read
    have zero : j = 0 := by omega
    subst j
    simp at read
    subst z
    exact h.2

def rejectedCall (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (caller helper : List PairClause) (xs : List Int) (v : Int) : Prop :=
  fillDomain m xs 0 xs.length ∧ xs.length ≤ storeCap lang ∧
  callDomain caller xs 0 xs.length v ∧ ¬ callDomain helper xs 0 xs.length v ∧
  ¬ forwardingMeaning lang m op caller helper

theorem rejectCall (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (caller helper : List PairClause) (xs : List Int) (v : Int)
    (cap : xs.length ≤ storeCap lang) (allowed : callDomain caller xs 0 xs.length v)
    (bad : ¬ callDomain helper xs 0 xs.length v) :
    rejectedCall lang m op caller helper xs v := by
  have dom : fillDomain m xs 0 xs.length := by cases m <;> simp [fillDomain]
  exact ⟨dom, cap, allowed, bad, fun h => bad (h xs 0 xs.length v dom cap allowed).1⟩

end AnyProof.Flow
