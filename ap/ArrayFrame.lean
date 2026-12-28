namespace AnyProof.Flow

/- A closed array body has no instructions to modify the input or issue
   external events. Keep both in the observable state through every step. -/
def observeArray {Event : Type} (cap : Nat) :
    Step (NativePC × List Int × List Event) (Int × List Int × List Event) :=
  fun (pc, xs, events) => do
    match ← sourceStep xs cap pc with
    | .inl next => return .inl (next,xs,events)
    | .inr r => return .inr (r,xs,events)

theorem liftObservation {Event : Type} (events : List Event) {xs : List Int} {cap : Nat}
    {pc : NativePC} {r : Int} (run : Run (sourceStep xs cap) pc r) :
    Run (observeArray cap) (pc,xs,events) (r,xs,events) := by
  induction run with
  | exit done => exact .exit (by simp [observeArray,done])
  | more move _ ih => exact .more (by simp [observeArray,move]) ih

def arrayContract (lang : ArrayLang) : Prop :=
  ∀ (xs : List Int), (∀ x ∈ xs, fits32 x) → xs.length ≤ arrayCap lang →
    ∀ (Event : Type) (events : List Event),
      Total (observeArray (arrayCap lang)) (.test 0 0,xs,events)
        (fun r => r.1 = xs.sum ∧ (xs.length = 0 → r.1 = 0) ∧ r.2 = (xs,events))

theorem arrayFrame (lang : ArrayLang) : arrayContract lang := by
  intro xs valid fits Event events
  have ok := arraySound lang xs valid fits
  obtain ⟨r, run⟩ := ok.1
  have observed := liftObservation events run
  refine ⟨⟨_,observed⟩, ?_⟩
  intro out other
  rw [nativeUnique other observed]
  have eq := ok.2 r run
  change r = xs.sum at eq
  refine ⟨eq, ?_, rfl⟩
  intro empty
  rw [List.length_eq_zero_iff.mp empty] at eq
  exact eq

end AnyProof.Flow
