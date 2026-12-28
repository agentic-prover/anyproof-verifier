import Std

/- The state may include variables, a program counter, a heap or a call stack.
   A missing step denotes a fault. A step can finish immediately or transfer
   control to any new state. No loop count or syntax is built into this rule. -/
namespace AnyProof.Flow

variable {State Result : Type}

abbrev Step (State Result : Type) := State → Option (Sum State Result)

inductive Run (step : Step State Result) : State → Result → Prop where
  | exit {s r} (stop : step s = some (.inr r)) : Run step s r
  | more {s t r} (move : step s = some (.inl t)) (tail : Run step t r) : Run step s r

def SafeStep (step : Step State Result) (inv : State → Prop) (post : Result → Prop)
    (rank : State → Nat) : Prop :=
  ∀ s, inv s →
    match step s with
    | none => False
    | some (.inr r) => post r
    | some (.inl t) => inv t ∧ rank t < rank s

def Total (step : Step State Result) (entry : State) (post : Result → Prop) : Prop :=
  (∃ r, Run step entry r) ∧ ∀ r, Run step entry r → post r

theorem invariantSound {step : Step State Result} {inv : State → Prop} {post : Result → Prop}
    {rank : State → Nat} (preserve : SafeStep step inv post rank)
    {entry : State} (init : inv entry) : Total step entry post := by
  constructor
  · suffices ∀ n : Nat, ∀ s, inv s → rank s ≤ n → ∃ r, Run step s r from
      this (rank entry) entry init (by omega)
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s valid bound
      have next := preserve s valid
      cases eq : step s with
      | none => rw [eq] at next; exact False.elim next
      | some action =>
        cases action with
        | inr r => exact ⟨r, .exit eq⟩
        | inl t =>
          rw [eq] at next
          change inv t ∧ rank t < rank s at next
          obtain ⟨r, tail⟩ := ih (rank t) (Nat.lt_of_lt_of_le next.2 bound) t next.1 (by omega)
          exact ⟨r, .more eq tail⟩
  · intro r run
    induction run with
    | exit stop =>
      have next := preserve _ init
      rw [stop] at next
      exact next
    | more move _ ih =>
      have next := preserve _ init
      rw [move] at next
      exact ih next.1

end AnyProof.Flow
