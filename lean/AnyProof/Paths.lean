/-
Soundness of a proof by path coverage (traced execution, `ap/engine/universal.py`).

Independent of any programming language. A path is a finite list of decisions (predicates
over the input) with the result it produces. The checker reports a proof when
  * the explored set is closed: wherever an input can leave an explored path, some
    explored path continues with it (`Closed`), and
  * on every explored path the contract holds (`holdsOn`).
The theorem says what then follows for the real function, given that the tracer is
faithful (`Faithful`), which is the assumption this file does not discharge.
-/
namespace AnyProof.Paths

/-- A decision of an execution: a branch outcome, a passed failure check, a pinned value. -/
abbrev Dec (X : Type) := X → Prop

/-- The input satisfies every decision of a prefix. -/
def Holds {X : Type} (x : X) : List (Dec X) → Prop
  | [] => True
  | d :: ds => d x ∧ Holds x ds

theorem holds_append {X : Type} (x : X) (p q : List (Dec X)) :
    Holds x (p ++ q) ↔ Holds x p ∧ Holds x q := by
  induction p with
  | nil => simp [Holds]
  | cons d ds ih => simp [Holds, ih, and_assoc]

/-- One explored path: its decisions and its outcome (`none` is a failure). -/
structure Path (X V : Type) where
  decs : List (Dec X)
  out : X → Option V

/-- Whenever an admitted input follows an explored path up to some decision and then departs
from it, an explored path shares that prefix and continues with a decision true of the input.
This is what the checker establishes branch by branch: the alternative is unsatisfiable (no
such input), or it was executed. -/
def Closed {X V : Type} (pre : X → Prop) (P : List (Path X V)) : Prop :=
  ∀ τ, τ ∈ P → ∀ (p : List (Dec X)) (d : Dec X) (rest : List (Dec X)), τ.decs = p ++ d :: rest →
    ∀ x, pre x → Holds x p → ¬ d x →
      ∃ τ', τ' ∈ P ∧ ∃ (d' : Dec X) (s : List (Dec X)), τ'.decs = p ++ d' :: s ∧ d' x

theorem bounded {X V : Type} (P : List (Path X V)) : ∃ b, ∀ τ, τ ∈ P → τ.decs.length ≤ b := by
  induction P with
  | nil => exact ⟨0, by simp⟩
  | cons a as ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max a.decs.length b, ?_⟩
    intro τ hτ
    cases List.mem_cons.mp hτ with
    | inl h => subst h; exact Nat.le_max_left _ _
    | inr h => exact Nat.le_trans (hb τ h) (Nat.le_max_right _ _)

/-- Lemma 1 (coverage): every admitted input follows some explored path to its end. -/
theorem coverage {X V : Type} (pre : X → Prop) (P : List (Path X V))
    (nonempty : P ≠ []) (closed : Closed pre P) :
    ∀ x, pre x → ∃ τ, τ ∈ P ∧ Holds x τ.decs := by
  intro x hx
  obtain ⟨b, hb⟩ := bounded P
  have walk : ∀ (n : Nat) (p : List (Dec X)), b ≤ p.length + n →
      (∃ τ, τ ∈ P ∧ ∃ rest, τ.decs = p ++ rest) → Holds x p → ∃ τ, τ ∈ P ∧ Holds x τ.decs := by
    intro n
    induction n with
    | zero =>
      intro p hlen ⟨τ, hτ, rest, hrest⟩ hp
      have hl := hb τ hτ
      rw [hrest, List.length_append] at hl
      have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      exact ⟨τ, hτ, by rw [hrest, List.append_nil]; exact hp⟩
    | succ n ih =>
      intro p hlen ⟨τ, hτ, rest, hrest⟩ hp
      cases rest with
      | nil => exact ⟨τ, hτ, by rw [hrest, List.append_nil]; exact hp⟩
      | cons d r =>
        cases Classical.em (d x) with
        | inl hd =>
          apply ih (p ++ [d])
          · rw [List.length_append]; simp; omega
          · exact ⟨τ, hτ, r, by rw [hrest]; simp⟩
          · exact (holds_append x p [d]).mpr ⟨hp, hd, trivial⟩
        | inr hd =>
          obtain ⟨τ', hτ', d', s, hs, hd'⟩ := closed τ hτ p d r hrest x hx hp hd
          apply ih (p ++ [d'])
          · rw [List.length_append]; simp; omega
          · exact ⟨τ', hτ', s, by rw [hs]; simp⟩
          · exact (holds_append x p [d']).mpr ⟨hp, hd', trivial⟩
  cases P with
  | nil => exact absurd rfl nonempty
  | cons a as =>
    exact walk b [] (by simp) ⟨a, List.mem_cons_self, a.decs, by simp⟩ trivial

/-- The tracer is faithful to the real function `run`: an input that satisfies the decisions
of a recorded path produces, for real, that path's outcome. ASSUMED, not proved here. -/
def Faithful {X V : Type} (run : X → Option V) (P : List (Path X V)) : Prop :=
  ∀ τ, τ ∈ P → ∀ x, Holds x τ.decs → run x = τ.out x

/-- What the solver establishes per path: no admitted input on it fails or breaks `post`. -/
def holdsOn {X V : Type} (pre : X → Prop) (post : X → V → Prop) (P : List (Path X V)) : Prop :=
  ∀ τ, τ ∈ P → ∀ x, pre x → Holds x τ.decs → ∃ v, τ.out x = some v ∧ post x v

/-- Soundness of "proved on every path": for every admitted input the real function returns
a value, and the value satisfies the postcondition. -/
theorem sound {X V : Type} (run : X → Option V) (pre : X → Prop) (post : X → V → Prop)
    (P : List (Path X V)) (nonempty : P ≠ []) (faithful : Faithful run P)
    (closed : Closed pre P) (checked : holdsOn pre post P) :
    ∀ x, pre x → ∃ v, run x = some v ∧ post x v := by
  intro x hx
  obtain ⟨τ, hτ, hfollow⟩ := coverage pre P nonempty closed x hx
  obtain ⟨v, hv, hpost⟩ := checked τ hτ x hx hfollow
  exact ⟨v, by rw [faithful τ hτ x hfollow]; exact hv, hpost⟩

end AnyProof.Paths

#print axioms AnyProof.Paths.sound
