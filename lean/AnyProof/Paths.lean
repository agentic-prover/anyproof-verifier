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

/-! ### Outcomes in general: declared errors, end states, runs that do not end

`O` is whatever a run can end with: a value together with the final state of the arguments, or an
error of some class. `Ends x o` says that the real function, started on `x`, ends with `o`; an input
on which it does not end has no such `o`. `Meets x o` is the contract: for a value the ensures
clauses, for an error that a `raises` clause allows it on this very input. -/

structure PathO (X O : Type) where
  decs : List (Dec X)
  out : X → O

def ClosedO {X O : Type} (pre : X → Prop) (P : List (PathO X O)) : Prop :=
  ∀ τ, τ ∈ P → ∀ (p : List (Dec X)) (d : Dec X) (rest : List (Dec X)), τ.decs = p ++ d :: rest →
    ∀ x, pre x → Holds x p → ¬ d x →
      ∃ τ', τ' ∈ P ∧ ∃ (d' : Dec X) (s : List (Dec X)), τ'.decs = p ++ d' :: s ∧ d' x

theorem coverageO {X O : Type} (pre : X → Prop) (P : List (PathO X O)) (nonempty : P ≠ [])
    (closed : ClosedO pre P) : ∀ x, pre x → ∃ τ, τ ∈ P ∧ Holds x τ.decs := by
  intro x hx
  have h := coverage pre (P.map fun τ => (⟨τ.decs, fun y => some (τ.out y)⟩ : Path X O))
    (by simpa using nonempty)
    (by
      intro τ hτ p d rest hd y hy hp hn
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      obtain ⟨σ', hσ', d', s, hs, hd'⟩ := closed σ hσ p d rest hd y hy hp hn
      exact ⟨_, List.mem_map.mpr ⟨σ', hσ', rfl⟩, d', s, hs, hd'⟩) x hx
  obtain ⟨τ, hτ, hh⟩ := h
  obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
  exact ⟨σ, hσ, hh⟩

/-- Total correctness. `faithful` is assumption A1: on an input that satisfies the decisions of a
recorded path the real function ends, with the recorded outcome. -/
theorem sound_outcomes {X O : Type} (Ends : X → O → Prop) (pre : X → Prop) (Meets : X → O → Prop)
    (P : List (PathO X O)) (nonempty : P ≠ [])
    (faithful : ∀ τ, τ ∈ P → ∀ x, Holds x τ.decs → Ends x (τ.out x))
    (closed : ClosedO pre P)
    (checked : ∀ τ, τ ∈ P → ∀ x, pre x → Holds x τ.decs → Meets x (τ.out x)) :
    ∀ x, pre x → ∃ o, Ends x o ∧ Meets x o := by
  intro x hx
  obtain ⟨τ, hτ, hh⟩ := coverageO pre P nonempty closed x hx
  exact ⟨_, faithful τ hτ x hh, checked τ hτ x hx hh⟩

/-- Total correctness for EVERY run. `Diverges x` says that some run on `x` does not end. `alike` is assumption
A2: on an allowed input all runs behave alike, so if one ends with `o`, none runs on and all end with `o`. Both
assumptions are needed only for inputs that satisfy `pre`. -/
theorem sound_every {X O : Type} (Ends : X → O → Prop) (Diverges : X → Prop) (pre : X → Prop) (Meets : X → O → Prop)
    (P : List (PathO X O)) (nonempty : P ≠ [])
    (alike : ∀ x, pre x → ∀ o, Ends x o → ¬ Diverges x ∧ ∀ o', Ends x o' → o' = o)
    (faithful : ∀ τ, τ ∈ P → ∀ x, pre x → Holds x τ.decs → Ends x (τ.out x))
    (closed : ClosedO pre P)
    (checked : ∀ τ, τ ∈ P → ∀ x, pre x → Holds x τ.decs → Meets x (τ.out x)) :
    ∀ x, pre x → ¬ Diverges x ∧ (∃ o, Ends x o) ∧ ∀ o, Ends x o → Meets x o := by
  intro x hx
  obtain ⟨τ, hτ, hh⟩ := coverageO pre P nonempty closed x hx
  have he := faithful τ hτ x hx hh
  obtain ⟨hd, hu⟩ := alike x hx _ he
  exact ⟨hd, ⟨_, he⟩, fun o' ho' => hu o' ho' ▸ checked τ hτ x hx hh⟩

/-! ### Loops cut at their heads

A state `S` says at which head the run is, with all variables and the original input. A segment runs
from a head to the next head (`inl`) or to the end of the function (`inr`). -/

inductive Reaches {S O : Type} (Seg : S → S ⊕ O → Prop) : S → O → Prop
  | done {s o} : Seg s (.inr o) → Reaches Seg s o
  | next {s t o} : Seg s (.inl t) → Reaches Seg t o → Reaches Seg s o

/-- Partial correctness: if the paths recorded for the segments are closed under the invariant and
each of them ends in a state with the invariant or in an outcome that meets the contract, every run
that starts with the invariant and ends meets the contract. The invariant is checked, not trusted. -/
theorem sound_cut {S O : Type} (Seg : S → S ⊕ O → Prop) (Inv : S → Prop) (Meets : S → O → Prop)
    (kept : ∀ s t o, Seg s (.inl t) → Meets t o → Meets s o)
    (P : List (PathO S (S ⊕ O))) (nonempty : P ≠ [])
    (faithful : ∀ τ, τ ∈ P → ∀ s, Inv s → Holds s τ.decs → ∀ r, Seg s r → r = τ.out s)
    (closed : ClosedO Inv P)
    (checked : ∀ τ, τ ∈ P → ∀ s, Inv s → Holds s τ.decs →
      match τ.out s with | .inl t => Inv t | .inr o => Meets s o) :
    ∀ s o, Reaches Seg s o → Inv s → Meets s o := by
  have step : ∀ s r, Inv s → Seg s r → match r with | .inl t => Inv t | .inr o => Meets s o := by
    intro s r hs hr
    obtain ⟨τ, hτ, hh⟩ := coverageO Inv P nonempty closed s hs
    have h := checked τ hτ s hs hh
    rw [← faithful τ hτ s hs hh r hr] at h
    exact h
  intro s o h
  induction h with
  | done hd => intro hs; exact step _ _ hs hd
  | next hn _ ih => intro hs; exact kept _ _ _ hn (ih (step _ _ hs hn))

/-- The whole function: the segment from the entry to the first head (or to an end before any loop) is
explored under the precondition, the others under the invariant. -/
theorem sound_cut_entry {X S O : Type} (Entry : X → S ⊕ O → Prop) (Seg : S → S ⊕ O → Prop)
    (pre : X → Prop) (Inv : S → Prop) (MeetsX : X → O → Prop) (Meets : S → O → Prop)
    (kept₀ : ∀ x s o, Entry x (.inl s) → Meets s o → MeetsX x o)
    (kept : ∀ s t o, Seg s (.inl t) → Meets t o → Meets s o)
    (P₀ : List (PathO X (S ⊕ O))) (nonempty₀ : P₀ ≠ [])
    (faithful₀ : ∀ τ, τ ∈ P₀ → ∀ x, pre x → Holds x τ.decs → ∀ r, Entry x r → r = τ.out x)
    (closed₀ : ClosedO pre P₀)
    (checked₀ : ∀ τ, τ ∈ P₀ → ∀ x, pre x → Holds x τ.decs →
      match τ.out x with | .inl t => Inv t | .inr o => MeetsX x o)
    (P : List (PathO S (S ⊕ O))) (nonempty : P ≠ [])
    (faithful : ∀ τ, τ ∈ P → ∀ s, Inv s → Holds s τ.decs → ∀ r, Seg s r → r = τ.out s)
    (closed : ClosedO Inv P)
    (checked : ∀ τ, τ ∈ P → ∀ s, Inv s → Holds s τ.decs →
      match τ.out s with | .inl t => Inv t | .inr o => Meets s o) :
    ∀ x o, pre x → (Entry x (.inr o) ∨ ∃ s, Entry x (.inl s) ∧ Reaches Seg s o) → MeetsX x o := by
  intro x o hx h
  obtain ⟨τ, hτ, hh⟩ := coverageO pre P₀ nonempty₀ closed₀ x hx
  have c := checked₀ τ hτ x hx hh
  cases h with
  | inl hd => rw [← faithful₀ τ hτ x hx hh _ hd] at c; exact c
  | inr hs =>
    obtain ⟨s, hs, hr⟩ := hs
    rw [← faithful₀ τ hτ x hx hh _ hs] at c
    exact kept₀ x s o hs (sound_cut Seg Inv Meets kept P nonempty faithful closed checked s o hr c)

end AnyProof.Paths

#print axioms AnyProof.Paths.sound
#print axioms AnyProof.Paths.sound_outcomes
#print axioms AnyProof.Paths.sound_cut
#print axioms AnyProof.Paths.sound_every
#print axioms AnyProof.Paths.sound_cut_entry
