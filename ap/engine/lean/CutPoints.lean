/-
Soundness of inductive assertions at cut points, for an arbitrary transition
system. This is the meta-theorem behind the general VC generator: it is enough
to annotate a set of cut states (function entry and loop heads) and to check
every cut-free path segment that starts in an annotated cut state.

Status: kernel-checked by Lean 4.24.0 with no axioms beyond the standard three.
Not yet connected: a Lean definition of the AIR step relation, and a proof (or
per-program validation) that the obligations emitted by ap/engine/vc.py imply
the hypothesis `segments` below. Until then the VC generator stays trusted.
-/
namespace AnyProof

/-- A transition system with designated fault states. -/
structure System (σ : Type) where
  step : σ → σ → Prop
  fault : σ → Prop

/-- States reachable from an initial state. -/
inductive Reach {σ : Type} (S : System σ) (init : σ → Prop) : σ → Prop
  | start {s : σ} : init s → Reach S init s
  | next {s t : σ} : Reach S init s → S.step s t → Reach S init t

/-- Floyd's principle: an inductive, fault-excluding assertion holds on every
reachable state, so no reachable state is a fault. -/
theorem floyd {σ : Type} (S : System σ) (init inv : σ → Prop)
    (base : ∀ s, init s → inv s)
    (pres : ∀ s t, inv s → S.step s t → inv t)
    (safe : ∀ s, inv s → ¬ S.fault s) :
    ∀ s, Reach S init s → inv s ∧ ¬ S.fault s := by
  intro s r
  induction r with
  | start hi => exact ⟨base _ hi, safe _ (base _ hi)⟩
  | next _ st ih => exact ⟨pres _ _ ih.1 st, safe _ (pres _ _ ih.1 st)⟩

/-- A path of at least one step whose intermediate states are not cut states. -/
inductive Seg {σ : Type} (S : System σ) (cut : σ → Prop) : σ → σ → Prop
  | one {s t : σ} : S.step s t → Seg S cut s t
  | more {s m t : σ} : Seg S cut s m → ¬ cut m → S.step m t → Seg S cut s t

/-- Cut-point soundness. If initial states are annotated cut states, annotated
cut states are not faults, and every cut-free segment leaving an annotated cut
state avoids faults and re-establishes the annotation at the next cut state,
then no reachable state is a fault and every reachable cut state satisfies its
annotation. Loops need no bound: each traversal of a loop is one segment. -/
theorem cutPointSound {σ : Type} (S : System σ) (init cut ann : σ → Prop)
    (entry : ∀ s, init s → cut s ∧ ann s)
    (here : ∀ s, cut s → ann s → ¬ S.fault s)
    (segments : ∀ s t, cut s → ann s → Seg S cut s t → ¬ S.fault t ∧ (cut t → ann t)) :
    ∀ t, Reach S init t → ¬ S.fault t ∧ (cut t → ann t) := by
  let inv : σ → Prop := fun t => (cut t ∧ ann t) ∨ (∃ s, cut s ∧ ann s ∧ Seg S cut s t ∧ ¬ cut t)
  have close : ∀ s t, cut s → ann s → Seg S cut s t → inv t := by
    intro s t hc ha hs
    by_cases hct : cut t
    · exact Or.inl ⟨hct, (segments s t hc ha hs).2 hct⟩
    · exact Or.inr ⟨s, hc, ha, hs, hct⟩
  have key := floyd S init inv
    (fun s hi => Or.inl (entry s hi))
    (fun s t hinv st => by
      cases hinv with
      | inl h => exact close s t h.1 h.2 (Seg.one st)
      | inr h =>
        obtain ⟨s0, hc, ha, hs, hn⟩ := h
        exact close s0 t hc ha (Seg.more hs hn st))
    (fun s hinv => by
      cases hinv with
      | inl h => exact here s h.1 h.2
      | inr h =>
        obtain ⟨s0, hc, ha, hs, _⟩ := h
        exact (segments s0 s hc ha hs).1)
  intro t r
  have h := key t r
  refine ⟨h.2, fun hct => ?_⟩
  cases h.1 with
  | inl h1 => exact h1.2
  | inr h1 =>
    obtain ⟨_, _, _, _, hn⟩ := h1
    exact absurd hct hn

end AnyProof

#print axioms AnyProof.floyd
#print axioms AnyProof.cutPointSound
