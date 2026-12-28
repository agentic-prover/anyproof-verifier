/- An immutable array with checked indexing. The update may operate on any
   state, including tuples. The specification is independent of the index. -/
namespace AnyProof.Flow

variable {Element Acc : Type}

def indexed (xs : List Element) (update : Acc → Element → Option Acc) :
    Step (Nat × Acc) Acc := fun s => do
  if s.1 < xs.length then
    let item ← xs[s.1]?
    let acc ← update s.2 item
    return .inl (s.1+1, acc)
  else return .inr s.2

def prefixInvariant (xs : List Element) (start : Acc) (spec : Acc → Element → Acc)
    (s : Nat × Acc) : Prop :=
  s.1 ≤ xs.length ∧ s.2 = (xs.take s.1).foldl spec start

theorem indexedSound (xs : List Element) (start : Acc) (spec : Acc → Element → Acc)
    (update : Acc → Element → Option Acc)
    (body : ∀ i, (h : i < xs.length) →
      update ((xs.take i).foldl spec start) xs[i] =
        some (spec ((xs.take i).foldl spec start) xs[i])) :
    Total (indexed xs update) (0, start) (fun r => r = xs.foldl spec start) := by
  apply invariantSound (inv := prefixInvariant xs start spec) (rank := fun s => xs.length - s.1)
  · rintro ⟨i, acc⟩ ⟨bound, eq⟩
    change i ≤ xs.length at bound
    change acc = (xs.take i).foldl spec start at eq
    subst acc
    by_cases h : i < xs.length
    · simp only [indexed, h, if_true, List.getElem?_eq_getElem h, Option.bind_some,
                 Option.bind_eq_bind, body i h, pure]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [List.take_succ_eq_append_getElem h, List.foldl_append]
      rfl
    · have done : i = xs.length := by omega
      subst i
      simp [indexed]
  · simp [prefixInvariant]

theorem sumFold (xs : List Int) (acc : Int) :
    xs.foldl (· + ·) acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

theorem sumSound (xs : List Int) :
    Total (indexed xs (fun a b => some (a + b))) (0, 0) (fun r => r = xs.sum) := by
  have ok := indexedSound xs 0 (· + ·) (fun a b => some (a + b)) (by intros; rfl)
  simpa [sumFold] using ok

end AnyProof.Flow
