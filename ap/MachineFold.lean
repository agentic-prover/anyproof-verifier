/- Bounded indexed traversal. A failed signed operation or invalid load
   faults. Proving only the final mathematical result fits would be unsound. -/
namespace AnyProof.Flow

def fits32 (x : Int) : Prop := -2147483648 ≤ x ∧ x ≤ 2147483647

def checkedAdd64 (a x : Int) : Option Int :=
  if -9223372036854775808 ≤ a+x ∧ a+x ≤ 9223372036854775807 then some (a+x)
  else none

theorem sumBounds (xs : List Int) (valid : ∀ x ∈ xs, fits32 x) :
    -2147483648 * (xs.length : Int) ≤ xs.sum ∧ xs.sum ≤ 2147483647 * (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := valid x (by simp)
    unfold fits32 at head
    have tail := ih (fun y hy => valid y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons]
    omega

theorem prefixSafe (xs : List Int) (valid : ∀ x ∈ xs, fits32 x)
    (limit : xs.length ≤ 4294967295) (i : Nat) (hi : i < xs.length) :
    checkedAdd64 ((xs.take i).foldl (· + ·) 0) xs[i] =
      some ((xs.take i).foldl (· + ·) 0 + xs[i]) := by
  have bound := sumBounds (xs.take i) (fun y hy => valid y (List.mem_of_mem_take hy))
  have item := valid xs[i] (List.getElem_mem hi)
  unfold fits32 at item
  rw [List.length_take] at bound
  rw [sumFold, Int.zero_add]
  unfold checkedAdd64
  rw [if_pos (by omega)]

/- The guard on the successor models a bounded induction variable.
   The accumulator and the index can have different machine widths. -/
def boundedStep (xs : List Int) (cap : Nat) : Step (Nat × Int) Int := fun s => do
  if s.1 < xs.length then
    let x ← xs[s.1]?
    let a ← checkedAdd64 s.2 x
    guard (s.1 + 1 ≤ cap)
    return .inl (s.1 + 1,a)
  else return .inr s.2

theorem machineFold (xs : List Int) (cap : Nat) (valid : ∀ x ∈ xs, fits32 x)
    (limit : xs.length ≤ 4294967295) (fits : xs.length ≤ cap) :
    Total (boundedStep xs cap) (0,0) (fun r => r = xs.sum) := by
  have eq : boundedStep xs cap = indexed xs checkedAdd64 := by
    funext s
    by_cases h : s.1 < xs.length
    · have ok : s.1 + 1 ≤ cap := by omega
      simp [boundedStep, indexed, h, guard, ok]
    · simp [boundedStep, indexed, h]
  rw [eq]
  have ok := indexedSound xs 0 (· + ·) checkedAdd64 (prefixSafe xs valid limit)
  simpa [sumFold] using ok

end AnyProof.Flow
