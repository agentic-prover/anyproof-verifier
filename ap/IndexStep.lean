/- A running sum may depend on the counter. A failed arithmetic step is a
   fault. Local updates preserve the caller's state and observable events. -/
namespace AffineVC
open AnyProof.Flow

structure IndexLoop where
  init : Expr
  limit : Expr

def readIndexLoop (lang : Dialect) (owner name raw : WordBytes) :
    Option (Words × IndexLoop) := do
  let ts ← if lang == .python then loopLines raw else loopTokens (raw.length+1) raw
  let args ← afterName lang owner name ts
  let (ids,tail) ← readBinders lang 3 args
  guard (!ids.isEmpty && ids.length <= 3 && ids.eraseDups == ids)
  let (acc,i,start,limit,step) ← loopBody lang ids tail
  guard (bindingAllowed lang acc && bindingAllowed lang i && i != acc && step == i)
  guard (!ids.contains i && !ids.contains acc)
  guard (lang != .python || !(name::acc::i::ids).contains (asciiWord "range"))
  return (ids,⟨start,limit⟩)

def indexClaim (ids : Words) (a b : WordBytes) (clip skipBase : Bool) :
    Option (WordBytes × IndexLoop) := do
  guard (!skipBase || a == [48])
  let base := if skipBase then [] else [40] ++ a ++ asciiWord ") + "
  let n := if clip then asciiWord "max((" ++ b ++ asciiWord "), 0)"
           else if ids.contains b then b else [40] ++ b ++ [41]
  let text := asciiWord "result == " ++ base ++ n ++ asciiWord " * (" ++ n ++ asciiWord " - 1) // 2"
  return (text,⟨← readArithmetic ids a,← readArithmetic ids b⟩)

noncomputable def runningStep {Heap Event : Type} (fixed : Bool) (limit : Int)
    (amount : Int → Int) : Step (Int × Int × Heap × List Event) (Int × Heap × List Event) := by
  classical
  exact fun (i,a,h,es) =>
    if i < limit then
      if branchSafe fixed a (amount i) 0 plusStep ∧ branchSafe fixed i 1 0 plusStep then
        some (.inl (branchValue fixed i 1 0 plusStep,
          branchValue fixed a (amount i) 0 plusStep,h,es))
      else none
    else some (.inr (a,h,es))

theorem runningSound {fixed : Bool} {limit : Int} {amount total : Int → Int}
    (next : ∀ i, 0 ≤ i → i < limit → total (i+1) = total i + amount i)
    (bounds : ∀ i, 0 ≤ i → i < limit →
      branchSafe fixed (total i) (amount i) 0 plusStep ∧ branchSafe fixed i 1 0 plusStep)
    {Heap Event : Type} (h : Heap) (es : List Event) :
    Total (runningStep fixed limit amount) (0,total 0,h,es)
      (fun out => out = (total (max limit 0),h,es)) := by
  let inv := fun (s : Int × Int × Heap × List Event) =>
    0 ≤ s.1 ∧ s.1 ≤ max limit 0 ∧ s.2 = (total s.1,h,es)
  apply invariantSound (inv := inv) (rank := fun s => (limit-s.1).toNat)
  · rintro ⟨i,a,u,events⟩ ⟨lo,hi,eq⟩
    change (a,u,events) = (total i,h,es) at eq
    obtain ⟨ha,hu,he⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
    subst a u events
    change 0 ≤ i at lo
    change i ≤ max limit 0 at hi
    by_cases enter : i < limit
    · obtain ⟨add,inc⟩ := bounds i lo enter
      simp only [runningStep, if_pos enter, if_pos (And.intro add inc),
                 branchValueAgreement inc, branchValueAgreement add]
      change (0 ≤ i+1 ∧ i+1 ≤ max limit 0 ∧
        (total i + amount i,h,es) = (total (i+1),h,es)) ∧
        (limit-(i+1)).toNat < (limit-i).toNat
      rw [next i lo enter]
      exact ⟨⟨by omega,by omega,rfl⟩, by omega⟩
    · have eq : i = max limit 0 := by omega
      simp only [runningStep,if_neg enter]
      rw [eq]
  · exact ⟨Int.le_refl 0,show 0 ≤ max limit 0 by omega,rfl⟩

def triangle (n : Int) := n * (n-1) / 2

theorem triangleNext (i : Int) : triangle (i+1) = triangle i + i := by
  unfold triangle
  rw [Int.add_sub_cancel, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
  omega

theorem triangleMono {i n : Int} (lo : 0 ≤ i) (hi : i ≤ n) : triangle i ≤ triangle n := by
  have a := Int.mul_le_mul_of_nonneg_left (show i-1 ≤ n-1 by omega) lo
  by_cases hn : n = 0
  · have eq : i = n := by omega
    rw [eq]
    exact Int.le_refl _
  have b := Int.mul_le_mul_of_nonneg_right hi (show 0 ≤ n-1 by omega)
  unfold triangle
  omega

def indexExec (fixed clip : Bool) (x y z : Int) (p : IndexLoop) : Prop :=
  let n := value x y z p.limit
  branchSafe fixed x y z p.init ∧ branchSafe fixed x y z p.limit ∧
  ∀ (Heap Event : Type) (h : Heap) (es : List Event),
    Total (runningStep fixed (branchValue fixed x y z p.limit) id)
      (0,branchValue fixed x y z p.init,h,es)
      (fun out => out = (value x y z p.init + triangle (if clip then max n 0 else n),h,es))

theorem indexSound {fixed clip : Bool} {x y z : Int} {p : IndexLoop} (cap : Int)
    (ha : branchSafe fixed x y z p.init) (hn : branchSafe fixed x y z p.limit)
    (domain : clip = false → 0 ≤ value x y z p.limit)
    (upper : fixed = true → max (value x y z p.limit) 0 ≤ cap ∧
      value x y z p.init + triangle cap ≤ 2147483647) : indexExec fixed clip x y z p := by
  refine ⟨ha,hn,?_⟩
  intro Heap Event h es
  rw [branchValueAgreement ha,branchValueAgreement hn]
  let n := value x y z p.limit
  let a := value x y z p.init
  let total := fun i => a + triangle i
  have bounds : ∀ i : Int, 0 ≤ i → i < n →
      branchSafe fixed (total i) (id i) 0 plusStep ∧ branchSafe fixed i 1 0 plusStep := by
    intro i lo hi
    by_cases fixedWidth : fixed = true
    · obtain ⟨hcap,limit⟩ := upper fixedWidth
      change max n 0 ≤ cap at hcap
      change a + triangle cap ≤ 2147483647 at limit
      have start : fits a := safeFits _ _ _ _ (ha fixedWidth)
      have count : fits n := safeFits _ _ _ _ (hn fixedWidth)
      have low := triangleMono (i := 0) (n := i) (by decide) lo
      have high := triangleMono (i := i+1) (n := cap) (by omega) (by omega)
      rw [triangleNext] at high
      have zero : triangle 0 = 0 := by decide
      rw [zero] at low
      simp only [branchSafe,plusStep,safe,value,total,id,fits] at *
      repeat' first | constructor | (intro) | omega
    · exact ⟨fun f => False.elim (fixedWidth f),fun f => False.elim (fixedWidth f)⟩
  have run := runningSound (total := total) (amount := id) (limit := n)
    (fun i _ _ => by simp [total,triangleNext,Int.add_assoc]) bounds h es
  have eq : (if clip then max n 0 else n) = max n 0 := by
    split
    · rfl
    · have pos : 0 ≤ n := domain (by cases clip <;> simp_all)
      omega
  have zero : total 0 = a := by simp [total,triangle]
  rw [zero] at run
  change Total _ _ (fun out => out = (a + triangle (if clip then max n 0 else n),h,es))
  rw [eq]
  exact run

end AffineVC
