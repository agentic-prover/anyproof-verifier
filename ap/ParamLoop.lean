/- A loop-invariant argument may be positive, zero or negative. The
   source and claim readers recover the same three expressions. -/
namespace AffineVC

structure ParamLoop where
  init : Expr
  limit : Expr
  amount : Expr

def readParamLoop (lang : Dialect) (owner name raw : WordBytes) :
    Option (Words × ParamLoop) := do
  let ts ← if lang == .python then loopLines raw else loopTokens (raw.length+1) raw
  let args ← afterName lang owner name ts
  let (ids,tail) ← readBinders lang 3 args
  guard (!ids.isEmpty && ids.length <= 3 && ids.eraseDups == ids)
  let (acc,i,start,limit,step) ← loopBody lang ids tail
  guard (bindingAllowed lang acc && (bindingAllowed lang i || (lang == .rust && i == [95])))
  guard (i != acc && !ids.contains i && !ids.contains acc && ids.contains step)
  guard (lang != .python || !(name::acc::i::ids).contains (asciiWord "range"))
  return (ids, ⟨start,limit,← variableOrInt ids step⟩)

/- Parenthesized arithmetic operands cannot change the grouping of the
   multiplication. The compact product requires a zero initializer. -/
def paramClaim (ids claimParts : Words) (clip compact : Bool) :
    Option (WordBytes × ParamLoop) := do
  let [a,b,k] := claimParts | none
  guard (ids.contains k && (!compact || (a == [48] && ids.contains b)))
  let initial ← readArithmetic ids a
  let limit ← readArithmetic ids b
  let amount ← variableOrInt ids k
  let base := if compact then [] else [40] ++ a ++ asciiWord ") + "
  let n := if clip then asciiWord "max((" ++ b ++ asciiWord "), 0)"
           else if compact then b else [40] ++ b ++ [41]
  return (asciiWord "result == " ++ base ++ n ++ asciiWord " * " ++ k, ⟨initial,limit,amount⟩)

def paramExec (fixed clip : Bool) (x y z : Int) (p : ParamLoop) : Prop :=
  let n := value x y z p.limit
  let k := value x y z p.amount
  let a := value x y z p.init
  branchSafe fixed x y z p.amount ∧
  guardedExecution fixed x y z ⟨p.init,p.limit,branchValue fixed x y z p.amount⟩
    (fun result => result = a + (if clip then max n 0 else n) * k)

theorem paramSound {fixed clip : Bool} {x y z : Int} {p : ParamLoop}
    (ha : branchSafe fixed x y z p.init) (hn : branchSafe fixed x y z p.limit)
    (hk : branchSafe fixed x y z p.amount)
    (domain : clip = false → 0 ≤ value x y z p.limit)
    (bounds : fixed = true → ∀ i : Int, 0 ≤ i → i ≤ value x y z p.limit →
      fits (value x y z p.init + i * value x y z p.amount)) :
    paramExec fixed clip x y z p := by
  refine ⟨hk, ?_⟩
  rw [branchValueAgreement hk]
  apply guardedSound
  refine ⟨ha,hn,?_,?_⟩
  · intro i lo hi
    change i < value x y z p.limit at hi
    constructor
    · intro h
      have cap := safeFits x y z p.limit (hn h)
      simp only [plusStep, safe, value, fits] at cap ⊢
      omega
    · intro h
      have curr := bounds h i lo (by omega)
      have next := bounds h (i+1) (by omega) (by omega)
      rw [Int.add_mul, Int.one_mul, ← Int.add_assoc] at next
      have amount := safeFits x y z p.amount (hk h)
      exact ⟨curr,amount,next⟩
  · change _ = _
    cases clip
    · have h := domain rfl
      have eq : max (value x y z p.limit) 0 = value x y z p.limit := by omega
      simp [eq]
    · rfl

theorem scaledBounds {a k i lo hi : Int} (low : lo ≤ k) (high : k ≤ hi)
    (pos : 0 ≤ i) (lower : -2147483648 ≤ a + i * lo)
    (upper : a + i * hi ≤ 2147483647) : fits (a + i * k) := by
  have l := Int.mul_le_mul_of_nonneg_left low pos
  have h := Int.mul_le_mul_of_nonneg_left high pos
  unfold fits
  omega

end AffineVC
