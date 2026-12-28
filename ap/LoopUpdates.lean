/- Reuse counted-loop induction for an explicit single assignment or a
   compound subtraction. Only the accumulator may be read and written. -/
namespace AffineVC

def updateTokens : Words → Option (Words × Bool)
  | [] => none
  | dst::[45]::[61]::k::rest => some (dst::[43,61]::k::rest, true)
  | dst::[61]::src::op::k::rest => do
    if dst == src && (op == [43] || op == [45]) then
      return (dst::[43,61]::k::rest, op == [45])
    let (tail,sub) ← updateTokens ([61]::src::op::k::rest)
    return (dst::tail,sub)
  | t::ts => do
    let (tail,sub) ← updateTokens ts
    return (t::tail,sub)

def readUpdatedLoop (lang : Dialect) (owner name raw : WordBytes) :
    Option (Words × CountedLoop) := do
  let ts ← if lang == .python then loopLines raw else loopTokens (raw.length+1) raw
  let args ← afterName lang owner name ts
  let (ids,tail) ← readBinders lang 3 args
  guard (!ids.isEmpty && ids.length <= 3 && ids.eraseDups == ids)
  let (body,sub) ← updateTokens tail
  let (acc,i,start,limit,step) ← loopBody lang ids body
  guard (bindingAllowed lang acc && (bindingAllowed lang i || (lang == .rust && i == [95])) && i != acc && !ids.contains i && !ids.contains acc)
  guard (lang != .python || !(name::acc::i::ids).contains (asciiWord "range"))
  guard (lang != .rust || !(acc::ids).contains [95])
  let .lit k ← variableOrInt [] step | none
  guard (0 ≤ k && k ≤ 2147483647)
  return (ids, ⟨start,limit,if sub then -k else k⟩)

def subtractionAgreement (fixed : Bool) (k : Int) : Prop :=
  ∀ acc, branchSafe fixed acc (-k) 0 plusStep →
    branchSafe fixed acc k 0 (.minus .x .y) ∧
    branchValue fixed acc k 0 (.minus .x .y) = branchValue fixed acc (-k) 0 plusStep

theorem subtractionSound (fixed : Bool) (k : Int) (lo : 0 ≤ k) (hi : k ≤ 2147483647) :
    subtractionAgreement fixed k := by
  intro acc ok
  have sub : branchSafe fixed acc k 0 (.minus .x .y) := by
    intro h
    have safeAdd := ok h
    simp [safe, plusStep, value, fits] at safeAdd ⊢
    omega
  refine ⟨sub, ?_⟩
  rw [branchValueAgreement sub, branchValueAgreement ok]
  simp [plusStep, value]
  omega

end AffineVC
