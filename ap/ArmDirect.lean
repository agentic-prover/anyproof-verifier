/- Rust indexed slice traversal. PC counts instructions. The tuple holds
   PC, x0 (relative byte offset or return), x8, x1, x9, and the live NZ flag. -/
namespace AnyProof.Flow

def sliceCode : List Nat :=
  [0xd2800008,0xb40000a1,0xb8804409,0x8b090108,0xf1000421,0x54ffffa1,0xaa0803e0,0xd65f03c0]

def sliceStep (xs : List Int) : Step ArmState Int :=
  fun (pc,p,a,n,x,nz) => do
    let op ← sliceCode[pc]?
    if op == 0xd2800008 then return .inl (pc+1,p,0,n,x,nz)
    if op == 0xb40000a1 then return .inl (if n = 0 then pc+5 else pc+1,p,a,n,x,nz)
    if op == 0xb8804409 then return .inl (pc+1,armPlus p 4,a,n,← loadSigned xs p,nz)
    if op == 0x8b090108 then return .inl (pc+1,p,armPlus a x,n,x,nz)
    if op == 0xf1000421 then
      let left := armMinus n 1
      return .inl (pc+1,p,a,left,x,decide (left ≠ 0))
    if op == 0x54ffffa1 then return .inl (if nz then pc-3 else pc+1,p,a,n,x,nz)
    if op == 0xaa0803e0 then return .inl (pc+1,a,a,n,x,nz)
    if op == 0xd65f03c0 then return .inr p
    none

theorem sliceLoop (xs : List Int) (valid : ∀ x ∈ xs, fits32 x) (bound : xs.length ≤ 4294967295)
    (i : Nat) (h : i < xs.length) (prior : Int) (nz : Bool) :
    Run (sliceStep xs) (2,(i : Int)*4,(xs.take i).sum,xs.length-i,prior,nz) xs.sum := by
  let a := (xs.take i).sum
  have safe := prefixSafe xs valid bound i h
  rw [sumFold, Int.zero_add] at safe
  have addition : armPlus a xs[i] = a + xs[i] := by
    unfold checkedAdd64 at safe
    split at safe
    · rename_i good
      exact plusExact a xs[i] good.1 good.2
    · cases safe
  have adv := plusExact ((i : Int)*4) 4 (by omega) (by omega)
  have dec : armMinus (xs.length-i) 1 = xs.length-(i+1) := by rw [minusExact] <;> omega
  apply Run.more (t := (3,((i+1 : Nat) : Int)*4,a,xs.length-i,xs[i],nz))
  · simp [sliceStep,sliceCode,signedRead xs i h (valid _ (List.getElem_mem h)),adv,a] <;> omega
  apply Run.more (t := (4,((i+1 : Nat) : Int)*4,a+xs[i],xs.length-i,xs[i],nz))
  · simp [sliceStep,sliceCode,addition]
  apply Run.more (t := (5,((i+1 : Nat) : Int)*4,a+xs[i],xs.length-(i+1),xs[i],decide (xs.length-(i+1) ≠ 0)))
  · simp [sliceStep,sliceCode,dec]
  unfold a
  rw [← armPrefix xs i h]
  by_cases more : i+1 < xs.length
  · rw [decide_eq_true (show xs.length-(i+1) ≠ 0 by omega)]
    exact .more rfl (sliceLoop xs valid bound (i+1) more xs[i] true)
  · rw [show i+1 = xs.length by omega,List.take_length,Nat.sub_self]
    exact .more rfl (.more rfl (.exit rfl))
termination_by xs.length-i

def sliceAgreement : Prop :=
  ∀ xs : List Int, (∀ x ∈ xs, fits32 x) → xs.length ≤ 4294967295 →
    ∀ (a prior : Int) (nz : Bool),
      let start : ArmState := (0,0,a,(BitVec.ofNat 64 xs.length).toNat,prior,nz)
      Total (sliceStep xs) start (fun r => r = xs.sum) ∧
      ∀ r, Run (sourceStep xs (arrayCap .rust)) (.test 0 0) r ↔ Run (sliceStep xs) start r

theorem sliceSound : sliceAgreement := by
  intro xs valid bound a prior nz
  have len : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt] <;> omega
  have run : Run (sliceStep xs) (0,0,a,(BitVec.ofNat 64 xs.length).toNat,prior,nz) xs.sum := by
    rw [len]
    cases xs with
    | nil => exact .more rfl (.more rfl (.more rfl (.exit rfl)))
    | cons x xs =>
      have enter : sliceStep (x::xs) (1,0,0,(x::xs).length,prior,nz) =
          some (.inl (2,0,0,(x::xs).length,prior,nz)) := by simp [sliceStep,sliceCode]
      exact .more rfl (.more enter (sliceLoop (x::xs) valid bound 0 (by simp) prior nz))
  have src := arraySound .rust xs valid bound
  refine ⟨⟨⟨_,run⟩,fun _ other => nativeUnique other run⟩, ?_⟩
  intro r
  constructor
  · intro step
    exact (src.2 _ step).symm ▸ run
  · intro exec
    obtain ⟨out,step⟩ := src.1
    have eq : r = out := (nativeUnique exec run).trans (src.2 _ step).symm
    exact eq.symm ▸ step

end AnyProof.Flow
