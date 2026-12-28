/- AArch64 little-endian leaf routines. PC counts instructions. x1 is the
   immutable length. Pointers are byte offsets relative to the base of one
   stable readable array. Invalid loads fault. Register operations wrap at their instruction width. -/
namespace AnyProof.Flow

def armCode (rust : Bool) : List Nat :=
  if rust then
    [0xb4000121,0xaa0003e8,0xd2800000,0xd37ef429,0xb880450a,0x8b0a0000,
     0xf1001129,0x54ffffa1,0xd65f03c0,0xd2800000,0xd65f03c0]
  else
    [0x7100043f,0x5400012b,0xd2800008,0x2a0103e9,0xb880440a,0x8b0a0108,
     0xf1000529,0x54ffffa1,0xaa0803e0,0xd65f03c0,0xd2800008,0xaa0803e0,0xd65f03c0]

-- PC, x0, x8, x9, x10, live condition (signed LT or nonzero).
abbrev ArmState := Nat × Int × Int × Nat × Int × Bool

def armWiden (x : Int) : Int := ((BitVec.ofInt 32 x).signExtend 64).toInt

def armPlus (a b : Int) : Int := (BitVec.ofInt 64 a + BitVec.ofInt 64 b).toInt

def armMinus (a b : Nat) : Nat := (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat

theorem widenExact (x : Int) (h : fits32 x) : armWiden x = x := by
  have ok : (BitVec.ofInt 32 x).toInt = x :=
    BitVec.toInt_ofInt_eq_self (by decide) h.1 (by have := h.2; omega)
  unfold armWiden
  rw [BitVec.toInt_signExtend,ok]
  exact (BitVec.toInt_ofInt x).symm.trans ok

theorem plusExact (a b : Int) (lo : -9223372036854775808 ≤ a+b)
    (hi : a+b ≤ 9223372036854775807) : armPlus a b = a+b := by
  unfold armPlus
  rw [← BitVec.ofInt_add]
  exact BitVec.toInt_ofInt_eq_self (by decide) lo (by omega)

theorem minusExact (a b : Nat) (lo : b ≤ a) (hi : a < 2^64) :
    armMinus a b = a-b := by
  have ha := Nat.mod_eq_of_lt hi
  have hb := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt lo hi)
  unfold armMinus
  rw [BitVec.toNat_sub_of_le,BitVec.toNat_ofNat,BitVec.toNat_ofNat,ha,hb]
  simpa only [BitVec.le_def,BitVec.toNat_ofNat,ha,hb] using lo

def armBytes (n : Nat) : Nat := (BitVec.ofNat 64 n * BitVec.ofNat 64 4).toNat

theorem bytesExact (n : Nat) (h : n ≤ 4294967295) : armBytes n = n*4 := by
  unfold armBytes
  rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

def loadSigned (xs : List Int) (offset : Int) : Option Int := do
  guard (0 ≤ offset ∧ offset % 4 = 0)
  return armWiden (← xs[offset.toNat / 4]?)

def opcodeIndex (word : Nat) : Nat :=
  if word == 0x7100043f then 0 else
  if word == 0x5400012b then 1 else
  if word == 0xd2800008 then 2 else
  if word == 0x2a0103e9 then 3 else
  if word == 0xb4000121 then 4 else
  if word == 0xaa0003e8 then 5 else
  if word == 0xd2800000 then 6 else
  if word == 0xd37ef429 then 7 else
  if word == 0xb880440a then 8 else
  if word == 0xb880450a then 9 else
  if word == 0x8b0a0108 then 10 else
  if word == 0x8b0a0000 then 11 else
  if word == 0xf1000529 then 12 else
  if word == 0xf1001129 then 13 else
  if word == 0x54ffffa1 then 14 else
  if word == 0xaa0803e0 then 15 else
  if word == 0xd65f03c0 then 16 else
  99

def armStep (words : List Nat) (xs : List Int) : Step ArmState Int :=
  fun (pc,r0,r8,r9,r10,flag) => do
    let op ← words[pc]?
    match opcodeIndex op with
    | 0 => return .inl (pc+1,r0,r8,r9,r10,decide (armWiden xs.length < 1))
    | 1 => return .inl (if flag then pc+9 else pc+1,r0,r8,r9,r10,flag)
    | 2 => return .inl (pc+1,r0,0,r9,r10,flag)
    | 3 => return .inl (pc+1,r0,r8,(BitVec.ofNat 32 xs.length).toNat,r10,flag)
    | 4 => return .inl (if (BitVec.ofNat 64 xs.length).toNat = 0 then pc+9 else pc+1,r0,r8,r9,r10,flag)
    | 5 => return .inl (pc+1,r0,r0,r9,r10,flag)
    | 6 => return .inl (pc+1,0,r8,r9,r10,flag)
    | 7 => return .inl (pc+1,r0,r8,armBytes xs.length,r10,flag)
    | 8 => return .inl (pc+1,armPlus r0 4,r8,r9,← loadSigned xs r0,flag)
    | 9 => return .inl (pc+1,r0,armPlus r8 4,r9,← loadSigned xs r8,flag)
    | 10 => return .inl (pc+1,r0,armPlus r8 r10,r9,r10,flag)
    | 11 => return .inl (pc+1,armPlus r0 r10,r8,r9,r10,flag)
    | 12 =>
      let next := armMinus r9 1
      return .inl (pc+1,r0,r8,next,r10,decide (next ≠ 0))
    | 13 =>
      let next := armMinus r9 4
      return .inl (pc+1,r0,r8,next,r10,decide (next ≠ 0))
    | 14 => return .inl (if flag then pc-3 else pc+1,r0,r8,r9,r10,flag)
    | 15 => return .inl (pc+1,r8,r8,r9,r10,flag)
    | 16 => return .inr r0
    | _ => none

def armRegs (rust : Bool) (pc i : Nat) (a : Int) (left : Nat) (x : Int) (flag : Bool) : ArmState :=
  let offset : Int := (i : Int)*4
  if rust then (pc,a,offset,left*4,x,flag) else (pc,offset,a,left,x,flag)

theorem signedRead (xs : List Int) (i : Nat) (h : i < xs.length)
    (valid : fits32 xs[i]) :
    loadSigned xs ((i : Int)*4) = some xs[i] := by
  unfold loadSigned
  have f : (↑i * 4 : Int).toNat / 4 = i := by omega
  simp [f, guard, show (0 : Int) ≤ i*4 by omega, List.getElem?_eq_getElem h, widenExact _ valid]

theorem armLoad (rust : Bool) (xs : List Int) (i : Nat) (h : i < xs.length)
    (valid : fits32 xs[i]) (bound : xs.length ≤ 4294967295) (a prior : Int) (flag : Bool) :
    armStep (armCode rust) xs (armRegs rust 4 i a (xs.length-i) prior flag) =
      some (.inl (armRegs rust 5 (i+1) a (xs.length-i) xs[i] flag)) := by
  have next : ((i+1 : Nat) : Int)*4 = (i : Int)*4+4 := by omega
  have advance := plusExact ((i : Int)*4) 4 (by omega) (by omega)
  cases rust <;> simp only [armRegs, Bool.false_eq_true, if_false, if_true, next] <;>
    simp [armStep,armCode,opcodeIndex,signedRead xs i h valid,advance]

theorem armAdd (rust : Bool) (xs : List Int) (i left : Nat) (a x : Int) (flag : Bool)
    (safe : checkedAdd64 a x = some (a+x)) :
    armStep (armCode rust) xs (armRegs rust 5 i a left x flag) =
      some (.inl (armRegs rust 6 i (a+x) left x flag)) := by
  unfold checkedAdd64 at safe
  split at safe
  · rename_i good
    have eq := plusExact a x good.1 good.2
    cases rust <;> simp [armStep,armCode,opcodeIndex,armRegs,eq]
  · cases safe

theorem armDec (rust : Bool) (xs : List Int) (i left : Nat) (a x : Int) (flag : Bool)
    (bound : left < 4294967295) :
    armStep (armCode rust) xs (armRegs rust 6 i a (left+1) x flag) =
      some (.inl (armRegs rust 7 i a left x (decide (left ≠ 0)))) := by
  have sub1 : armMinus (left+1) 1 = left := by rw [minusExact] <;> omega
  have sub4 : armMinus ((left+1)*4) 4 = left*4 := by rw [minusExact] <;> omega
  cases rust <;> simp [armStep,armCode,opcodeIndex,armRegs,sub1,sub4] <;> omega

end AnyProof.Flow

namespace AnyProof.Flow

theorem armPrefix (xs : List Int) (i : Nat) (h : i < xs.length) :
    (xs.take (i+1)).sum = (xs.take i).sum + xs[i] := by
  rw [List.take_succ_eq_append_getElem h]
  have eq := sumFold (xs.take i ++ [xs[i]]) 0
  rw [List.foldl_append, sumFold (xs.take i) 0, Int.zero_add, Int.zero_add] at eq
  exact eq.symm

theorem armLoop (rust : Bool) (xs : List Int) (valid : ∀ x ∈ xs, fits32 x)
    (bound : xs.length ≤ 4294967295) (i : Nat) (h : i < xs.length) (old : Int) (flag : Bool) :
    Run (armStep (armCode rust) xs)
      (armRegs rust 4 i (xs.take i).sum (xs.length-i) old flag) xs.sum := by
  have safe := prefixSafe xs valid bound i h
  rw [sumFold, Int.zero_add] at safe
  apply Run.more (armLoad rust xs i h (valid _ (List.getElem_mem h)) bound _ _ _)
  apply Run.more (armAdd rust xs _ _ _ _ _ safe)
  rw [← armPrefix xs i h, show xs.length - i = (xs.length-(i+1))+1 by omega]
  apply Run.more (armDec rust xs _ _ _ _ _ (by omega))
  by_cases next : i+1 < xs.length
  · rw [decide_eq_true (show xs.length-(i+1) ≠ 0 by omega)]
    have tail := armLoop rust xs valid bound (i+1) next xs[i] true
    cases rust <;> exact .more rfl tail
  · have last : i+1 = xs.length := by omega
    rw [last,List.take_length,Nat.sub_self,decide_eq_false (by simp : ¬(0 : Nat) ≠ 0)]
    cases rust
    · exact .more rfl (.more rfl (.exit rfl))
    · exact .more rfl (.exit rfl)
termination_by xs.length-i

theorem armRun (rust : Bool) (xs : List Int) (valid : ∀ x ∈ xs, fits32 x)
    (bound : xs.length ≤ 4294967295) (signed : rust = false → xs.length ≤ 2147483647)
    (r8 : Int) (r9 : Nat) (r10 : Int) (flag : Bool) :
    Run (armStep (armCode rust) xs) (0,0,r8,r9,r10,flag) xs.sum := by
  cases xs with
  | nil =>
    cases rust
    · exact .more rfl (.more rfl (.more rfl (.more rfl (.exit rfl))))
    · exact .more rfl (.more rfl (.exit rfl))
  | cons x xs =>
    cases rust
    · have tail := armLoop false (x::xs) valid bound 0 (by simp) r10 false
      have cap := signed rfl
      have cmp := widenExact (x::xs).length (by unfold fits32; omega)
      have first : armStep (armCode false) (x::xs) (0,0,r8,r9,r10,flag) =
          some (.inl (1,0,r8,r9,r10,false)) := by
        simp only [armStep,armCode,opcodeIndex,cmp]
        simp <;> omega
      have count : armStep (armCode false) (x::xs) (3,0,0,r9,r10,false) =
          some (.inl (armRegs false 4 0 0 ((x::xs).length-0) r10 false)) := by
        simp only [List.length_cons] at cap
        simp [armStep,armCode,opcodeIndex,armRegs,BitVec.toNat_ofNat]
        omega
      exact .more first (.more rfl (.more rfl (.more count tail)))
    · have tail := armLoop true (x::xs) valid bound 0 (by simp) r10 flag
      have first : armStep (armCode true) (x::xs) (0,0,r8,r9,r10,flag) =
          some (.inl (1,0,r8,r9,r10,flag)) := by
        simp only [List.length_cons] at bound
        simp [armStep,armCode,opcodeIndex,BitVec.toNat_ofNat]
        omega
      have count : armStep (armCode true) (x::xs) (3,0,0,r9,r10,flag) =
          some (.inl (armRegs true 4 0 0 ((x::xs).length-0) r10 flag)) := by
        simp only [armStep,armCode,opcodeIndex,bytesExact _ bound]
        rfl
      exact .more first (.more rfl (.more rfl (.more count tail)))

def armAgreement (lang : ArrayLang) : Prop :=
  ∀ (xs : List Int), (∀ x ∈ xs, fits32 x) → xs.length ≤ arrayCap lang →
    ∀ (r8 : Int) (r9 : Nat) (r10 : Int) (flag : Bool),
      let machine := armStep (armCode (lang == .rust)) xs
      let start : ArmState := (0,0,r8,r9,r10,flag)
      Total machine start (fun r => r = xs.sum) ∧
      ∀ r, Run (sourceStep xs (arrayCap lang)) (.test 0 0) r ↔ Run machine start r

theorem armSound (lang : ArrayLang) : armAgreement lang := by
  intro xs valid cap x y z flag
  have bound : xs.length ≤ 4294967295 := by
    unfold arrayCap at cap
    split at cap <;> omega
  have src := arraySound lang xs valid cap
  have signed : (lang == .rust) = false → xs.length ≤ 2147483647 := by
    intro h
    simpa [arrayCap,h] using cap
  have run := armRun (lang == .rust) xs valid bound signed x y z flag
  refine ⟨⟨⟨_,run⟩, fun _ other => nativeUnique other run⟩, ?_⟩
  intro r
  constructor
  · intro step
    have eq : r = xs.sum := src.2 _ step
    exact eq.symm ▸ run
  · intro exec
    obtain ⟨out,step⟩ := src.1
    have eq : r = out := (nativeUnique exec run).trans (src.2 _ step).symm
    exact eq.symm ▸ step

end AnyProof.Flow
