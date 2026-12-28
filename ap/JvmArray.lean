/- Checked JVM instruction semantics for the decoded array method. -/
namespace AnyProof.Flow

def jvmCode : Bytes :=
  [9,64,42,78,45,190,54,4,3,54,5,21,5,21,4,162,0,21,45,21,5,46,54,6,31,21,6,
   133,97,64,132,5,1,167,255,234,31,173]

/- Local zero is the immutable input. Slots 1-2 contain a category-two long,
   3 a reference, 4 the length, 5 the index, and 6 a signed int. Distinguish
   nonnegative indexes from signed elements. Fault on arithmetic overflow,
   a stricter obligation than allowing JVM wraparound. -/
inductive Slot where
  | ref (xs : List Int)
  | index (n : Nat)
  | element (x : Int)
  | wide (x : Int)

open Slot
abbrev JVM := Nat × Int × List Int × Nat × Nat × Int × List Slot

def offset16 (hi lo : Nat) : Int :=
  let n := hi*256 + lo
  if n < 32768 then n else (n : Int) - 65536

def jstep (code : Bytes) (xs : List Int) : Step JVM Int :=
  fun (pc,a,arr,len,i,x,stack) => do
    let op ← code[pc]?
    let go := fun (next : Nat) (s : List Slot) =>
      some (Sum.inl (next,a,arr,len,i,x,s) : Sum JVM Int)
    match op,stack with
    | 9,s => go (pc+1) (wide 0 :: s)
    | 64,wide b :: s => return .inl (pc+1,b,arr,len,i,x,s)
    | 42,s => go (pc+1) (ref xs :: s)
    | 78,ref ys :: s => return .inl (pc+1,a,ys,len,i,x,s)
    | 45,s => go (pc+1) (ref arr :: s)
    | 190,ref ys :: s => go (pc+1) (index ys.length :: s)
    | 3,s => go (pc+1) (index 0 :: s)
    | 54,v :: s =>
      match ← code[pc+1]?,v with
      | 4,index n => return .inl (pc+2,a,arr,n,i,x,s)
      | 5,index j => return .inl (pc+2,a,arr,len,j,x,s)
      | 6,element y => return .inl (pc+2,a,arr,len,i,y,s)
      | _,_ => none
    | 21,s =>
      match ← code[pc+1]? with
      | 4 => go (pc+2) (index len :: s)
      | 5 => go (pc+2) (index i :: s)
      | 6 => go (pc+2) (element x :: s)
      | _ => none
    | 162,index n :: index j :: s =>
      let delta := offset16 (← code[pc+1]?) (← code[pc+2]?)
      go (if j ≥ n then (pc + delta).toNat else pc+3) s
    | 46,index j :: ref ys :: s => go (pc+1) (element (← ys[j]?) :: s)
    | 31,s => go (pc+1) (wide a :: s)
    | 133,element y :: s => go (pc+1) (wide y :: s)
    | 97,wide y :: wide b :: s => go (pc+1) (wide (← checkedAdd64 b y) :: s)
    | 132,s =>
      guard (code[pc+1]? == some 5 && code[pc+2]? == some 1)
      guard (i < 2147483647)
      return .inl (pc+3,a,arr,len,i+1,x,s)
    | 167,s =>
      let delta := offset16 (← code[pc+1]?) (← code[pc+2]?)
      go (pc + delta).toNat s
    | 173,[wide r] => return .inr r
    | _,_ => none

def loopHead (xs : List Int) (i : Nat) (a prior : Int) : JVM :=
  (11,a,xs,xs.length,i,prior,[])

theorem addLast (ys : List Int) (x : Int) : (ys ++ [x]).sum = ys.sum + x := by
  have eq := sumFold (ys ++ [x]) 0
  rw [List.foldl_append, sumFold ys 0, Int.zero_add, Int.zero_add] at eq
  exact eq.symm

theorem jvmRun (xs : List Int) (valid : ∀ x ∈ xs, fits32 x) (limit : xs.length ≤ 2147483647)
    (i : Nat) (prior : Int) :
    Run (jstep jvmCode xs) (loopHead xs i ((xs.take i).sum) prior) xs.sum := by
  let a := (xs.take i).sum
  by_cases h : i < xs.length
  · have tail := jvmRun xs valid limit (i+1) xs[i]
    rw [List.take_succ_eq_append_getElem h, addLast] at tail
    have safe := prefixSafe xs valid (by omega) i h
    rw [sumFold, Int.zero_add] at safe
    have branch : jstep jvmCode xs (15,a,xs,xs.length,i,prior,[index xs.length,index i]) =
        some (.inl (18,a,xs,xs.length,i,prior,[])) := by
      simp [jstep,jvmCode,show ¬i ≥ xs.length by omega]
    have read : jstep jvmCode xs (21,a,xs,xs.length,i,prior,[index i,ref xs]) =
        some (.inl (22,a,xs,xs.length,i,prior,[element xs[i]])) := by
      simp [jstep,jvmCode,List.getElem?_eq_getElem h]
    have add : jstep jvmCode xs (28,a,xs,xs.length,i,xs[i],[wide xs[i],wide a]) =
        some (.inl (29,a,xs,xs.length,i,xs[i],[wide (a+xs[i])])) := by
      simp [jstep,jvmCode,a,safe]
    have inc : jstep jvmCode xs (30,a+xs[i],xs,xs.length,i,xs[i],[]) =
        some (.inl (33,a+xs[i],xs,xs.length,i+1,xs[i],[])) := by
      simp [jstep,jvmCode,guard,show i < 2147483647 by omega]
    exact .more rfl (.more rfl (.more branch (.more rfl (.more rfl (.more read
      (.more rfl (.more rfl (.more rfl (.more rfl (.more add (.more rfl
        (.more inc (.more rfl tail)))))))))))))
  · have branch : jstep jvmCode xs (15,a,xs,xs.length,i,prior,[index xs.length,index i]) =
        some (.inl (36,a,xs,xs.length,i,prior,[])) := by
      simp [jstep,jvmCode,show i ≥ xs.length by omega,offset16]
    have exit : Run (jstep jvmCode xs) (loopHead xs i a prior) a :=
      .more rfl (.more rfl (.more branch (.more rfl (.exit rfl))))
    simpa [a,List.take_of_length_le (show xs.length ≤ i by omega)] using exit
termination_by xs.length - i

theorem jvmSound (xs : List Int) (valid : ∀ x ∈ xs, fits32 x) (limit : xs.length ≤ 2147483647) :
    Total (jstep jvmCode xs) (0,0,[],0,0,0,[]) (fun r => r = xs.sum) := by
  have loop := jvmRun xs valid limit 0 0
  have run : Run (jstep jvmCode xs) (0,0,[],0,0,0,[]) xs.sum :=
    .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl
      (.more rfl (.more rfl loop))))))))
  exact ⟨⟨_,run⟩,fun _ other => nativeUnique other run⟩

end AnyProof.Flow

namespace AnyProof.Flow

def JVMCorrespondence : Prop :=
  ∀ xs : List Int, (∀ x ∈ xs, fits32 x) → xs.length ≤ 2147483647 →
    Total (jstep jvmCode xs) (0,0,[],0,0,0,[]) (fun r => r = xs.sum) ∧
    ∀ r : Int, Run (sourceStep xs 2147483647) (.test 0 0) r ↔
                Run (jstep jvmCode xs) (0,0,[],0,0,0,[]) r

theorem jvmAgreement : JVMCorrespondence := by
  intro xs valid limit
  have src := arraySound .java xs valid limit
  have target := jvmSound xs valid limit
  refine ⟨target, ?_⟩
  intro r
  constructor
  · intro run
    obtain ⟨out,exec⟩ := target.1
    have eq : r = out := (src.2 _ run).trans (target.2 _ exec).symm
    exact eq.symm ▸ exec
  · intro exec
    obtain ⟨out,run⟩ := src.1
    have eq : r = out := (target.2 _ exec).trans (src.2 _ run).symm
    exact eq.symm ▸ run

end AnyProof.Flow
