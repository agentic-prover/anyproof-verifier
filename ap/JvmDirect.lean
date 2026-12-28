/- Direct indexed javac loop. Local zero is the stable input, 1 and 2
   hold a long, and local 3 is a nonnegative int counter. -/
namespace AnyProof.Flow
open Slot

def directCode : Bytes :=
  [9,64,3,62,29,42,190,162,0,16,31,42,29,46,133,97,64,132,3,1,167,255,240,31,173]

def directStep (xs : List Int) : Step JVM Int :=
  fun (pc,a,arr,len,i,x,s) => do
    match ← directCode[pc]? with
    | 62 =>
      let index j :: tail := s | none
      return .inl (pc+1,a,arr,len,j,x,tail)
    | 29 => return .inl (pc+1,a,arr,len,i,x,index i :: s)
    | 132 =>
      guard (directCode[pc+1]? == some 3 && directCode[pc+2]? == some 1)
      guard (i < 2147483647)
      return .inl (pc+3,a,arr,len,i+1,x,s)
    | _ => jstep directCode xs (pc,a,arr,len,i,x,s)

theorem directRun (xs : List Int) (valid : ∀ x ∈ xs, fits32 x) (limit : xs.length ≤ 2147483647)
    (i : Nat) : Run (directStep xs) (4,(xs.take i).sum,[],0,i,0,[]) xs.sum := by
  let a := (xs.take i).sum
  by_cases h : i < xs.length
  · have tail := directRun xs valid limit (i+1)
    rw [List.take_succ_eq_append_getElem h, addLast] at tail
    have safe := prefixSafe xs valid (by omega) i h
    rw [sumFold, Int.zero_add] at safe
    have branch : directStep xs (7,a,[],0,i,0,[index xs.length,index i]) =
        some (.inl (10,a,[],0,i,0,[])) := by
      simp [directStep,jstep,directCode,show ¬i ≥ xs.length by omega]
    have read : directStep xs (13,a,[],0,i,0,[index i,ref xs,wide a]) =
        some (.inl (14,a,[],0,i,0,[element xs[i],wide a])) := by
      simp [directStep,jstep,directCode,List.getElem?_eq_getElem h]
    have add : directStep xs (15,a,[],0,i,0,[wide xs[i],wide a]) =
        some (.inl (16,a,[],0,i,0,[wide (a+xs[i])])) := by
      simp [directStep,jstep,directCode,a,safe]
    have inc : directStep xs (17,a+xs[i],[],0,i,0,[]) =
        some (.inl (20,a+xs[i],[],0,i+1,0,[])) := by
      simp [directStep,directCode,guard,show i < 2147483647 by omega]
    exact .more rfl (.more rfl (.more rfl (.more branch (.more rfl (.more rfl (.more rfl
      (.more read (.more rfl (.more add (.more rfl (.more inc (.more rfl tail))))))))))))
  · have branch : directStep xs (7,a,[],0,i,0,[index xs.length,index i]) =
        some (.inl (23,a,[],0,i,0,[])) := by
      simp [directStep,jstep,directCode,show i ≥ xs.length by omega,offset16]
    have exit : Run (directStep xs) (4,a,[],0,i,0,[]) a :=
      .more rfl (.more rfl (.more rfl (.more branch (.more rfl (.exit rfl)))))
    simpa [a,List.take_of_length_le (show xs.length ≤ i by omega)] using exit
termination_by xs.length - i

def DirectCorrespondence : Prop :=
  ∀ xs : List Int, (∀ x ∈ xs, fits32 x) → xs.length ≤ 2147483647 →
    Total (directStep xs) (0,0,[],0,0,0,[]) (fun r => r = xs.sum) ∧
    ∀ r, Run (sourceStep xs 2147483647) (.test 0 0) r ↔
         Run (directStep xs) (0,0,[],0,0,0,[]) r

theorem directAgreement : DirectCorrespondence := by
  intro xs valid limit
  have src := arraySound .java xs valid limit
  have target : Run (directStep xs) (0,0,[],0,0,0,[]) xs.sum :=
    .more rfl (.more rfl (.more rfl (.more rfl (directRun xs valid limit 0))))
  refine ⟨⟨⟨_,target⟩,fun _ other => nativeUnique other target⟩, ?_⟩
  intro r
  constructor
  · intro run
    exact (src.2 _ run).symm ▸ target
  · intro exec
    obtain ⟨out,run⟩ := src.1
    have eq : r = out := (nativeUnique exec target).trans (src.2 _ run).symm
    exact eq.symm ▸ run

end AnyProof.Flow
