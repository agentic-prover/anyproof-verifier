/- javac counts down in local 3. The byte 255 is the signed iinc
   operand -1. A zero counter must branch around it. -/
namespace AnyProof.Flow
open Slot

def reverseCode : Bytes :=
  [9,64,42,190,62,29,158,0,16,132,3,255,31,42,29,46,133,97,64,167,255,242,31,173]

def reverseJStep (xs : List Int) : Step JVM Int :=
  fun (pc,a,arr,len,i,x,s) => do
    match ← reverseCode[pc]? with
    | 62 =>
      let index j :: tail := s | none
      return .inl (pc+1,a,arr,len,j,x,tail)
    | 29 => return .inl (pc+1,a,arr,len,i,x,index i :: s)
    | 158 =>
      let index j :: tail := s | none
      let offset := offset16 (← reverseCode[pc+1]?) (← reverseCode[pc+2]?)
      return .inl ((if j == 0 then (pc + offset).toNat else pc+3),a,arr,len,i,x,tail)
    | 132 =>
      guard (reverseCode[pc+1]? == some 3 && reverseCode[pc+2]? == some 255)
      let j+1 := i | none
      return .inl (pc+3,a,arr,len,j,x,s)
    | _ => jstep reverseCode xs (pc,a,arr,len,i,x,s)

/- Simulate each successful source iteration, including the checked
   predecessor load and checked long addition, by its JVM steps. -/
theorem reverseSimulation (xs : List Int) (i : Nat) (a r : Int)
    (run : Run reverseStep (i,a,xs,([] : List Unit)) (r,xs,[])) :
    Run (reverseJStep xs) (5,a,[],0,i,0,[]) r := by
  induction i generalizing a with
  | zero =>
    cases run with
    | exit stop =>
      simp [reverseStep] at stop
      subst r
      exact .more rfl (.more rfl (.more rfl (.exit rfl)))
    | more step _ => simp [reverseStep] at step
  | succ i ih =>
    cases get : xs[i]? with
    | none => cases run <;> simp [reverseStep,get] at *
    | some x =>
      cases add : checkedAdd64 a x with
      | none => cases run <;> simp [reverseStep,get,add] at *
      | some b =>
        cases run with
        | exit stop => simp [reverseStep,get,add] at stop
        | @more _ t _ step tail =>
          simp [reverseStep,get,add] at step
          subst t
          have read : reverseJStep xs (15,a,[],0,i,0,[index i,ref xs,wide a]) =
              some (.inl (16,a,[],0,i,0,[element x,wide a])) := by
            simp [reverseJStep,jstep,reverseCode,get]
          have plus : reverseJStep xs (17,a,[],0,i,0,[wide x,wide a]) =
              some (.inl (18,a,[],0,i,0,[wide b])) := by
            simp [reverseJStep,jstep,reverseCode,add]
          exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl
            (.more read (.more rfl (.more plus (.more rfl (.more rfl (ih b tail)))))))))))

def ReverseCorrespondence : Prop :=
  ∀ xs : List Int, (∀ x ∈ xs, fits32 x) → xs.length ≤ 2147483647 →
    Total (reverseJStep xs) (0,0,[],0,0,0,[]) (fun r => r = xs.sum) ∧
    ∀ r, Run reverseStep (xs.length,0,xs,([] : List Unit)) (r,xs,[]) ↔
         Run (reverseJStep xs) (0,0,[],0,0,0,[]) r

theorem reverseAgreement : ReverseCorrespondence := by
  intro xs valid limit
  have src := reverseSound .java xs valid limit Unit []
  obtain ⟨⟨a,ys,events⟩,run⟩ := src.1
  obtain ⟨eq,_,frame⟩ := src.2 _ run
  change a = xs.sum at eq
  change (ys,events) = (xs,([] : List Unit)) at frame
  cases Prod.mk.inj frame with
  | intro e f =>
    subst ys events a
    have target : Run (reverseJStep xs) (0,0,[],0,0,0,[]) xs.sum :=
      .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (reverseSimulation xs _ _ _ run)))))
    refine ⟨⟨⟨_,target⟩,fun _ other => nativeUnique other target⟩, ?_⟩
    intro r
    constructor
    · intro other
      exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (reverseSimulation xs _ _ _ other)))))
    · intro other
      rw [nativeUnique other target]
      exact run

end AnyProof.Flow
