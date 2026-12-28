namespace AnyProof.Flow

/- A bounded search is only a witness generator. Exhausting the fuel or
   returning normally never certifies a fault. The last state must match
   the requested site and the transition must be undefined there. -/
def faultTrace {S R : Type} (step : Step S R) (site : S → Bool) : Nat → S → Bool
  | 0, _ => false
  | fuel+1, s =>
    match step s with
    | none => site s
    | some (.inr _) => false
    | some (.inl t) => faultTrace step site fuel t

inductive FaultAt {S R : Type} (step : Step S R) (site : S → Bool) : S → Prop where
  | stop {s} (failed : step s = none) (matched : site s = true) : FaultAt step site s
  | more {s t} (move : step s = some (.inl t)) (tail : FaultAt step site t) : FaultAt step site s

theorem faultTraceSound {S R : Type} {step : Step S R} {site : S → Bool} {fuel : Nat} {s : S}
    (found : faultTrace step site fuel s = true) :
    FaultAt step site s ∧ ∀ out, ¬ Run step s out := by
  induction fuel generalizing s with
  | zero => simp [faultTrace] at found
  | succ n ih =>
    cases e : step s with
    | none =>
      refine ⟨.stop e (by simpa [faultTrace,e] using found), ?_⟩
      intro out run
      cases run <;> simp_all
    | some next =>
      cases next with
      | inr out => simp [faultTrace,e] at found
      | inl t =>
        have tail := ih (s := t) (by simpa [faultTrace,e] using found)
        refine ⟨.more e tail.1, ?_⟩
        intro out run
        cases run with
        | exit stop => simp [e] at stop
        | more move rest =>
          simp [e] at move
          subst t
          exact tail.2 out rest

open FillCell

def pyZeroSite (words : Units) (arg : Nat) : FillState → Bool
  | (pc,buf,some 0,value v::value x::_) =>
    buf == [7] && v == 0 && x == 7 && words[pc]? == some (122,arg) &&
      [2,6,15,19].contains arg
  | _ => false

def pyZeroFault (m : FillMode) (op : PyAdjust) (aug : Bool) (words : Units) : Prop :=
  let entry : FillState := (0,[7],none,[])
  let step := pyUpdateStep m words 0 1 0
  fillDomain m [7] 0 1 ∧ ¬ pyDomain op 0 1 0 ∧
    FaultAt step (pyZeroSite words (op.code aug)) entry ∧ ∀ out, ¬ Run step entry out

theorem pyZeroSound (m : FillMode) (op : PyAdjust) (aug : Bool) (words : Units)
    (div : op.divides = true)
    (found : faultTrace (pyUpdateStep m words 0 1 0) (pyZeroSite words (op.code aug)) 24
      (0,[7],none,[]) = true) : pyZeroFault m op aug words := by
  refine ⟨?_, ?_, faultTraceSound found⟩
  · cases m <;> simp [fillDomain]
  · simp [pyDomain,div]

end AnyProof.Flow
