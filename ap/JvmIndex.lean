/- The source reader and class reader must agree on visibility and names.
   The debug table is optional. The instructions always bind slots 0,1,2. -/
namespace AnyProof.Flow
open AffineVC

def readIndexClass (raw image owner fn : Bytes) : Option Bytes := do
  let ts ← loopTokens (raw.length+1) raw
  guard (ts.take 3 == [ascii "class",owner,[123]])
  let pub := ts[3]? == some (ascii "public")
  guard (pub || ts[3]? == some (ascii "static"))
  let args ← afterName .java owner fn ts
  let ([n],tail) ← readBinders .java 3 args | none
  let body := (assignmentTokens tail).getD tail
  let (acc,i,_,_,_) ← loopBody .java [n] body
  decodeMethod true image ⟨owner,fn,n,[],acc,i⟩ pub

def offset16 (hi lo : Nat) : Int :=
  let n := hi*256 + lo
  if n < 32768 then n else (n : Int) - 65536

theorem nativeUnique {State Result : Type} {step : Step State Result} {s : State} {a b : Result}
    (first : Run step s a) (second : Run step s b) : a = b := by
  induction first with
  | exit done =>
    cases second with
    | exit other => rw [done] at other; exact Sum.inr.inj (Option.some.inj other)
    | more other _ => rw [done] at other; cases other
  | more move _ ih =>
    cases second with
    | exit other => rw [move] at other; cases other
    | more other tail =>
      rw [move] at other
      cases Sum.inl.inj (Option.some.inj other)
      exact ih tail

def indexCode : Bytes := [3,60,3,61,28,26,162,0,13,27,28,96,60,132,2,1,167,255,244,27,172]
abbrev IndexState := Nat × Int × Int × List Int

def addWord (x y : Int) : Int := (BitVec.ofInt 32 x + BitVec.ofInt 32 y).toInt

def indexStep (code : Bytes) (n : Int) : Step IndexState Int :=
  fun (pc,a,i,s) => do
    let op ← code[pc]?
    let go := fun (next : Nat) (stack : List Int) =>
      some (Sum.inl (next,a,i,stack) : Sum IndexState Int)
    match op,s with
    | 3,_ => go (pc+1) (0::s)
    | 60,b::t => return .inl (pc+1,b,i,t)
    | 61,j::t => return .inl (pc+1,a,j,t)
    | 26,_ => go (pc+1) (n::s)
    | 27,_ => go (pc+1) (a::s)
    | 28,_ => go (pc+1) (i::s)
    | 96,x::y::t => go (pc+1) (addWord y x::t)
    | 162,b::j::t =>
      let d := offset16 (← code[pc+1]?) (← code[pc+2]?)
      go (if j ≥ b then (pc+d).toNat else pc+3) t
    | 132,_ =>
      guard (code[pc+1]? == some 2 && code[pc+2]? == some 1)
      return .inl (pc+3,a,addWord i 1,s)
    | 167,_ => go (pc + offset16 (← code[pc+1]?) (← code[pc+2]?)).toNat s
    | 172,[r] => return .inr r
    | _,_ => none

theorem liftIndex {Heap Event : Type} {n : Int} {s : Int × Int × Heap × List Event}
    {r : Int × Heap × List Event}
    (run : Run (runningStep true n id) s r) :
    Run (indexStep indexCode n) (4,s.2.1,s.1,[]) r.1 := by
  induction run with
  | @exit s r stop =>
    rcases s with ⟨i,a,h,es⟩
    change Run _ (4,a,i,[]) _
    simp only [runningStep] at stop
    split at stop
    · split at stop <;> cases stop
    · rename_i done
      cases stop
      have jump : indexStep indexCode n (6,a,i,[n,i]) = some (.inl (19,a,i,[])) := by
        simp [indexStep,indexCode,show i ≥ n by omega,offset16]
      exact .more rfl (.more rfl (.more jump (.more rfl (.exit rfl))))
  | @more s t r move _ ih =>
    rcases s with ⟨i,a,h,es⟩
    change Run _ (4,a,i,[]) _
    simp only [runningStep] at move
    split at move
    · rename_i enter
      split at move
      · cases move
        have jump : indexStep indexCode n (6,a,i,[n,i]) = some (.inl (9,a,i,[])) := by
          simp [indexStep,indexCode,show ¬i ≥ n by omega]
        exact .more rfl (.more rfl (.more jump (.more rfl (.more rfl (.more rfl
          (.more rfl (.more rfl (.more rfl ih))))))))
      · cases move
    · cases move

/- For every external state, the source returns exactly the results of the
   compiled code and preserves the state. Both terminate on the checked domain. -/
def IndexEquivalent (x : Int) : Prop :=
  ∀ (Heap Event : Type) (h : Heap) (es : List Event) (r : Int),
    Run (runningStep true x id) (0,0,h,es) (r,h,es) ↔
      Run (indexStep indexCode x) (0,0,0,[]) r

theorem indexAgreement {x y z : Int} {clip : Bool}
    (ok : indexExec true clip x y z ⟨.lit 0,.x⟩) :
    IndexEquivalent x ∧ Total (indexStep indexCode x) (0,0,0,[])
      (fun r => r = triangle (if clip then max x 0 else x)) := by
  have src := ok.2.2
  rw [branchValueAgreement ok.1,branchValueAgreement ok.2.1] at src
  have forward : ∀ (Heap Event : Type) (h : Heap) (es : List Event) (r : Int),
      Run (runningStep true x id) (0,0,h,es) (r,h,es) →
      Run (indexStep indexCode x) (0,0,0,[]) r :=
    fun _ _ _ _ _ run => .more rfl (.more rfl (.more rfl (.more rfl (liftIndex run))))
  have returned (Heap Event : Type) (h : Heap) (es : List Event) :
      Run (runningStep true x id) (0,0,h,es) (triangle (if clip then max x 0 else x),h,es) := by
    obtain ⟨⟨out,run⟩,post⟩ := src Heap Event h es
    rw [post _ run] at run
    simpa [value] using run
  have target := forward Unit Unit () [] _ (returned Unit Unit () [])
  refine ⟨?_, ⟨_,target⟩, fun _ other => nativeUnique other target⟩
  intro Heap Event h es r
  refine ⟨forward Heap Event h es r, ?_⟩
  intro other
  rw [nativeUnique other target]
  exact returned Heap Event h es

end AnyProof.Flow
