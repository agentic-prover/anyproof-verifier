/- Two early returns followed by a final expression. Only local signed
   arguments may be compared or returned. The second test is conditional. -/
namespace AffineVC

structure TwoGuards where
  first : GuardAtom
  early : Expr
  rest : Branch

def twoExec (x y z : Int) (p : TwoGuards) (post : Int → Prop) : Prop :=
  safe x y z p.first.lhs ∧ safe x y z p.first.rhs ∧
  (branchTest true x y z p.first → safe x y z p.early ∧ post (machineResult x y z p.early)) ∧
  (¬branchTest true x y z p.first → branchExec true x y z p.rest post)

def twoVC (x y z : Int) (p : TwoGuards) (post : Int → Prop) : Prop :=
  safe x y z p.first.lhs ∧ safe x y z p.first.rhs ∧
  (atomHolds x y z p.first → safe x y z p.early ∧ post (value x y z p.early)) ∧
  (¬atomHolds x y z p.first → branchVC true x y z p.rest post)

theorem twoSound {x y z : Int} {p : TwoGuards} {post : Int → Prop}
    (h : twoVC x y z p post) : twoExec x y z p post := by
  obtain ⟨l,r,t,f⟩ := h
  have agree : branchTest true x y z p.first ↔ atomHolds x y z p.first := by
    simp only [branchTest, branchValue, atomHolds, machineAgreement x y z _ l,
      machineAgreement x y z _ r, ↓reduceIte]
  refine ⟨l,r,?_,fun g => branchSound (f (mt agree.mpr g))⟩
  intro g
  obtain ⟨ok,postcondition⟩ := t (agree.mp g)
  exact ⟨ok, by rw [machineAgreement x y z _ ok]; exact postcondition⟩

def pickArg (ids : Words) (w : WordBytes) : Option Expr := do
  let [a,b,c] := ids | none
  if w == a then return .x
  if w == b then return .y
  if w == c then return .z
  none

def earlyArm (rust : Bool) (ids ts : Words) : Option (GuardAtom × Expr × Words) := do
  let kw::tail := ts | none
  guard (kw == asciiWord "if")
  let tail ← if rust then pure tail else do
    let [40]::more := tail | none
    pure more
  let l::op::r::rest := tail | none
  let (cmp,[]) ← guardOp op | none
  let rest ← if rust then pure rest else do
    let [41]::more := rest | none
    pure more
  let block := rest.head? == some [123]
  guard (!rust || block)
  let ret::w::[59]::more := (if block then rest.drop 1 else rest) | none
  guard (ret == asciiWord "return")
  let after ← if block then do
    let [125]::tail := more | none
    pure tail
  else pure more
  return (⟨← pickArg ids l, cmp, ← pickArg ids r⟩, ← pickArg ids w, after)

def twoComments : Nat → WordBytes → Option WordBytes
  | 0, _ => none
  | fuel+1, raw => do
    let body := raw.dropWhile (fun c => [9,10,13,32].contains c)
    match body with
    | 47::47::tail =>
      let line := tail.takeWhile (· != 10)
      guard (!line.contains 13)
      twoComments fuel (tail.drop line.length)
    | _ => return body

def readTwo (lang : Dialect) (name raw : WordBytes) : Option (Words × TwoGuards) := do
  guard (lang == .c || lang == .cpp || lang == .rust)
  guard (!raw.contains 92 && raw.all (fun b => [9,10,13].contains b || (32 <= b && b < 127)))
  let clean ← twoComments 9 raw
  let tokens ← branchTokens (clean.length+1) clean
  let args ← afterName lang [] name tokens
  let (ids,tail) ← readBinders lang 3 args
  guard (ids.length == 3 && ids.eraseDups == ids && !ids.contains (asciiWord "result"))
  let rust := lang == .rust
  let tail ← if rust then do
    let [45]::[62]::ty::body := tail | none
    guard (ty == asciiWord "i32")
    pure body
  else pure tail
  let [123]::body := tail | none
  let (a,t,next) ← earlyArm rust ids body
  let (b,u,last) ← earlyArm rust ids next
  let w ← if rust then do
    let [w,[125]] := last | none
    pure w
  else do
    let ret::w::suffix := last | none
    guard (ret == asciiWord "return" && suffix == [[59],[125]])
    pure w
  return (ids, ⟨a,t,⟨b,u,← pickArg ids w⟩⟩)


def readTwoEquation (ids ts : Words) : Option TwoGuards := do
  let lhs::[61,61]::[40]::a::kw::tail := ts | none
  let (g,el::[40]::b::kw'::more) ← branchGuard ids tail | none
  let (h,[el',c,[41],[41]]) ← branchGuard ids more | none
  guard (lhs == asciiWord "result" && kw == asciiWord "if" && kw' == kw &&
         el == asciiWord "else" && el' == el)
  return ⟨g,← pickArg ids a,⟨h,← pickArg ids b,← pickArg ids c⟩⟩

def twoHolds (x y z r : Int) (p : TwoGuards) : Prop :=
  (atomHolds x y z p.first → r = value x y z p.early) ∧
  (¬atomHolds x y z p.first → pieceHolds x y z r p.rest)

def twoPost (ids claimTokens : Words) (x y z r : Int) : Prop :=
  match readTwoEquation ids claimTokens with
  | some e => twoHolds x y z r e
  | none =>
    match ids with
    | [a,b,c] =>
      let res := asciiWord "result"
      let alt := asciiWord "or"
      let le := [60,61]
      let eq := [61,61]
      if claimTokens == [b,le,res] then y ≤ r
      else if claimTokens == [res,le,c] then r ≤ z
      else if claimTokens == [b,le,res,le,c] ||
              claimTokens == [b,le,res,asciiWord "and",res,le,c] then y ≤ r ∧ r ≤ z
      else if claimTokens == [a,[62,61],b,alt,res,eq,b] then x ≥ y ∨ r = y
      else if claimTokens == [a,le,c,alt,res,eq,c] then x ≤ z ∨ r = z
      else if claimTokens == [a,[60],b,alt,a,[62],c,alt,res,eq,a] then x < y ∨ x > z ∨ r = x
      else False
    | _ => False

def twoContract (lang : Dialect) (name raw claim : WordBytes) (rules : Words) : Prop :=
  ∃ ids p ts, readTwo lang name raw = some (ids,p) ∧ branchTokens (claim.length+1) claim = some ts ∧
    (∃ x y z, textRequires true ids rules x y z) ∧
    ∀ x y z, textRequires true ids rules x y z → twoExec x y z p (twoPost ids ts x y z)

noncomputable def observedTwo (x y z : Int) (p : TwoGuards) : Int × List NativeEvent := by
  classical
  let eval := observedWord (BitVec.ofInt 32 x) (BitVec.ofInt 32 y) (BitVec.ofInt 32 z)
  let next := if branchTest true x y z p.first then ((eval p.early).1.toInt,(eval p.early).2)
              else observedBranch x y z p.rest
  exact (next.1, (eval p.first.lhs).2 ++ (eval p.first.rhs).2 ++ next.2)

def twoNormal (x y z : Int) (p : TwoGuards) : Prop :=
  ∃ r, observedTwo x y z p = (r,[]) ∧ twoExec x y z p (fun v => v = r)

theorem twoReturns {x y z : Int} {p : TwoGuards} {post : Int → Prop}
    (h : twoExec x y z p post) : twoNormal x y z p := by
  obtain ⟨l,r,t,f⟩ := h
  by_cases g : branchTest true x y z p.first
  · refine ⟨machineResult x y z p.early, ?_,l,r,fun _ => ⟨(t g).1,rfl⟩,fun ng => False.elim (ng g)⟩
    simp [observedTwo,g,observedAgreement,machineResult]
  · obtain ⟨v,observed,run⟩ := nativeNormal (f g)
    refine ⟨v,?_,l,r,fun pos => False.elim (g pos),fun _ => run⟩
    simp [observedTwo,g,observedAgreement,observed]

def twoFrame (lang : Dialect) (name raw kind claim : WordBytes) (rules : Words) : Prop :=
  nativeText kind claim = true ∧ ∃ ids p, readTwo lang name raw = some (ids,p) ∧
    (∃ x y z, textRequires true ids rules x y z) ∧
    ∀ x y z, textRequires true ids rules x y z → twoNormal x y z p

theorem twoFrameSound {lang : Dialect} {name raw kind claim equation : WordBytes} {rules : Words}
    (wording : nativeText kind claim = true) (check : twoContract lang name raw equation rules) :
    twoFrame lang name raw kind claim rules := by
  obtain ⟨ids,p,_,source,_,point,run⟩ := check
  exact ⟨wording,ids,p,source,point,fun x y z h => twoReturns (run x y z h)⟩

end AffineVC
