/- Direct calls between two integer functions in the same source file.
   Arguments are evaluated before the callee even when it ignores one.
   Unused argument slots are filled with the constant zero by the reader. -/
namespace AffineVC

structure DirectCall where
  first : Expr
  second : Expr
  third : Expr
  body : Expr

def callExec (fixed : Bool) (x y z : Int) (p : DirectCall)
    (accept : Int → Int → Int → Prop) (post : Int → Prop) : Prop :=
  let a := branchValue fixed x y z p.first
  let b := branchValue fixed x y z p.second
  let c := branchValue fixed x y z p.third
  branchSafe fixed x y z p.first ∧ branchSafe fixed x y z p.second ∧
  branchSafe fixed x y z p.third ∧ accept a b c ∧
  branchSafe fixed a b c p.body ∧ post (branchValue fixed a b c p.body)

def callVC (fixed : Bool) (x y z : Int) (p : DirectCall)
    (accept : Int → Int → Int → Prop) (post : Int → Prop) : Prop :=
  let a := value x y z p.first
  let b := value x y z p.second
  let c := value x y z p.third
  branchSafe fixed x y z p.first ∧ branchSafe fixed x y z p.second ∧
  branchSafe fixed x y z p.third ∧ accept a b c ∧
  branchSafe fixed a b c p.body ∧ post (value a b c p.body)

theorem callSound {fixed : Bool} {x y z : Int} {p : DirectCall}
    {accept : Int → Int → Int → Prop} {post : Int → Prop}
    (h : callVC fixed x y z p accept post) : callExec fixed x y z p accept post := by
  obtain ⟨ha, hb, hc, admit, hs, hp⟩ := h
  unfold callExec
  simp only [branchValueAgreement ha, branchValueAgreement hb, branchValueAgreement hc]
  exact ⟨ha, hb, hc, admit, hs, by rw [branchValueAgreement hs]; exact hp⟩

/- Preserve the boundary between Python definitions and between a function
   header and its indented return. Do not accept implicit continuations. -/
def callLines : Nat → WordBytes → Option Words
  | 0, _ => none
  | _+1, [] => some []
  | n+1, raw => do
    let line := raw.takeWhile (· != 10)
    let rest := (raw.drop line.length).drop 1
    let more ← callLines n rest
    if line.isEmpty then return more
    let indent := (line.takeWhile (· == 32)).length
    guard (indent == 0 || indent == 4)
    let tokens ← branchTokens (line.length+1) line
    guard (!tokens.isEmpty)
    return [(if indent == 0 then [10] else [10,32])] ++ tokens ++ more

def callHeader (lang : Dialect) (owner name : WordBytes) (second : Bool) (ts : Words) :
    Option (Words × Words) := do
  guard (functionAllowed lang name)
  let args ← match lang with
    | .python => do
      let [10]::start := ts | none
      afterName .python [] name start
    | .java => do
      if second then
        let part := optionalWord [asciiWord "public", asciiWord "private", asciiWord "protected"] ts
        let st::ty::id::[40]::args := part | none
        guard (st == asciiWord "static" && ty == asciiWord "int" && id == name)
        pure args
      else afterName .java owner name ts
    | _ => afterName lang [] name ts
  let (ids, tail) ← readBinders lang 3 args
  guard (!ids.isEmpty && ids.length <= 3 && ids.eraseDups == ids && !ids.contains (asciiWord "result"))
  guard (lang != .rust || !ids.contains [95])
  match lang with
  | .python =>
    let tail := if tail.take 3 == [[45],[62],asciiWord "int"] then tail.drop 3 else tail
    let [58]::rest := tail | none
    let r::body := optionalWord [[10,32]] rest | none
    guard (r == asciiWord "return")
    return (ids, body)
  | .rust =>
    let [45]::[62]::ty::[123]::body := tail | none
    guard (ty == asciiWord "i32")
    return (ids, body)
  | _ =>
    let [123]::r::body := tail | none
    guard (r == asciiWord "return")
    return (ids, body)

def callEnd (lang : Dialect) (ts : Words) : Option Words := do
  match lang with
  | .python => return ts
  | .rust =>
    let [125]::tail := ts | none
    return tail
  | _ =>
    let [59]::[125]::tail := ts | none
    return tail

def callArguments (ids : Words) (arity : Nat) (body : Expr) (ts : Words) :
    Option (DirectCall × Words) := do
  let (a, more) ← branchTerm ids ts
  if arity == 1 then
    let [41]::tail := more | none
    return (⟨a,.lit 0,.lit 0,body⟩, tail)
  let [44]::rest := more | none
  let (b, next) ← branchTerm ids rest
  if arity == 2 then
    let [41]::tail := next | none
    return (⟨a,b,.lit 0,body⟩, tail)
  guard (arity == 3)
  let [44]::last := next | none
  let (c, [41]::tail) ← branchTerm ids last | none
  return (⟨a,b,c,body⟩, tail)

def readCall (lang : Dialect) (owner name helper raw : WordBytes) :
    Option (Words × Words × DirectCall) := do
  guard (name != helper)
  let ts ← if lang == .python then do
      guard (!raw.contains 9 && !raw.contains 13)
      callLines 12 raw
    else branchTokens (raw.length+1) raw
  let (params, start) ← callHeader lang owner helper false ts
  let (body, suffix) ← branchTerm params start
  let (ids, call) ← callHeader lang owner name true (← callEnd lang suffix)
  guard (!ids.contains helper)
  let target::[40]::args := call | none
  guard (target == helper)
  let (p, rest) ← callArguments ids params.length body args
  let tail ← callEnd lang rest
  guard (tail == (if lang == .java then [[125]] else []))
  return (ids, params, p)

def callContract (lang : Dialect) (owner name helper raw claim : WordBytes)
    (rules helperRules : Words) : Prop :=
  let fixed := lang != .python
  ∃ ids params p, readCall lang owner name helper raw = some (ids,params,p) ∧
    (∃ x y z, textRequires fixed ids rules x y z) ∧
    ∀ x y z, textRequires fixed ids rules x y z →
      callExec fixed x y z p (textRequires fixed params helperRules)
        (branchPost ids claim x y z)

end AffineVC
