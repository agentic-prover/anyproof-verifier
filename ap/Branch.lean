/- A guarded return evaluates the comparison before exactly one arm.
   Fixed-width execution compares signed results. A proof must exclude
   overflow at each evaluated node, including both comparison operands. -/
namespace AffineVC

structure Branch where
  test : GuardAtom
  yes : Expr
  no : Expr

def branchValue (fixed : Bool) (x y z : Int) (e : Expr) : Int :=
  if fixed then machineResult x y z e else value x y z e

def branchTest (fixed : Bool) (x y z : Int) (g : GuardAtom) : Prop :=
  let a := branchValue fixed x y z g.lhs
  let b := branchValue fixed x y z g.rhs
  match g.op with
  | .eq => a = b
  | .ne => a ≠ b
  | .lt => a < b
  | .le => a ≤ b
  | .gt => a > b
  | .ge => a ≥ b

def branchSafe (fixed : Bool) (x y z : Int) (e : Expr) : Prop :=
  fixed = true → safe x y z e

def branchExec (fixed : Bool) (x y z : Int) (b : Branch) (post : Int → Prop) : Prop :=
  branchSafe fixed x y z b.test.lhs ∧ branchSafe fixed x y z b.test.rhs ∧
  (branchTest fixed x y z b.test →
    branchSafe fixed x y z b.yes ∧ post (branchValue fixed x y z b.yes)) ∧
  (¬branchTest fixed x y z b.test →
    branchSafe fixed x y z b.no ∧ post (branchValue fixed x y z b.no))

def branchVC (fixed : Bool) (x y z : Int) (b : Branch) (post : Int → Prop) : Prop :=
  branchSafe fixed x y z b.test.lhs ∧ branchSafe fixed x y z b.test.rhs ∧
  (atomHolds x y z b.test →
    branchSafe fixed x y z b.yes ∧ post (value x y z b.yes)) ∧
  (¬atomHolds x y z b.test →
    branchSafe fixed x y z b.no ∧ post (value x y z b.no))

theorem branchValueAgreement {fixed : Bool} {x y z : Int} {e : Expr}
    (h : branchSafe fixed x y z e) : branchValue fixed x y z e = value x y z e := by
  cases fixed
  · rfl
  · exact machineAgreement x y z e (h rfl)

theorem branchSound {fixed : Bool} {x y z : Int} {b : Branch} {post : Int → Prop}
    (h : branchVC fixed x y z b post) : branchExec fixed x y z b post := by
  obtain ⟨hl, hr, ht, hf⟩ := h
  have agree : branchTest fixed x y z b.test ↔ atomHolds x y z b.test := by
    simp only [branchTest, atomHolds, branchValueAgreement hl, branchValueAgreement hr]
  refine ⟨hl, hr, ?_, ?_⟩
  · intro test
    obtain ⟨hs, hp⟩ := ht (agree.mp test)
    exact ⟨hs, by rw [branchValueAgreement hs]; exact hp⟩
  · intro test
    obtain ⟨hs, hp⟩ := hf (mt agree.mpr test)
    exact ⟨hs, by rw [branchValueAgreement hs]; exact hp⟩

/- Preserve adjacency of comparison tokens. No update operators, comments,
   preprocessing, string literals or escaped line breaks. -/
def branchTokens : Nat → WordBytes → Option Words
  | 0, _ => none
  | _+1, [] => some []
  | n+1, b::bs => do
    if [9,10,13,32].contains b then branchTokens n (bs.dropWhile (fun c => [9,10,13,32].contains c))
    else if letter b || digit b then
      let w := (b::bs).takeWhile (fun c => letter c || digit c)
      return w :: (← branchTokens n ((b::bs).drop w.length))
    else if [33,60,61,62].contains b && bs.head? == some 61 then
      return [b,61] :: (← branchTokens n (bs.drop 1))
    else
      guard ([40,41,42,43,44,45,58,59,60,62,123,125].contains b)
      guard (!([43,45].contains b && bs.head? == some b))
      return [b] :: (← branchTokens n bs)

def branchTerm (ids ts : Words) : ParseResult :=
  chain (chain (primary ids (ts.length+1)) [42]) [43,45] ts

def branchGuard (ids ts : Words) : Option (GuardAtom × Words) := do
  let (l, op::more) ← branchTerm ids ts | none
  let (cmp, []) ← guardOp op | none
  let (r, rest) ← branchTerm ids more
  return (⟨l, cmp, r⟩, rest)

def branchBody (lang : Dialect) (ids tail : Words) : Option Branch := do
  let ret := asciiWord "return"
  let kw := asciiWord "if"
  match lang with
  | .rust =>
    let [45]::[62]::ty::[123]::i::rest := tail | none
    guard (ty == asciiWord "i32" && i == kw)
    let (g, [123]::a) ← branchGuard ids rest | none
    let (t, [125]::el::[123]::b) ← branchTerm ids a | none
    guard (el == asciiWord "else")
    let (f, [[125],[125]]) ← branchTerm ids b | none
    return ⟨g,t,f⟩
  | .python =>
    let tail := if tail.take 3 == [[45],[62],asciiWord "int"] then tail.drop 3 else tail
    let [58]::[10]::i::rest := tail | none
    guard (i == kw)
    let (g, [58]::[10]::r::a) ← branchGuard ids rest | none
    let (t, [10]::s::b) ← branchTerm ids a | none
    guard (r == ret && s == ret)
    let (f, []) ← branchTerm ids b | none
    return ⟨g,t,f⟩
  | _ =>
    let [123]::i::[40]::rest := tail | none
    guard (i == kw)
    let (g, [41]::arm) ← branchGuard ids rest | none
    let block := arm.head? == some [123]
    let r::a := (if block then arm.drop 1 else arm) | none
    let (t, [59]::more) ← branchTerm ids a | none
    let tail ← if block then do
      let [125]::tail := more | none
      pure tail
    else pure more
    let s::b := tail | none
    guard (r == ret && s == ret)
    let (f, suffix) ← branchTerm ids b
    guard (suffix == (if lang == .java then [[59],[125],[125]] else [[59],[125]]))
    return ⟨g,t,f⟩

def branchLines (raw : WordBytes) : Option Words := do
  guard (!raw.contains 9 && !raw.contains 13)
  let a := raw.takeWhile (· != 10)
  let 10::r ← some (raw.drop a.length) | none
  let b := r.takeWhile (· != 10)
  let 10::s ← some (r.drop b.length) | none
  let c := s.takeWhile (· != 10)
  let 10::t ← some (s.drop c.length) | none
  let d := t.takeWhile (· != 10)
  guard (t == d || t == d ++ [10])
  let lines := [a,b,c,d]
  guard (lines.map (fun l => (l.takeWhile (· == 32)).length) == [0,4,8,4])
  let parts ← lines.mapM (fun l => branchTokens (l.length+1) l)
  return List.intercalate [[10]] parts

def readBranch (lang : Dialect) (owner name raw : WordBytes) : Option (Words × Branch) := do
  let ts ← if lang == .python then branchLines raw else branchTokens (raw.length+1) raw
  let args ← afterName lang owner name ts
  let (ids,tail) ← readBinders lang 3 args
  guard (!ids.isEmpty && ids.length <= 3 && ids.eraseDups == ids)
  return (ids, ← branchBody lang ids tail)

end AffineVC

namespace AffineVC

def branchPost (names : Words) (claim : WordBytes) (x y z result : Int) : Prop :=
  match readEquation names claim with
  | some e => result = value x y z e
  | none =>
    match readBound names claim with
    | some bound => holdsBound x y z result bound
    | none => False

/- Both the witness and universal result concern the same parsed inputs.
   A malformed contract or empty domain cannot certify a function. -/
def branchContract (lang : Dialect) (owner name raw claim : WordBytes) (rules : Words) : Prop :=
  let fixed := lang != .python
  ∃ ids b, readBranch lang owner name raw = some (ids,b) ∧
    (∃ x y z, textRequires fixed ids rules x y z) ∧
    ∀ x y z, textRequires fixed ids rules x y z →
      branchExec fixed x y z b (branchPost ids claim x y z)

end AffineVC
