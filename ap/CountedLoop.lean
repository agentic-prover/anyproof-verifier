/- Counted loops over an immutable integer limit. A completed prefix
   records each counter increment and each accumulator update. -/
namespace AffineVC

def plusStep : Expr := .plus .x .y

inductive LoopTrace (fixed : Bool) (start step : Int) : Nat → Int → Prop where
  | zero : LoopTrace fixed start step 0 start
  | next {i : Nat} {acc : Int} (prev : LoopTrace fixed start step i acc)
      (counter : branchSafe fixed i 1 0 plusStep)
      (advance : branchValue fixed i 1 0 plusStep = (↑(i+1) : Int))
      (update : branchSafe fixed acc step 0 plusStep) :
      LoopTrace fixed start step (i+1) (branchValue fixed acc step 0 plusStep)

theorem traceUnique {fixed : Bool} {start step r : Int} {n : Nat}
    (a : LoopTrace fixed start step n r) :
    ∀ s, LoopTrace fixed start step n s → s = r := by
  induction a with
  | zero =>
    intro s b
    cases b
    rfl
  | next prev _ _ _ ih =>
    intro s b
    cases b with
    | next other _ _ _ =>
      rw [ih _ other]

theorem prefixSound {fixed : Bool} {start step : Int} (n : Nat)
    (ok : ∀ i : Int, 0 ≤ i → i < n →
      branchSafe fixed i 1 0 plusStep ∧
      branchSafe fixed (start + i * step) step 0 plusStep) :
    LoopTrace fixed start step n (start + ↑n * step) := by
  induction n with
  | zero => simpa using LoopTrace.zero (fixed := fixed) (start := start) (step := step)
  | succ n ih =>
    obtain ⟨counter, update⟩ := ok n (by omega) (by omega)
    have prev := ih (fun i lo hi => ok i lo (by omega))
    have advance : branchValue fixed n 1 0 plusStep = (↑(n+1) : Int) := by
      rw [branchValueAgreement counter]
      simp [plusStep, value]
    have next := LoopTrace.next prev counter advance update
    rw [branchValueAgreement update] at next
    simpa [plusStep, value, Int.add_mul, Int.add_assoc] using next

structure CountedLoop where
  init : Expr
  limit : Expr
  step : Int

def loopExec (fixed : Bool) (x y z : Int) (p : CountedLoop) (post : Int → Prop) : Prop :=
  let limit := branchValue fixed x y z p.limit
  let start := branchValue fixed x y z p.init
  branchSafe fixed x y z p.init ∧ branchSafe fixed x y z p.limit ∧
    (∃ r, LoopTrace fixed start p.step limit.toNat r) ∧
    ∀ r, LoopTrace fixed start p.step limit.toNat r → post r

def loopVC (fixed : Bool) (x y z : Int) (p : CountedLoop) (post : Int → Prop) : Prop :=
  let limit := value x y z p.limit
  let start := value x y z p.init
  branchSafe fixed x y z p.init ∧ branchSafe fixed x y z p.limit ∧
    (∀ i : Int, 0 ≤ i → i < limit →
      branchSafe fixed i 1 0 plusStep ∧
      branchSafe fixed (start + i * p.step) p.step 0 plusStep) ∧
    post (start + max limit 0 * p.step)

theorem loopSound {fixed : Bool} {x y z : Int} {p : CountedLoop} {post : Int → Prop}
    (h : loopVC fixed x y z p post) : loopExec fixed x y z p post := by
  obtain ⟨initial, bound, updates, result⟩ := h
  unfold loopExec
  simp only [branchValueAgreement initial, branchValueAgreement bound]
  have trace := prefixSound (fixed := fixed) (start := value x y z p.init) (step := p.step)
    (value x y z p.limit).toNat (fun i lo hi => updates i lo (by omega))
  refine ⟨initial, bound, ⟨_, trace⟩, ?_⟩
  intro r run
  rw [traceUnique trace r run,
    show (↑(value x y z p.limit).toNat : Int) = max (value x y z p.limit) 0 by omega]
  exact result

end AffineVC

namespace AffineVC

def loopTokens : Nat → WordBytes → Option Words
  | 0, _ => none
  | _+1, [] => some []
  | n+1, b::bs => do
    if [9,10,13,32].contains b then loopTokens n (bs.dropWhile (fun c => [9,10,13,32].contains c))
    else if letter b || digit b then
      let w := (b::bs).takeWhile (fun c => letter c || digit c)
      return w :: (← loopTokens n ((b::bs).drop w.length))
    else if [[43,43],[43,61],[46,46]].contains ((b::bs).take 2) then
      return (b::bs).take 2 :: (← loopTokens n (bs.drop 1))
    else
      guard ([40,41,42,43,44,45,58,59,60,61,62,123,125].contains b)
      guard (!(b == 45 && bs.head? == some 45))
      return [b] :: (← loopTokens n bs)

def loopLines (raw : WordBytes) : Option Words := do
  guard (!raw.contains 9 && !raw.contains 13)
  let a := raw.takeWhile (· != 10)
  let 10::r := raw.drop a.length | none
  let b := r.takeWhile (· != 10)
  let 10::s := r.drop b.length | none
  let c := s.takeWhile (· != 10)
  let 10::t := s.drop c.length | none
  let d := t.takeWhile (· != 10)
  let 10::u := t.drop d.length | none
  let e := u.takeWhile (· != 10)
  guard (u == e || u == e ++ [10])
  let lines := [a,b,c,d,e]
  guard (lines.map (fun l => (l.takeWhile (· == 32)).length) == [0,4,4,8,4])
  let parts ← lines.mapM (fun l => loopTokens (l.length+1) l)
  return List.intercalate [[10]] parts

def loopBody (lang : Dialect) (ids ts : Words) :
    Option (WordBytes × WordBytes × Expr × Expr × WordBytes) := do
  let kw := asciiWord "for"
  let ty := asciiWord "int"
  match lang with
  | .python =>
    let ts := if ts.take 3 == [[45],[62],ty] then ts.drop 3 else ts
    let [58]::[10]::acc::[61]::a := ts | none
    let (start, [10]::f::i::k::r::[40]::b) ← branchTerm ids a | none
    guard (f == kw && k == asciiWord "in" && r == asciiWord "range")
    let (limit, [41]::[58]::[10]::dst::[43,61]::step::rest) ← branchTerm ids b | none
    guard (dst == acc && rest == [[10],asciiWord "return",acc])
    return (acc,i,start,limit,step)
  | .rust =>
    let [45]::[62]::t::[123]::l::m::acc::[61]::a := ts | none
    guard (t == asciiWord "i32" && l == asciiWord "let" && m == asciiWord "mut")
    let (start, [59]::f::i::k::[48]::[46,46]::b) ← branchTerm ids a | none
    guard (f == kw && k == asciiWord "in")
    let (limit, [123]::dst::[43,61]::step::rest) ← branchTerm ids b | none
    guard (dst == acc && rest == [[59],[125],acc,[125]])
    return (acc,i,start,limit,step)
  | _ =>
    let [123]::t::acc::[61]::a := ts | none
    let (start, [59]::f::[40]::u::i::[61]::[48]::[59]::j::[60]::b) ← branchTerm ids a | none
    guard (t == ty && f == kw && u == ty && i == j)
    let (limit, [59]::index::[43,43]::[41]::body) ← branchTerm ids b | none
    let block := body.head? == some [123]
    let dst::[43,61]::step::[59]::rest := (if block then body.drop 1 else body) | none
    guard (index == i && dst == acc)
    guard (rest == (if block then [[125]] else []) ++ [asciiWord "return",acc,[59],[125]]
      ++ (if lang == .java then [[125]] else []))
    return (acc,i,start,limit,step)

def readLoop (lang : Dialect) (owner name raw : WordBytes) :
    Option (Words × CountedLoop) := do
  let ts ← if lang == .python then loopLines raw else loopTokens (raw.length+1) raw
  let args ← afterName lang owner name ts
  let (ids,tail) ← readBinders lang 3 args
  guard (!ids.isEmpty && ids.length <= 3 && ids.eraseDups == ids)
  let (acc,i,start,limit,step) ← loopBody lang ids tail
  guard (bindingAllowed lang acc && (bindingAllowed lang i || (lang == .rust && i == [95])) && i != acc && !ids.contains i && !ids.contains acc)
  guard (lang != .python || !(name::acc::i::ids).contains (asciiWord "range"))
  guard (lang != .rust || !(acc::ids).contains [95])
  let .lit k ← variableOrInt [] step | none
  return (ids, ⟨start,limit,k⟩)

def loopContract (lang : Dialect) (owner name raw claim : WordBytes) (rules : Words) : Prop :=
  let fixed := lang != .python
  ∃ ids p, readLoop lang owner name raw = some (ids,p) ∧
    (∃ x y z, textRequires fixed ids rules x y z) ∧
    ∀ x y z, textRequires fixed ids rules x y z →
      loopExec fixed x y z p (branchPost ids claim x y z)

end AffineVC
