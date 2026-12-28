namespace AnyProof.Flow

inductive EmptyCmp where
  | same | reverse | ge | le
  deriving DecidableEq

inductive EdgeTest where
  | regular (g : SliceGuard)
  | early (test : EmptyCmp) (braced : Bool)
  deriving DecidableEq

def EdgeTest.normal : EdgeTest → SliceGuard
  | .regular g => g
  | .early _ _ => .lt

def EdgeTest.calls (lo hi : Nat) : EdgeTest → Prop
  | .regular .direct => True
  | .regular .lt => lo < hi
  | .regular .gt => hi > lo
  | .early .same _ => ¬ lo = hi
  | .early .reverse _ => ¬ hi = lo
  | .early .ge _ => ¬ lo ≥ hi
  | .early .le _ => ¬ hi ≤ lo

/- The fill domain supplies ordered bounds. Equality alone would not
   characterize an empty slice for arbitrary reversed endpoints. -/
theorem earlyCorrespondence (lo hi : Nat) (ordered : lo ≤ hi) (g : EdgeTest) :
    g.calls lo hi ↔ g.normal = .direct ∨ lo < hi := by
  cases g with
  | regular s => cases s <;> simp [EdgeTest.calls, EdgeTest.normal]
  | early test _ => cases test <;> simp [EdgeTest.calls, EdgeTest.normal] <;> omega

/- The ordinary reader emits individual comparison characters. Additionally
   check adjacency so a split operator cannot match a valid guard. -/
def adjacentOps : Bytes → Bool
  | [] => true
  | 61::61::xs | 60::61::xs | 62::61::xs => adjacentOps xs
  | 61::_ => false
  | _::xs => adjacentOps xs

def earlyTokens (lang : ArrayLang) (m : FillMode) (e : ArrayEdge) : EdgeTest → List Bytes
  | .regular g => guardedTokens lang m e g
  | .early test braced =>
    let c := e.1
    let w := ascii
    let lo := if m == .interval then c.lo else w "0"
    let hi := if m != .whole then [c.hi] else if lang == .rust then
      [c.buf,w ".",w "len",w "(",w ")"] else [c.buf,w ".",w "length"]
    let cmp := match test with
      | .same => [lo,w "=",w "="] ++ hi
      | .reverse => hi ++ [w "=",w "=",lo]
      | .ge => [lo,w ">",w "="] ++ hi
      | .le => hi ++ [w "<",w "=",lo]
    let cond := if lang == .rust then cmp else [w "("] ++ cmp ++ [w ")"]
    let ret := if braced then [w "{",w "return",w ";",w "}"] else [w "return",w ";"]
    let ts := guardedTokens lang m e .direct
    let cut := (ts.takeWhile (· != w "{")).length + 1
    ts.take cut ++ [w "if"] ++ cond ++ ret ++ ts.drop cut

def earlyDeclarations (lang : ArrayLang) (m : FillMode) : List (ArrayEdge × EdgeTest) → List Bytes
  | [] => []
  | (e,g)::rest =>
    let head := earlyTokens lang m e g
    (if lang == .java && !rest.isEmpty then head.dropLast else head) ++ earlyDeclarations lang m rest

def earlyBody (lang : ArrayLang) (m : FillMode) (h : FillNames)
    (edges : List (ArrayEdge × EdgeTest)) (path : List (FillNames × EdgeTest))
    (suffix : Nat) (source : Bytes) : Bytes :=
  let cut := source.length - suffix
  let before := source.take cut
  let rest := source.drop cut
  let links := edges.map Prod.fst
  if before.getLast? == some 125 && !source.contains 47 && !edges.isEmpty &&
      pathBindings lang m [h.fn] links && pathMatches m links h.fn (path.map Prod.fst) &&
      (path.all fun p => edges.any fun e => e.1.1.fn == p.1.fn && e.2 == p.2) &&
      (lang != .rust || edges.all fun e => match e.2 with | .early _ b => b | _ => true) &&
      adjacentOps rest && fillSource lang rest == some (earlyDeclarations lang m edges)
    then before ++ (if lang == .java then [125] else [])
    else []

end AnyProof.Flow

namespace AnyProof.Flow

abbrev EarlyCalls := List (EdgeTest × List PairClause)

def normalCalls (ds : EarlyCalls) : GuardCalls := ds.map fun p => (p.1.normal,p.2)

def EarlyRun (lang : ArrayLang) (op : Adjust) (v : Int) (hi lo : Nat)
    (xs out : List Int) : EarlyCalls → Prop
  | [] => Run (adjustStep lang op v hi) (lo,xs) out
  | (g,cs)::rest =>
    (g.calls lo hi → callDomain cs xs lo hi v ∧ EarlyRun lang op v hi lo xs out rest) ∧
    (¬ g.calls lo hi → out = xs)

theorem earlyRunIff (lang : ArrayLang) (op : Adjust) (v : Int) (hi lo : Nat)
    (xs out : List Int) (ds : EarlyCalls) (ordered : lo ≤ hi) :
    EarlyRun lang op v hi lo xs out ds ↔ GuardRun lang op v hi lo xs out (normalCalls ds) := by
  induction ds with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨g,cs⟩ := head
    change _ ↔ GuardRun lang op v hi lo xs out ((g.normal,cs)::normalCalls tail)
    rw [EarlyRun, GuardRun, earlyCorrespondence lo hi ordered g, ih]
    split <;> grind

def earlyMeaning (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (entry : List PairClause) (ds : EarlyCalls) : Prop :=
  ∀ xs lo hi v, fillDomain m xs lo hi → hi ≤ storeCap lang → callDomain entry xs lo hi v →
    remainingSafe op v hi lo xs ∧ (∃ out, EarlyRun lang op v hi lo xs out ds) ∧
    ∀ out, EarlyRun lang op v hi lo xs out ds → changedOnly xs lo hi (fun _ => op.eval v) out

theorem liftEarly (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (entry : List PairClause) (ds : EarlyCalls)
    (proof : guardMeaning lang m op entry (normalCalls ds)) : earlyMeaning lang m op entry ds := by
  intro xs lo hi v dom cap pre
  obtain ⟨safe,⟨out,run⟩,post⟩ := proof xs lo hi v dom cap pre
  exact ⟨safe, ⟨out,(earlyRunIff _ _ _ _ _ _ _ _ dom.1).mpr run⟩,
    fun y h => post y ((earlyRunIff _ _ _ _ _ _ _ _ dom.1).mp h)⟩

end AnyProof.Flow
