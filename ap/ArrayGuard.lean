namespace AnyProof.Flow

inductive SliceGuard where
  | direct | lt | gt
  deriving DecidableEq

/- Both strict comparisons select exactly the nonempty half-open slices. -/
def guardedTokens (lang : ArrayLang) (m : FillMode) (edge : ArrayEdge) (g : SliceGuard) :
    List Bytes :=
  let (c,vis,target) := edge
  let ts := forwardingTokens lang m { c with fn := target } c.fn vis
  if g == .direct then ts else
    let w := ascii
    let lo := if m == .interval then c.lo else w "0"
    let hi := if m != .whole then [c.hi] else if lang == .rust then
      [c.buf,w ".",w "len",w "(",w ")"] else [c.buf,w ".",w "length"]
    let test := if g == .lt then [lo,w "<"] ++ hi else hi ++ [w ">",lo]
    let cond := if lang == .rust then test else [w "("] ++ test ++ [w ")"]
    let cut := (ts.takeWhile (· != w "{")).length + 1
    ts.take cut ++ [w "if"] ++ cond ++ [w "{"] ++ ts.drop cut ++ [w "}"]

def guardTokens (lang : ArrayLang) (m : FillMode) : List (ArrayEdge × SliceGuard) → List Bytes
  | [] => []
  | (edge,g)::rest =>
    let head := guardedTokens lang m edge g
    (if lang == .java && !rest.isEmpty then head.dropLast else head) ++ guardTokens lang m rest

def guardBody (lang : ArrayLang) (m : FillMode) (h : FillNames)
    (edges : List (ArrayEdge × SliceGuard)) (path : List (FillNames × SliceGuard))
    (suffix : Nat) (source : Bytes) : Bytes :=
  let cut := source.length - suffix
  let before := source.take cut
  let links := edges.map Prod.fst
  if before.getLast? == some 125 && !source.contains 47 && !edges.isEmpty &&
      pathBindings lang m [h.fn] links && pathMatches m links h.fn (path.map Prod.fst) &&
      (path.all fun p => edges.any fun e => e.1.1.fn == p.1.fn && e.2 == p.2) &&
      fillSource lang (source.drop cut) == some (guardTokens lang m edges)
    then before ++ (if lang == .java then [125] else [])
    else []

end AnyProof.Flow

namespace AnyProof.Flow

abbrev GuardCalls := List (SliceGuard × List PairClause)

def emptyTargets : GuardCalls → List (List PairClause)
  | [] => []
  | (.direct,cs)::rest => cs :: emptyTargets rest
  | _ => []

/- Evaluation stops at the first false test. No domain obligation for
   the callee is imposed when the call is skipped. -/
def GuardRun (lang : ArrayLang) (op : Adjust) (v : Int) (hi lo : Nat)
    (xs out : List Int) : GuardCalls → Prop
  | [] => Run (adjustStep lang op v hi) (lo,xs) out
  | (g,cs)::rest =>
    if g = .direct ∨ lo < hi then
      callDomain cs xs lo hi v ∧ GuardRun lang op v hi lo xs out rest
    else out = xs

def guardMeaning (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (entry : List PairClause) (ds : GuardCalls) : Prop :=
  ∀ xs lo hi v, fillDomain m xs lo hi → hi ≤ storeCap lang → callDomain entry xs lo hi v →
    remainingSafe op v hi lo xs ∧ (∃ out, GuardRun lang op v hi lo xs out ds) ∧
    ∀ out, GuardRun lang op v hi lo xs out ds → changedOnly xs lo hi (fun _ => op.eval v) out

theorem guardSound (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (entry : List PairClause) (ds : GuardCalls)
    (safe : pairMeaning lang m op entry)
    (scalars : ∀ v, operandInput entry v → ∀ d ∈ emptyTargets ds, operandInput d v)
    (cells : ∀ x v, pairInput entry x v → ∀ d ∈ ds.map Prod.snd, pairInput d x v) :
    guardMeaning lang m op entry ds := by
  intro xs lo hi v dom cap pre
  obtain ⟨fits,total⟩ := safe xs lo hi v pre.1.1 pre.2
  refine ⟨fits,?_⟩
  have run := (total dom cap).1
  have nonempty : lo < hi → ∀ d ∈ ds.map Prod.snd, operandInput d v := by
    intro lt d hd
    have bound : lo < xs.length := Nat.lt_of_lt_of_le lt dom.2.1
    have pair := cells xs[lo] v (pre.2 lo (by omega) lt _ (by simp [bound])) d hd
    refine ⟨pair.2.1, ?_⟩
    intro c hc
    obtain ⟨mem, scalar⟩ := List.mem_filter.mp hc
    have ok := pair.2.2 c mem
    cases c with
    | single side r =>
      cases side
      · exact ok
      · simp [operandOnly] at scalar
    | relation => simp [operandOnly] at scalar
  have full : lo < hi → ∀ d ∈ ds.map Prod.snd, callDomain d xs lo hi v :=
    fun lt d hd => ⟨nonempty lt d hd, fun j l u x r => cells x v (pre.2 j l u x r) d hd⟩
  have empty : ¬ lo < hi → ∀ d ∈ emptyTargets ds, callDomain d xs lo hi v :=
    fun lt d hd => ⟨scalars v pre.1 d hd, fun j l u x r => by omega⟩
  clear nonempty cells scalars
  induction ds with
  | nil => simpa [GuardRun,Total] using run
  | cons head tail ih =>
    obtain ⟨g,cs⟩ := head
    by_cases lt : lo < hi
    · have here := full lt cs (by simp)
      have next := ih (fun t d hd => full t d (by simp [hd])) (fun t => (t lt).elim)
      simpa [GuardRun,lt,here] using next
    · cases g with
      | direct =>
        have here := empty lt cs (by simp [emptyTargets])
        have next := ih (fun t => (lt t).elim) (fun t d hd => empty t d (by simp [emptyTargets,hd]))
        simpa [GuardRun,here] using next
      | lt | gt =>
        have noChange : changedOnly xs lo hi (fun _ => op.eval v) xs := by
          refine ⟨rfl,?_⟩
          intro j
          rw [if_neg (by omega)]
        simpa [GuardRun,lt] using noChange

end AnyProof.Flow
