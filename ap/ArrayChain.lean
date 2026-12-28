namespace AnyProof.Flow

/- A wrapper consumes exactly the previous definition's signature by
   position. Only the last Java method closes the surrounding class. -/
def chainBindings (lang : ArrayLang) (m : FillMode) (prev : Bytes) :
    List (FillNames × Bool) → Bool
  | [] => true
  | (c,_)::rest =>
    let dialect := match lang with
      | .c => AffineVC.Dialect.c
      | .cpp => .cpp
      | .java => .java
      | .rust => .rust
    let params := c.buf :: fillArgs m c
    AffineVC.functionAllowed dialect c.fn && params.all (AffineVC.bindingAllowed dialect) &&
      params.eraseDups.length == params.length && !params.contains prev &&
      chainBindings lang m c.fn rest

def chainTokens (lang : ArrayLang) (m : FillMode) (prev : Bytes) :
    List (FillNames × Bool) → List Bytes
  | [] => []
  | (c,exported)::rest =>
    let head := forwardingTokens lang m { c with fn := prev } c.fn exported
    (if lang == .java && !rest.isEmpty then head.dropLast else head) ++
      chainTokens lang m c.fn rest

def chainBody (lang : ArrayLang) (m : FillMode) (h : FillNames)
    (links : List (FillNames × Bool)) (suffix : Nat) (source : Bytes) : Bytes :=
  let cut := source.length - suffix
  let before := source.take cut
  let names := h.fn :: links.map (fun p => p.1.fn)
  if before.getLast? == some 125 && !source.contains 47 && !links.isEmpty &&
      names.eraseDups.length == names.length && chainBindings lang m h.fn links &&
      fillSource lang (source.drop cut) == some (chainTokens lang m h.fn links)
    then before ++ (if lang == .java then [125] else [])
    else []

end AnyProof.Flow

namespace AnyProof.Flow

/- Every call passes the same slice, bounds and scalar. Each entry has
   its own precondition, including scalar constraints on an empty slice. -/
inductive ChainRun (lang : ArrayLang) (op : Adjust) (v : Int) (hi lo : Nat)
    (xs out : List Int) : List (List PairClause) → Prop where
  | leaf : Run (adjustStep lang op v hi) (lo,xs) out → ChainRun lang op v hi lo xs out []
  | call {cs rest} : callDomain cs xs lo hi v → ChainRun lang op v hi lo xs out rest →
      ChainRun lang op v hi lo xs out (cs :: rest)

theorem chainSteps (lang : ArrayLang) (op : Adjust) (v : Int) (hi lo : Nat)
    (xs out : List Int) (ds : List (List PairClause)) :
    ChainRun lang op v hi lo xs out ds ↔
      (∀ d ∈ ds, callDomain d xs lo hi v) ∧ Run (adjustStep lang op v hi) (lo,xs) out := by
  induction ds with
  | nil =>
    constructor
    · intro h
      cases h with
      | leaf run => exact ⟨by simp, run⟩
    · exact fun h => .leaf h.2
  | cons d ds ih =>
    constructor
    · intro h
      cases h with
      | call pre tail =>
        obtain ⟨more, run⟩ := ih.mp tail
        exact ⟨by simp only [List.forall_mem_cons]; exact ⟨pre,more⟩,run⟩
    · intro h
      exact .call (h.1 d (by simp)) (ih.mpr ⟨fun a ha => h.1 a (by simp [ha]), h.2⟩)

def chainMeaning (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (entry : List PairClause) (ds : List (List PairClause)) : Prop :=
  ∀ xs lo hi v, fillDomain m xs lo hi → hi ≤ storeCap lang → callDomain entry xs lo hi v →
    remainingSafe op v hi lo xs ∧ (∃ out, ChainRun lang op v hi lo xs out ds) ∧
    ∀ out, ChainRun lang op v hi lo xs out ds → changedOnly xs lo hi (fun _ => op.eval v) out

theorem chainSound (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (entry : List PairClause) (ds : List (List PairClause))
    (safe : pairMeaning lang m op entry)
    (scalars : ∀ v, operandInput entry v → ∀ d ∈ ds, operandInput d v)
    (cells : ∀ x v, pairInput entry x v → ∀ d ∈ ds, pairInput d x v) :
    chainMeaning lang m op entry ds := by
  intro xs lo hi v dom cap pre
  obtain ⟨fits,total⟩ := safe xs lo hi v pre.1.1 pre.2
  have valid : ∀ d ∈ ds, callDomain d xs lo hi v :=
    fun d hd => ⟨scalars v pre.1 d hd, fun j l u x r => cells x v (pre.2 j l u x r) d hd⟩
  have run := (total dom cap).1
  obtain ⟨out,exec⟩ := run.1
  exact ⟨fits, ⟨out,(chainSteps _ _ _ _ _ _ _ _).mpr ⟨valid,exec⟩⟩,
    fun y step => run.2 y ((chainSteps _ _ _ _ _ _ _ _).mp step).2⟩

end AnyProof.Flow
