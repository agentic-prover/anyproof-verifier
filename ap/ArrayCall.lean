namespace AnyProof.Flow

/- One direct, positional call. There is no work before or after the call.
   A Java helper has one synthetic final class brace, checked below. -/
def forwardingTokens (lang : ArrayLang) (m : FillMode) (f : FillNames)
    (caller : Bytes) (exported : Bool) : List Bytes :=
  let w := ascii
  let args := fillArgs m f
  let head := if lang == .rust then
      (if exported then [w "pub"] else []) ++
      [w "fn",caller,w "(",f.buf,w ":",w "&",w "mut",w "[",w "i32",w "]"] ++
      args.dropLast.flatMap (fun n => [w ",",n,w ":",w "usize"]) ++
      [w ",",f.val,w ":",w "i32"]
    else
      (if lang == .java then
        (if exported then [w "public"] else []) ++ [w "static",w "void",caller,w "(",w "int",w "[",w "]",f.buf]
       else (if exported then [w "static"] else []) ++ [w "void",caller,w "(",w "int",w "*",f.buf]) ++
      args.flatMap (fun n => [w ",",w "int",n])
  head ++ [w ")",w "{",f.fn,w "(",f.buf] ++ args.flatMap (fun n => [w ",",n]) ++
    [w ")",w ";",w "}"] ++ (if lang == .java then [w "}"] else [])

def forwardAccept (lang : ArrayLang) (m : FillMode) (op : Adjust) (compound : Bool)
    (owner : Bytes) (f : FillNames) (style : StoreStyle) (before after : Bytes)
    (caller : Bytes) (exported : Bool) (raw symbol claim : Bytes) (domain : List Bytes) : Bool :=
  let dialect := match lang with
    | .c => AffineVC.Dialect.c
    | .cpp => .cpp
    | .java => .java
    | .rust => .rust
  let java := lang == .java
  let qualify := fun n => if java then owner ++ [46] ++ n else n
  raw == before ++ after && before.getLast? == some 125 && !raw.contains 47 &&
    caller != f.fn && AffineVC.functionAllowed dialect caller &&
    !((f.buf :: fillArgs m f).contains f.fn) &&
    symbol == qualify caller &&
    adjustAccept lang m op compound owner f style (before ++ (if java then [125] else []))
      (qualify f.fn) claim domain &&
    fillSource lang after == some (forwardingTokens lang m f caller exported)

-- Scalar requirements still apply when no array element is visited.
def operandOnly : PairClause → Bool
  | .single false _ => true
  | _ => false

def operandInput (cs : List PairClause) (v : Int) : Prop :=
  fits32 v ∧ ∀ c ∈ cs.filter operandOnly, c.holds 0 v

def callDomain (cs : List PairClause) (xs : List Int) (lo hi : Nat) (v : Int) : Prop :=
  operandInput cs v ∧ ∀ j, lo ≤ j → j < hi → ∀ x, xs[j]? = some x → pairInput cs x v

inductive ForwardRun (lang : ArrayLang) (op : Adjust) (v : Int) (hi lo : Nat)
    (xs out : List Int) : Prop where
  | call : Run (adjustStep lang op v hi) (lo,xs) out → ForwardRun lang op v hi lo xs out

def forwardingMeaning (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (caller helper : List PairClause) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int), fillDomain m xs lo hi → hi ≤ storeCap lang →
    callDomain caller xs lo hi v →
    callDomain helper xs lo hi v ∧ remainingSafe op v hi lo xs ∧
    (∃ out, ForwardRun lang op v hi lo xs out) ∧
    ∀ out, ForwardRun lang op v hi lo xs out → changedOnly xs lo hi (fun _ => op.eval v) out

theorem forwardSound (lang : ArrayLang) (m : FillMode) (op : Adjust)
    (caller helper : List PairClause) (safe : pairMeaning lang m op caller)
    (scalar : ∀ v, operandInput caller v → operandInput helper v)
    (cells : ∀ x v, pairInput caller x v → pairInput helper x v) :
    forwardingMeaning lang m op caller helper := by
  intro xs lo hi v dom cap pre
  obtain ⟨fits, total⟩ := safe xs lo hi v pre.1.1 pre.2
  have run := (total dom cap).1
  obtain ⟨out,exec⟩ := run.1
  refine ⟨⟨scalar v pre.1,fun j l h x r => cells x v (pre.2 j l h x r)⟩,fits,⟨out,.call exec⟩,?_⟩
  intro result step
  cases step with
  | call h => exact run.2 result h

end AnyProof.Flow
