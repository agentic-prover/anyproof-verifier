namespace AnyProof.Flow

/- CPython 3.12, optimize=0. Each decoder consumes a complete straight-line
   block, including inline caches. A failed decode has no execution rule. -/
inductive CallConstant where
  | nil
  | scalar (n : Int)
  | packed (xs : List Int)

def callScalar (pool : List CallConstant) (i : Nat) : Option Int := do
  let some (.scalar x) := pool[i]? | none
  return x

def callList (pool : List CallConstant) : Units → Option (List Int × Units)
  | (103,0)::(100,i)::(162,1)::rest => do
    let some (.packed xs) := pool[i]? | none
    return (xs,rest)
  | (103,0)::rest => some ([],rest)
  | (100,i)::(103,1)::rest => do
    return ([← callScalar pool i],rest)
  | (100,i)::(100,j)::(103,2)::rest => do
    return ([← callScalar pool i,← callScalar pool j],rest)
  | _ => none

def callScalars (pool : List CallConstant) : Units → Option (List Int × Units)
  | (100,i)::(171,2)::rest => do
    return ([← callScalar pool i],rest)
  | (100,i)::(100,j)::(171,3)::rest => do
    return ([← callScalar pool i,← callScalar pool j],rest)
  | (100,i)::(100,j)::(100,k)::(171,4)::rest => do
    return ([← callScalar pool i,← callScalar pool j,← callScalar pool k],rest)
  | _ => none

structure UpdateSite where
  initial : List Int
  args : List Int
  assertion : Option (List Int)
  deriving DecidableEq

def decodeUpdate (pool : List CallConstant) (code : Units) : Option UpdateSite := do
  let .nil :: _ := pool | none
  let (151,0)::start := code | none
  let (xs,rest) ← callList pool start
  -- STORE_FAST 0, LOAD_GLOBAL 0 with NULL, LOAD_FAST 0
  let (125,0)::(116,1)::(0,0)::(0,0)::(0,0)::(0,0)::(124,0)::args := rest | none
  let (values,tail) ← callScalars pool args
  let (0,0)::(0,0)::(0,0)::(1,0)::finish := tail | none
  match finish with
  | [(121,0)] => return ⟨xs,values,none⟩
  | (124,0)::rhs =>
    let (ys,endCode) ← callList pool rhs
    -- COMPARE_OP ==, POP_JUMP_IF_TRUE +2, LOAD_ASSERTION_ERROR, RAISE_VARARGS 1
    let [(107,40),(0,0),(115,2),(74,0),(130,1),(121,0)] := endCode | none
    return ⟨xs,values,some ys⟩
  | _ => none

def updateBindings (modName helper alias caller slot : Bytes) (names globals locals : List Bytes)
    (moduleCode : Units) : Bool :=
  match moduleCode with
  | [(151,0),(100,0),(100,1),(108,i),(109,j),(90,k),(1,0),(100,2),(132,0),(90,n),(121,3)] =>
    names[i]? == some modName && names[j]? == some helper && names[k]? == some alias &&
    names[n]? == some caller && alias != caller && globals == [alias] && locals == [slot]
  | _ => false

def updateLink (raw path modName helper alias caller slot : Bytes) (named : Bool)
    (gap : Nat) (m : FillMode) (xs : List Int) (lo hi v : Int) (expected : Option (List Int))
    (names globals locals : List Bytes) (moduleCode : Units) (decoded : Option UpdateSite) : Prop :=
  (updateCaller raw path modName helper alias caller slot named gap m xs lo hi v expected = true ∧
    updateBindings modName helper alias caller slot names globals locals moduleCode = true) ∧
  decoded = some ⟨xs,updateArgs m lo hi v,expected⟩

def assertionPasses (expected : Option (List Int)) (out : List Int) : Bool :=
  match expected with
  | none => true
  | some ys => out == ys

/- A list is allocated once, passed by reference, and read back from slot 0.
   The linked helper relation gives its contents at normal return. -/
def callerRun (decoded : Option UpdateSite) (input args : List Int)
    (helper : List Int → Prop) (out : List Int) (normal : Bool) : Prop :=
  ∃ site, decoded = some site ∧ site.initial = input ∧ site.args = args ∧
    helper out ∧ assertionPasses site.assertion out = normal

theorem callerExact (decoded : Option UpdateSite) (xs args : List Int)
    (expected : Option (List Int)) (helper : List Int → Prop) (ys : List Int) (pass : Bool)
    (bind : decoded = some ⟨xs,args,expected⟩)
    (total : (∃ out, helper out) ∧ ∀ out, helper out → out = ys)
    (cmp : assertionPasses expected ys = pass) :
    ∀ out normal, callerRun decoded xs args helper out normal ↔ out = ys ∧ normal = pass := by
  intro out normal
  subst decoded
  obtain ⟨⟨actual,h⟩,unique⟩ := total
  have a := unique actual h
  subst actual
  constructor
  · rintro ⟨site,eq,_,_,run,verdict⟩
    cases eq
    have e := unique out run
    subst out
    exact ⟨rfl,verdict.symm.trans cmp⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,rfl,rfl,rfl,h,cmp⟩

end AnyProof.Flow
