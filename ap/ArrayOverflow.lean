/- A counterexample is separate from the successful widening theorem.
   Check the narrow declaration itself, including the return conversion. -/
namespace AnyProof.Flow

def narrowGrammar (lang : ArrayLang) (v : ArrayNames) (modifier : Bool) : List Bytes :=
  let w := ascii
  let a := v.acc
  let i := v.item
  let xs := v.xs
  let n := v.count
  let finish := [w "}",w "return",a,w ";",w "}"]
  match lang with
  | .java =>
    [w "class",v.owner,w "{"] ++ (if modifier then [w "public"] else []) ++
    [w "static",w "long",v.fn,w "(",w "int",w "[",w "]",xs,w ")",w "{",
     w "int",a,w "=",w "0",w ";",w "for",w "(",w "int",i,w ":",xs,w ")",w "{",
     a,w "+=",i,w ";"] ++ finish ++ [w "}"]
  | .rust =>
    (if modifier then [w "pub"] else []) ++
    [w "fn",v.fn,w "(",xs,w ":",w "&",w "[",w "i32",w "]",w ")",w "->",w "i64",w "{",
     w "let",w "mut",a,w ":",w "i32",w "=",w "0",w ";",w "for",w "&",i,w "in",xs,w "{",
     a,w "+=",i,w ";",w "}",a,w "as",w "i64",w "}"]
  | .c | .cpp =>
    (if modifier then [w "static"] else []) ++
    [w "long",w "long",v.fn,w "(",w "const",w "int",w "*",xs,w ",",w "int",n,w ")",w "{",
     w "int",a,w "=",w "0",w ";",w "for",w "(",w "int",i,w "=",w "0",w ";",
     i,w "<",n,w ";",w "++",i,w ")",w "{",a,w "+=",xs,w "[",i,w "]",w ";"] ++ finish

def narrowSource (source symbol claim : Bytes) (rules : List Bytes)
    (lang : ArrayLang) (v : ArrayNames) (modifier : Bool) : Bool :=
  arrayBindings lang v &&
    symbol == (if lang == .java then v.owner ++ [46] ++ v.fn else v.fn) &&
    arrayTokens (source.length+1) source == some (narrowGrammar lang v modifier) &&
    (rules == arrayRules lang v || (lang == .java && rules == [v.xs ++ ascii " is not null"])) &&
    claim == arrayResult lang v

inductive OverflowMode where
  | undefined | panic | wrap
  deriving DecidableEq

inductive NarrowOutcome where
  | value (n : Int) | undefined | panic
  deriving DecidableEq

def narrowAdd (mode : OverflowMode) (a x : Int) : NarrowOutcome :=
  let z := a+x
  if -2147483648 ≤ z ∧ z ≤ 2147483647 then .value z
  else match mode with
    | .undefined => .undefined
    | .panic => .panic
    | .wrap => .value ((z + 2147483648) % 4294967296 - 2147483648)

def narrowRun (mode : OverflowMode) : List Int → Int → NarrowOutcome
  | [], a => .value a
  | x::xs, a => match narrowAdd mode a x with
    | .value b => narrowRun mode xs b
    | fault => fault

def narrowWitness (lang : ArrayLang) (xs : List Int) : Prop :=
  xs.length ≤ arrayCap lang ∧ (∀ x ∈ xs, fits32 x) ∧ xs.sum = 2147483648 ∧
  match lang with
  | .java => narrowRun .wrap xs 0 = .value (-2147483648)
  | .rust => narrowRun .panic xs 0 = .panic ∧ narrowRun .wrap xs 0 = .value (-2147483648)
  | .c | .cpp => narrowRun .undefined xs 0 = .undefined

theorem narrowFault (lang : ArrayLang) : narrowWitness lang [2147483647,1] := by
  cases lang <;> simp [narrowWitness, arrayCap, fits32, narrowRun, narrowAdd] <;> decide

end AnyProof.Flow
