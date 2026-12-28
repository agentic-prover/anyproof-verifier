/- An independent reader for closed native array sums. The input list
   denotes exactly the readable prefix in C and C++, the entire non-null
   Java array, or an immutable Rust slice. No preprocessing or escapes. -/
namespace AnyProof.Flow

inductive ArrayLang where
  | c | cpp | java | rust
  deriving BEq

def arrayTokens : Nat → Bytes → Option (List Bytes)
  | 0, _ => none
  | _+1, [] => some []
  | fuel+1, b::rest => do
    if [9,10,13,32].contains b then arrayTokens fuel rest
    else if letter b || (48 ≤ b && b ≤ 57) then
      let word := (b::rest).takeWhile (fun c => letter c || (48 ≤ c && c ≤ 57))
      return word :: (← arrayTokens fuel ((b::rest).drop word.length))
    else
      let pair := (b::rest).take 2
      if [[43,43],[43,61],[42,61],[45,61],[45,62]].contains pair then
        return pair :: (← arrayTokens fuel (rest.drop 1))
      else return [b] :: (← arrayTokens fuel rest)

structure ArrayNames where
  owner : Bytes
  fn : Bytes
  xs : Bytes
  count : Bytes
  acc : Bytes
  item : Bytes

def arrayGrammar (lang : ArrayLang) (v : ArrayNames) (exported : Bool) : List Bytes :=
  let w := ascii
  let a := v.acc
  let i := v.item
  let xs := v.xs
  let n := v.count
  let finish := [w "}",w "return",a,w ";",w "}"]
  match lang with
  | .java =>
    [w "class",v.owner,w "{"] ++ (if exported then [w "public"] else []) ++
    [w "static",w "long",v.fn,w "(",w "int",w "[",w "]",xs,w ")",w "{",
     w "long",a,w "=",w "0",w ";",w "for",w "(",w "int",i,w ":",xs,w ")",w "{",
     a,w "+=",i,w ";"] ++ finish ++ [w "}"]
  | .rust =>
    (if exported then [w "pub"] else []) ++
    [w "fn",v.fn,w "(",xs,w ":",w "&",w "[",w "i32",w "]",w ")",w "->",w "i64",w "{",
     w "let",w "mut",a,w ":",w "i64",w "=",w "0",w ";",w "for",w "&",i,w "in",xs,w "{",
     a,w "+=",i,w "as",w "i64",w ";",w "}",a,w "}"]
  | .c | .cpp =>
    (if exported then [w "static"] else []) ++
    [w "long",w "long",v.fn,w "(",w "const",w "int",w "*",xs,w ",",w "int",n,w ")",w "{",
     w "long",w "long",a,w "=",w "0",w ";",w "for",w "(",w "int",i,w "=",w "0",w ";",
     i,w "<",n,w ";",w "++",i,w ")",w "{",a,w "+=",xs,w "[",i,w "]",w ";"] ++ finish

def arrayRules (lang : ArrayLang) (v : ArrayNames) : List Bytes :=
  match lang with
  | .java => [v.xs ++ ascii " != null"]
  | .rust => [ascii "len(" ++ v.xs ++ ascii ") <= 4294967295"]
  | .c | .cpp => [ascii "0 <= " ++ v.count,
      ascii "readable(" ++ v.xs ++ ascii ", " ++ v.count ++ ascii ")"]

def arrayResult (lang : ArrayLang) (v : ArrayNames) : Bytes :=
  ascii "result == sum(" ++ v.xs ++
  (if lang == .c || lang == .cpp then ascii ", " ++ v.count else []) ++ ascii ")"

def arrayCap (lang : ArrayLang) : Nat :=
  if lang == .rust then 4294967295 else 2147483647

def arrayBindings (lang : ArrayLang) (v : ArrayNames) : Bool :=
  let dialect := match lang with
    | .c => AffineVC.Dialect.c
    | .cpp => .cpp
    | .rust => .rust
    | .java => .java
  let locals := [v.xs,v.acc,v.item] ++ (if lang == .cpp || lang == .c then [v.count] else [])
  AffineVC.functionAllowed dialect v.fn && locals.all (AffineVC.bindingAllowed dialect) &&
    (lang != .java || AffineVC.bindingAllowed dialect v.owner) &&
    locals.eraseDups.length == locals.length &&
    !([v.xs,v.count].any (fun n => [ascii "result",ascii "sum",ascii "len",ascii "readable"].contains n))

def acceptsArray (source symbol claim : Bytes) (rules : List Bytes)
    (lang : ArrayLang) (v : ArrayNames) (exported : Bool) : Bool :=
  arrayBindings lang v &&
    symbol == (if lang == .java then v.owner ++ [46] ++ v.fn else v.fn) &&
    arrayTokens (source.length+1) source == some (arrayGrammar lang v exported) &&
    (rules == arrayRules lang v || (lang == .java && rules == [v.xs ++ ascii " is not null"])) &&
    (claim == arrayResult lang v || claim == ascii "No side effects" ||
     claim == ascii "No exceptions for valid inputs" ||
     (lang == .java && claim == ascii "len(" ++ v.xs ++ ascii ") == 0 implies result == 0"))

/- A source iteration has distinct condition, load, add and advance phases.
   The C pointer domain is represented by the readable prefix alone. -/
inductive NativePC where
  | test (i : Nat) (a : Int)
  | load (i : Nat) (a : Int)
  | add (i : Nat) (a x : Int)
  | advance (i : Nat) (a : Int)

def sourceStep (xs : List Int) (cap : Nat) : Step NativePC Int
  | .test i a => if i < xs.length then some (.inl (.load i a)) else some (.inr a)
  | .load i a => do return .inl (.add i a (← xs[i]?))
  | .add i a x => do return .inl (.advance i (← checkedAdd64 a x))
  | .advance i a => if i < cap then some (.inl (.test (i+1) a)) else none

theorem liftFold (xs : List Int) (cap : Nat) {s : Nat × Int} {r : Int}
    (run : Run (boundedStep xs cap) s r) :
    Run (sourceStep xs cap) (.test s.1 s.2) r := by
  induction run with
  | @exit s r stop =>
    by_cases h : s.1 < xs.length
    · cases add : checkedAdd64 s.2 xs[s.1] <;> by_cases ok : s.1 + 1 ≤ cap <;>
        simp [boundedStep, h, add, guard, ok, failure] at stop
    · exact .exit (by simpa [sourceStep, boundedStep, h] using stop)
  | @more s t r step _ ih =>
    by_cases h : s.1 < xs.length
    · cases add : checkedAdd64 s.2 xs[s.1] with
      | none =>
        simp [boundedStep, h, add] at step
      | some a =>
        by_cases ok : s.1 + 1 ≤ cap
        · simp [boundedStep, h, add, guard, ok] at step
          subst t
          apply Run.more (t := .load s.1 s.2) (by simp [sourceStep, h])
          apply Run.more (t := .add s.1 s.2 xs[s.1]) (by simp [sourceStep, List.getElem?_eq_getElem h])
          apply Run.more (t := .advance s.1 a) (by simp [sourceStep, add])
          exact .more (by simp [sourceStep, show s.1 < cap from ok]) ih
        · simp [boundedStep, h, guard, ok, failure] at step
    · simp [boundedStep, h] at step

theorem nativeUnique {State Result : Type} {step : Step State Result} {s : State} {a b : Result}
    (first : Run step s a) (second : Run step s b) : a = b := by
  induction first with
  | exit done =>
    cases second with
    | exit other => rw [done] at other; exact Sum.inr.inj (Option.some.inj other)
    | more other _ => rw [done] at other; cases other
  | more move _ ih =>
    cases second with
    | exit other => rw [move] at other; cases other
    | more other tail =>
      rw [move] at other
      cases Sum.inl.inj (Option.some.inj other)
      exact ih tail

def arrayMeaning (lang : ArrayLang) : Prop :=
  ∀ xs : List Int, (∀ x ∈ xs, fits32 x) → xs.length ≤ arrayCap lang →
    Total (sourceStep xs (arrayCap lang)) (.test 0 0) (fun r => r = xs.sum)

theorem arraySound (lang : ArrayLang) : arrayMeaning lang := by
  intro xs valid fits
  have limit : xs.length ≤ 4294967295 := by
    unfold arrayCap at fits
    split at fits <;> omega
  have fold := machineFold xs _ valid limit fits
  obtain ⟨r,run⟩ := fold.1
  have source := liftFold xs _ run
  exact ⟨⟨r,source⟩,fun _ other => (nativeUnique other source).trans (fold.2 r run)⟩

end AnyProof.Flow
