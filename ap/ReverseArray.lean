namespace AnyProof.Flow

/- Enter with the number of unread elements. Only a nonzero counter has
   a predecessor. The load uses that predecessor, never the old counter. -/
def reverseStep {Event : Type} :
    Step (Nat × Int × List Int × List Event) (Int × List Int × List Event)
  | (0,a,xs,log) => some (.inr (a,xs,log))
  | (i+1,a,xs,log) => do
    let x ← xs[i]?
    let b ← checkedAdd64 a x
    return .inl (i,b,xs,log)

def reverseInv {Event : Type} (xs : List Int) (events : List Event)
    (s : Nat × Int × List Int × List Event) : Prop :=
  let done := (xs.length : Int) - s.1
  s.2.2 = (xs,events) ∧ s.1 ≤ xs.length ∧
    (xs.take s.1).foldl (· + ·) 0 + s.2.1 = xs.sum ∧
    -2147483648 * done ≤ s.2.1 ∧ s.2.1 ≤ 2147483647 * done

def reverseContract (lang : ArrayLang) : Prop :=
  ∀ (xs : List Int), (∀ x ∈ xs, fits32 x) → xs.length ≤ arrayCap lang →
    ∀ (Event : Type) (events : List Event),
      Total reverseStep (xs.length,0,xs,events)
        (fun r => r.1 = xs.sum ∧ (xs.length = 0 → r.1 = 0) ∧ r.2 = (xs,events))

theorem reverseSound (lang : ArrayLang) : reverseContract lang := by
  intro xs valid fits Event events
  have limit : xs.length ≤ 4294967295 := by
    unfold arrayCap at fits
    split at fits <;> omega
  apply invariantSound (inv := reverseInv xs events) (rank := Prod.fst)
  · rintro ⟨n,a,ys,log⟩ inv
    simp only [reverseInv, Prod.mk.injEq] at inv
    obtain ⟨⟨rfl,rfl⟩,bound,eq,lo,hi⟩ := inv
    cases n with
    | zero =>
      simp at eq
      simp [reverseStep, eq]
      intro empty
      simp [empty]
    | succ i =>
      have h : i < ys.length := bound
      have range := valid ys[i] (List.getElem_mem h)
      unfold fits32 at range
      have add : checkedAdd64 a ys[i] = some (a + ys[i]) := by
        unfold checkedAdd64
        rw [if_pos (by omega)]
      rw [List.take_succ_eq_append_getElem h, List.foldl_append] at eq
      simp only [List.foldl_cons, List.foldl_nil] at eq
      simp only [reverseStep, List.getElem?_eq_getElem h, Option.bind_some,
                 Option.bind_eq_bind, add, pure, reverseInv]
      exact ⟨⟨trivial, by omega, by omega, by omega, by omega⟩, by omega⟩
  · simp [reverseInv, sumFold]

/- Closed source grammar. Adjacent decrement tokens are checked against
   the original bytes because arrayTokens separates minus characters. -/
def reverseGrammar (lang : ArrayLang) (v : ArrayNames) (exported post assign : Bool) :
    List Bytes :=
  let w := ascii
  let i := v.item
  let a := v.acc
  let xs := v.xs
  let update := [a] ++ (if assign then [w "=",a,w "+"] else [w "+="]) ++ [xs,w "[",i,w "]"]
  if lang == .rust then
    (if exported then [w "pub"] else []) ++
      [w "fn",v.fn,w "(",xs,w ":",w "&",w "[",w "i32",w "]",w ")",w "->",w "i64",w "{",
       w "let",w "mut",a,w ":",w "i64",w "=",w "0",w ";",w "let",w "mut",i,w "=",xs,
       w ".",w "len",w "(",w ")",w ";",w "while",i,w ">",w "0",w "{",i,w "-=",w "1",w ";"] ++
       update ++ [w "as",w "i64",w ";",w "}",a,w "}"]
  else
    let java := lang == .java
    let wide := if java then [w "long"] else [w "long",w "long"]
    let head := if java then
        [w "class",v.owner,w "{"] ++ (if exported then [w "public"] else []) ++
        [w "static",w "long",v.fn,w "(",w "int",w "[",w "]",xs,w ")",w "{"]
      else (if exported then [w "static"] else []) ++ wide ++
        [v.fn,w "(",w "const",w "int",w "*",xs,w ",",w "int",v.count,w ")",w "{"]
    head ++ wide ++ [a,w "=",w "0",w ";",w "int",i,w "="] ++
      (if java then [xs,w ".",w "length"] else [v.count]) ++
      [w ";",w "while",w "(",i,w ">",w "0",w ")",w "{"] ++
      (if post then [i,w "-",w "-"] else [w "-",w "-",i]) ++ [w ";"] ++
      update ++ [w ";",w "}",w "return",a,w ";",w "}"] ++ (if java then [w "}"] else [])

def acceptsReverse (post assign : Bool) (source symbol claim : Bytes) (rules : List Bytes)
    (lang : ArrayLang) (v : ArrayNames) (exported : Bool) : Bool :=
  arrayBindings lang v && (lang != .rust || !post) &&
    (source.zip source.tail).any (fun p => p == (45, if lang == .rust then 61 else 45)) &&
    symbol == (if lang == .java then v.owner ++ [46] ++ v.fn else v.fn) &&
    arrayTokens (source.length+1) source == some (reverseGrammar lang v exported post assign) &&
    (rules == arrayRules lang v || (lang == .java && rules == [v.xs ++ ascii " is not null"])) &&
    (claim == arrayResult lang v || claim == ascii "No side effects" ||
      claim == ascii "No exceptions for valid inputs" ||
      (lang == .java && claim == ascii "len(" ++ v.xs ++ ascii ") == 0 implies result == 0"))

end AnyProof.Flow
