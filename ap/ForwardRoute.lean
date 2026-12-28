namespace AffineVC

/- Each forwarding definition must pass exactly its own parameters, in order.
   The only operation between frames is a fixed named import. -/
def readForward (raw name path remote : WordBytes) : Option Words := do
  guard (!raw.contains 9 && !raw.contains 13)
  let src ← linkedLines 12 true false raw
  let [10]::fr::modName::im::target::rest ← callLines 12 src | none
  guard (fr == asciiWord "from" && im == asciiWord "import" && validName modName &&
         path == modName ++ asciiWord ".py" && target == remote)
  let (localName,caller) ← if rest.head? == some (asciiWord "as") then do
    let _::a::tail := rest | none
    guard (validName a)
    pure (a,tail)
  else pure (remote,rest)
  let (ids,fn::[40]::args) ← callHeader .python [] name true caller | none
  guard (fn == localName && fn != name && !ids.contains fn &&
         args == (ids.intersperse [44] ++ [[41]]))
  return ids

abbrev ForwardFrame := WordBytes × WordBytes × WordBytes × Words

def forwardRoute (ids rules : Words) (lastName : WordBytes) :
    WordBytes → List ForwardFrame → Prop
  | name, [] => name = lastName
  | name, (raw,path,remote,requiresText)::more =>
    readForward raw name path remote = some ids ∧
    (∀ x y z, textRequires false ids rules x y z → textRequires false ids requiresText x y z) ∧
    forwardRoute ids rules lastName remote more

def routedContract (first : WordBytes) (frames : List ForwardFrame)
    (path name helper entry source claim : WordBytes) (rules helperRules : Words) : Prop :=
  ∃ ids params p, forwardRoute ids rules name first frames ∧
    readLinked path name helper entry source = some (ids,params,p) ∧
    (∃ x y z, textRequires false ids rules x y z) ∧
    ∀ x y z, textRequires false ids rules x y z →
      callExec false x y z p (textRequires false params helperRules) (branchPost ids claim x y z)

theorem routedSound {first path name helper entry source claim : WordBytes}
    {frames : List ForwardFrame} {rules helperRules ids params : Words} {p : DirectCall}
    (route : forwardRoute ids rules name first frames)
    (decoded : readLinked path name helper entry source = some (ids,params,p))
    (valid : linkedContract path name helper entry source claim rules helperRules) :
    routedContract first frames path name helper entry source claim rules helperRules := by
  obtain ⟨xs,ys,q,h,feasible,run⟩ := valid
  rw [decoded] at h
  cases Option.some.inj h
  exact ⟨ids,params,p,route,decoded,feasible,run⟩

end AffineVC
