/- The import and both definitions are parsed independently of the combined
   program proposed by the host. Import machinery is outside this model. -/
namespace AffineVC

/- Only an entire standalone ASCII string, with no escapes, inner quotes
   or suffix, can be removed. Preserve each newline and all other bytes. -/
def linkedDoc (line : WordBytes) : Bool :=
  let quote := [34,34,34]
  line.length >= 6 && line.take 3 == quote && line.drop (line.length - 3) == quote &&
    ((line.drop 3).take (line.length - 6)).all (fun b => 32 <= b && b < 127 && b != 34 && b != 92)

def linkedLines : Nat → Bool → Bool → WordBytes → Option WordBytes
  | 0, _, _, _ => none
  | _+1, _, _, [] => some []
  | fuel+1, first, afterDef, raw => do
    let line := raw.takeWhile (· != 10)
    let rest := raw.drop line.length
    let doc := (first && linkedDoc line) ||
      (afterDef && line.take 4 == [32,32,32,32] && linkedDoc (line.drop 4))
    let header := line.take 4 == asciiWord "def " && line.getLast? == some 58
    let more ← linkedLines fuel false header (rest.drop 1)
    return (if doc then [] else line) ++ rest.take 1 ++ more

def readLinked (path name helper entry source : WordBytes) : Option (Words × Words × DirectCall) := do
  guard (name != helper && !entry.contains 9 && !source.contains 9 &&
         !entry.contains 13 && !source.contains 13)
  let entry ← linkedLines 12 true false entry
  let source ← linkedLines 12 true false source
  let [10]::fr::modName::im::remote::rest ← callLines 12 entry | none
  guard (fr == asciiWord "from" && im == asciiWord "import" && validName modName &&
         path == modName ++ asciiWord ".py" && remote == helper)
  let (aliasName,caller) ← if rest.head? == some (asciiWord "as") then do
    let _::a::tail := rest | none
    guard (validName a)
    pure (a,tail)
  else pure (helper,rest)
  let (params, rhs) ← callHeader .python [] helper false (← callLines 12 source)
  let (body,[]) ← branchTerm params rhs | none
  let (ids, target::[40]::args) ← callHeader .python [] name true caller | none
  guard (target == aliasName && !ids.contains target && target != name)
  let (p,[]) ← callArguments ids params.length body args | none
  return (ids,params,p)

def linkedContract (path name helper entry source claim : WordBytes) (rules helperRules : Words) : Prop :=
  ∃ ids params p, readLinked path name helper entry source = some (ids,params,p) ∧
    (∃ x y z, textRequires false ids rules x y z) ∧
    ∀ x y z, textRequires false ids rules x y z →
      callExec false x y z p (textRequires false params helperRules) (branchPost ids claim x y z)

theorem linkedSound {path name helper entry source joined claim : WordBytes}
    {rules helperRules ids params : Words} {p : DirectCall}
    (separate : readLinked path name helper entry source = some (ids,params,p))
    (together : readCall .python [] name helper joined = some (ids,params,p))
    (valid : callContract .python [] name helper joined claim rules helperRules) :
    linkedContract path name helper entry source claim rules helperRules := by
  obtain ⟨xs,ys,q,h,feasible,run⟩ := valid
  rw [together] at h
  cases Option.some.inj h
  exact ⟨ids,params,p,separate,feasible,run⟩

end AffineVC
