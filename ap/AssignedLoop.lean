/- Read a local assignment a = a + k from the original source tokens.
   assignmentTokens checks destination equality. loopBody checks the complete
   loop, including that the destination is the initialized accumulator. -/
namespace AffineVC

def assignedBody (lang : Dialect) (owner name raw : WordBytes) :
    Option (Words × WordBytes × Expr × Expr × WordBytes) := do
  let ts ← if lang == .python then loopLines raw else loopTokens (raw.length+1) raw
  let args ← afterName lang owner name ts
  let (ids,tail) ← readBinders lang 3 args
  guard (!ids.isEmpty && ids.length <= 3 && ids.eraseDups == ids)
  let body ← assignmentTokens tail
  let (acc,i,start,limit,step) ← loopBody lang ids body
  guard (bindingAllowed lang acc && (bindingAllowed lang i || (lang == .rust && i == [95])))
  guard (acc != i && !ids.contains i && !ids.contains acc)
  guard (lang != .python || !(name::acc::i::ids).contains (asciiWord "range"))
  guard (lang != .rust || !(acc::ids).contains [95])
  return (ids,i,start,limit,step)

end AffineVC
