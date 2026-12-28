namespace AffineVC

def readAssignedParam (lang : Dialect) (owner name raw : WordBytes) :
    Option (Words × ParamLoop) := do
  let (ids,_,start,limit,step) ← assignedBody lang owner name raw
  guard (ids.contains step)
  return (ids,⟨start,limit,← variableOrInt ids step⟩)

end AffineVC
