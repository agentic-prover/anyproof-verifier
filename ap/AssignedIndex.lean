namespace AffineVC

def readAssignedIndex (lang : Dialect) (owner name raw : WordBytes) :
    Option (Words × IndexLoop) := do
  let (ids,i,start,limit,step) ← assignedBody lang owner name raw
  guard (i == step && bindingAllowed lang i)
  return (ids,⟨start,limit⟩)

end AffineVC
