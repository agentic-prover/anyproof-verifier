namespace AffineVC

def linkedReturn (path name helper entry source text : WordBytes) (rules requirements : Words) : Prop :=
  [asciiWord "No exceptions for valid inputs",asciiWord "None for valid inputs"].contains text = true ∧
  ∃ ids params p, readLinked path name helper entry source = some (ids,params,p) ∧
    (∃ x y z, textRequires false ids rules x y z) ∧
    ∀ x y z, textRequires false ids rules x y z → ∃ r,
      callExec false x y z p (textRequires false params requirements) (fun v => v = r)

theorem linkedReturns {path name helper entry source text equation : WordBytes} {rules requirements : Words}
    (wording : [asciiWord "No exceptions for valid inputs",asciiWord "None for valid inputs"].contains text = true)
    (valid : linkedContract path name helper entry source equation rules requirements) :
    linkedReturn path name helper entry source text rules requirements := by
  obtain ⟨ids,params,p,read,feasible,exec⟩ := valid
  refine ⟨wording,ids,params,p,read,feasible,?_⟩
  intro x y z h
  obtain ⟨a,b,c,ok,safe,_⟩ := exec x y z h
  exact ⟨_,a,b,c,ok,safe,rfl⟩

end AffineVC
