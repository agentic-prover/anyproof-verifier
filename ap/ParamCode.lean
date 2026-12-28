/- An immutable parameter must be loaded with LOAD_FAST from an input slot. -/
namespace AffineVC

def readParamCode (minor arity : Nat) (globals : Words) (constants : List (Option Int))
    (words : LoopWords) : Option ParamLoop := do
  let (initial,limit,124,k) ← readLoopOperands minor arity globals constants words | none
  guard (k < arity)
  return ⟨initial,limit,← [Expr.x,Expr.y,Expr.z][k]?⟩

end AffineVC
