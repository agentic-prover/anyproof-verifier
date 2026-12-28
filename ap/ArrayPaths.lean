namespace AnyProof.Flow

/- Each edge stores the declaration, visibility and the actual callee.
   A target must already be in scope. Distinct names rule out overloads. -/
abbrev ArrayEdge := FillNames × Bool × Bytes

def pathBindings (lang : ArrayLang) (m : FillMode) (seen : List Bytes) :
    List ArrayEdge → Bool
  | [] => true
  | (c,vis,target)::rest =>
    seen.contains target && !seen.contains c.fn &&
    chainBindings lang m target [(c,vis)] && pathBindings lang m (c.fn::seen) rest

def pathTokens (lang : ArrayLang) (m : FillMode) : List ArrayEdge → List Bytes
  | [] => []
  | (c,vis,target)::rest =>
    let head := forwardingTokens lang m { c with fn := target } c.fn vis
    (if lang == .java && !rest.isEmpty then head.dropLast else head) ++ pathTokens lang m rest

/- The selected chain is listed from the base update out to the entry.
   Compare actual parameter roles as well as function names. -/
def pathMatches (m : FillMode) (edges : List ArrayEdge) (prev : Bytes) :
    List FillNames → Bool
  | [] => true
  | c::rest =>
    (edges.any fun edge =>
      edge.2.2 == prev && edge.1.fn == c.fn && edge.1.buf == c.buf &&
      fillArgs m edge.1 == fillArgs m c) && pathMatches m edges c.fn rest

def pathBody (lang : ArrayLang) (m : FillMode) (h : FillNames)
    (edges : List ArrayEdge) (path : List FillNames) (suffix : Nat) (source : Bytes) : Bytes :=
  let cut := source.length - suffix
  let before := source.take cut
  if before.getLast? == some 125 && !source.contains 47 && !edges.isEmpty &&
      pathBindings lang m [h.fn] edges && pathMatches m edges h.fn path &&
      fillSource lang (source.drop cut) == some (pathTokens lang m edges)
    then before ++ (if lang == .java then [125] else [])
    else []

end AnyProof.Flow
