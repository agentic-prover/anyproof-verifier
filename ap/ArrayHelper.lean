namespace AnyProof.Flow

/- Only project a complete first definition followed by a distinct local
   wrapper. The update reader checks the selected method through its last
   brace. Java also needs the closing class brace from the checked suffix. -/
def selectArrayHelper (lang : ArrayLang) (m : FillMode) (params : FillNames)
    (caller : Bytes) (exported : Bool) (suffix : Nat) (source : Bytes) : Bytes :=
  let cut := source.length - suffix
  let body := source.take cut
  let rest := source.drop cut
  if body.getLast? == some 125 && !source.contains 47 && params.fn != caller &&
      fillSource lang rest == some (forwardingTokens lang m params caller exported)
    then body ++ (if lang == .java then [125] else [])
    else []

end AnyProof.Flow
