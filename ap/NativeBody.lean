
/- Parse the complete declaration without a host-selected expression span.
   Reject adjacent update operators before whitespace is discarded. -/
namespace AffineVC

def nativeLex : WordBytes → Bool
  | a::b::bs =>
    !(a == b && (a == 43 || a == 45)) &&
    (b != 62 || a == 45) && nativeLex (b::bs)
  | _ => true

def readNative (lang : Dialect) (owner name raw : WordBytes) : Option (Words × Expr) := do
  guard (lang != .python && nativeLex raw)
  let ts ← scanDeclaration (raw.length+1) raw
  let args ← afterName lang owner name ts
  let (ids, tail) ← readBinders lang 7 args
  guard (!ids.isEmpty && ids.length <= 3 && ids.eraseDups == ids)
  let ret := asciiWord "return"
  let body ← match lang with
    | .rust => do
      let [45]::[62]::ty::[123]::rest := tail | none
      guard (ty == asciiWord "i32")
      pure rest
    | _ => do
      let [123]::rest := tail | none
      pure rest
  let explicit := body.head? == some ret
  guard (lang == .rust || explicit)
  let tokens := if explicit then body.drop 1 else body
  let (e, rest) ← chain (chain (primary ids (tokens.length+1)) [42]) [43,45] tokens
  match lang with
  | .java => guard (rest == [[59],[125],[125]])
  | .rust => guard (rest == [[125]] || (explicit && rest == [[59],[125]]))
  | _ => guard (rest == [[59],[125]])
  return (ids, e)

end AffineVC
