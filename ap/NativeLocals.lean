
/- Straight-line native subset. Retain every initializer, including dead
   assignments, so the final theorem must account for their evaluation. -/
namespace AffineVC

def nativeStatements (lang : Dialect) (ids : Words) :
    Nat → LocalEnv → Words → Option (List Expr × Expr)
  | 0, _, _ => none
  | fuel+1, env, ts => do
    let kw::rest := ts | none
    if kw == asciiWord (if lang == .rust then "let" else "int") then
      let id::rhs := rest | none
      guard (bindingAllowed lang id && !ids.contains id && !env.any (fun p => p.1 == id))
      guard (id != asciiWord "result" && (lang != .rust || id != asciiWord "_"))
      let rhs ← match rhs with
        | [58]::ty::tail => do
          guard (lang == .rust && ty == asciiWord "i32")
          pure tail
        | other => some other
      let [61]::body := rhs | none
      let (e, [59]::tail) ← chain (chain (localAtom ids env (body.length+1)) [42]) [43,45] body | none
      nativeStatements lang ids fuel ((id,e)::env) tail
    else
      guard (!env.isEmpty)
      let explicit := kw == asciiWord "return"
      guard (lang == .rust || explicit)
      let body := if explicit then rest else ts
      let (result, tail) ← chain (chain (localAtom ids env (body.length+1)) [42]) [43,45] body
      match lang with
      | .java => guard (tail == [[59],[125],[125]])
      | .rust => guard (tail == [[125]] || (explicit && tail == [[59],[125]]))
      | _ => guard (tail == [[59],[125]])
      return (env.reverse.map Prod.snd, result)

def readNativeLocals (lang : Dialect) (owner name raw : WordBytes) :
    Option (Words × List Expr × Expr) := do
  guard (lang != .python && nativeLex raw)
  let ts ← scanDeclaration (raw.length+1) raw
  let args ← afterName lang owner name ts
  let (ids, tail) ← readBinders lang 7 args
  guard (!ids.isEmpty && ids.length <= 3 && ids.eraseDups == ids)
  let body ← match lang with
    | .rust => do
      let [45]::[62]::ty::[123]::rest := tail | none
      guard (ty == asciiWord "i32")
      pure rest
    | _ => do
      let [123]::rest := tail | none
      pure rest
  return (ids, ← nativeStatements lang ids 9 [] body)

def safeSteps (x y z : Int) : List Expr → Prop
  | [] => True
  | e::es => safe x y z e ∧ safeSteps x y z es

theorem checkedSteps (x y z : Int) (es : List Expr) (h : safeSteps x y z es) :
    ∀ e ∈ es, safe x y z e ∧ machineResult x y z e = value x y z e := by
  induction es with
  | nil => simp
  | cons head rest ih =>
    change safe x y z head ∧ safeSteps x y z rest at h
    intro e member
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨h.1, machineAgreement x y z _ h.1⟩
    · exact ih h.2 e tail

end AffineVC
