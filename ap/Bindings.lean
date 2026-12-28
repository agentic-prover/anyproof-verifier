
/- Recover the ordered integer binders from the declaration. For native
   definitions consume the whole token stream, including the return body.
   Python supplies the selected def header through its closing parenthesis. -/
namespace AffineVC
inductive Dialect where
  | c | cpp | java | rust | python
  deriving BEq

def asciiWord (s : String) : WordBytes := s.toList.map Char.toNat

def scanDeclaration : Nat → WordBytes → Option Words
  | 0, _ => none
  | _+1, [] => some []
  | n+1, b::bs => do
    if [9,10,12,13,32].contains b then scanDeclaration n bs
    else if letter b || digit b then
      let w := (b::bs).takeWhile (fun c => letter c || digit c)
      return w :: (← scanDeclaration n ((b::bs).drop w.length))
    else if [40,41,42,43,44,45,47,58,59,61,62,123,125].contains b then
      return [b] :: (← scanDeclaration n bs)
    else none

def validName (w : WordBytes) : Bool :=
  match w with
  | b::bs => letter b && bs.all (fun c => letter c || digit c)
  | [] => false

-- Conservative across editions. Rust prelude variants can be patterns
-- instead of fresh bindings, even when a syntax parser accepts the tokens.
def reservedNames : Dialect → List String
  | .python => []
  | .c =>
      ["_Alignas", "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic", "_Imaginary", "_Noreturn",
       "_Static_assert", "_Thread_local", "auto", "break", "case", "char", "const", "continue",
       "default", "do", "double", "else", "enum", "extern", "float", "for", "goto", "if", "inline",
       "int", "long", "register", "restrict", "return", "short", "signed", "sizeof", "static",
       "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while"]
  | .cpp =>
      ["alignas", "alignof", "and", "and_eq", "asm", "auto", "bitand", "bitor", "bool", "break", "case",
       "catch", "char", "char16_t", "char32_t", "class", "compl", "const", "const_cast",
       "constexpr", "continue", "decltype", "default", "delete", "do", "double", "dynamic_cast",
       "else", "enum", "explicit", "export", "extern", "false", "float", "for", "friend", "goto",
       "if", "inline", "int", "long", "mutable", "namespace", "new", "noexcept", "not", "not_eq",
       "nullptr", "operator", "or", "or_eq", "private", "protected", "public", "register",
       "reinterpret_cast", "return", "short", "signed", "sizeof", "static", "static_assert",
       "static_cast", "struct", "switch", "template", "this", "thread_local", "throw", "true",
       "try", "typedef", "typeid", "typename", "union", "unsigned", "using", "virtual", "void",
       "volatile", "wchar_t", "while", "xor", "xor_eq"]
  | .java =>
      ["_", "abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class", "const",
       "continue", "default", "do", "double", "else", "enum", "extends", "false", "final",
       "finally", "float", "for", "goto", "if", "implements", "import", "instanceof", "int",
       "interface", "long", "native", "new", "null", "package", "permits", "private", "protected",
       "public", "record", "return", "sealed", "short", "static", "strictfp", "super", "switch",
       "synchronized", "this", "throw", "throws", "transient", "true", "try", "var", "void",
       "volatile", "while", "yield"]
  | .rust =>
      ["Err", "None", "Ok", "Self", "Some", "_", "abstract", "as", "async", "await", "become", "box",
       "break", "const", "continue", "crate", "do", "dyn", "else", "enum", "extern", "false",
       "final", "fn", "for", "gen", "if", "impl", "in", "let", "loop", "macro", "match", "mod",
       "move", "mut", "override", "priv", "pub", "ref", "return", "self", "static", "struct",
       "super", "trait", "true", "try", "type", "typeof", "unsafe", "unsized", "use", "virtual",
       "where", "while", "yield"]

def bindingAllowed (lang : Dialect) (w : WordBytes) : Bool :=
  validName w && !(reservedNames lang).any (fun s => asciiWord s == w)

def functionAllowed (lang : Dialect) (w : WordBytes) : Bool :=
  bindingAllowed lang w && (lang == .python || lang == .java || w != asciiWord "main")

def optionalWord (allowed : Words) : Words → Words
  | w::ws => if allowed.contains w then ws else w::ws
  | [] => []

def afterName (lang : Dialect) (owner name : WordBytes) (ts : Words) : Option Words := do
  let ts ← match lang with
    | .java => do
      let t := optionalWord [asciiWord "final"] (optionalWord [asciiWord "public"] ts)
      let cls::id::[123]::rest := t | none
      guard (cls == asciiWord "class" && bindingAllowed lang id && (owner.isEmpty || owner == id))
      let access := [asciiWord "public", asciiWord "private", asciiWord "protected"]
      let st::ty::body := optionalWord access rest | none
      guard (st == asciiWord "static" && ty == asciiWord "int")
      pure body
    | .rust => do
      let kw::rest := optionalWord [asciiWord "pub"] ts | none
      guard (kw == asciiWord "fn")
      pure rest
    | .python => do
      let kw::rest := ts | none
      guard (kw == asciiWord "def")
      pure rest
    | _ => do
      let ty::rest := optionalWord [asciiWord "static"] ts | none
      guard (ty == asciiWord "int")
      pure rest
  let id::[40]::args := ts | none
  guard (id == name && functionAllowed lang id)
  return args

def binderName (lang : Dialect) (field : Words) : Option WordBytes := do
  match lang, field with
  | .rust, [id, [58], ty] =>
    guard (ty == asciiWord "i32" && bindingAllowed lang id)
    return id
  | .python, id::[58]::ty::tail =>
    guard (ty == asciiWord "int" && bindingAllowed lang id)
    match tail with
    | [] => return id
    | [[61], n] | [[61], [45], n] =>
      guard (!n.isEmpty && n.all digit)
      return id
    | _ => none
  | _, [ty, id] =>
    guard (lang != .rust && lang != .python && ty == asciiWord "int" && bindingAllowed lang id)
    return id
  | _, _ => none

def readBinders (lang : Dialect) : Nat → Words → Option (Words × Words)
  | 0, _ => none
  | n+1, ts => do
    let field := ts.takeWhile (fun w => w != [44] && w != [41])
    let sep::rest := ts.drop field.length | none
    if lang == .python && (field == [[47]] || field == [[42]]) then
      if sep == [41] then return ([],rest)
      else readBinders lang n rest
    else
      let id ← binderName lang field
      if sep == [41] then return ([id], rest)
      if lang == .python && rest.head? == some [41] then return ([id], rest.drop 1)
      let (ids, tail) ← readBinders lang n rest
      return (id::ids, tail)

def declarationNames (lang : Dialect) (owner name raw expr : WordBytes) : Option Words := do
  let ts ← scanDeclaration (raw.length+1) raw
  let args ← afterName lang owner name ts
  let (ids, tail) ← readBinders lang 7 args
  guard (!ids.isEmpty && ids.length <= 3 && ids.eraseDups == ids)
  let body ← tokenize (expr.length+1) expr
  let ret := asciiWord "return"
  match lang with
  | .python => guard tail.isEmpty
  | .rust =>
    let [45]::[62]::ty::[123]::rest := tail | none
    guard (ty == asciiWord "i32")
    guard (rest == body ++ [[125]] || rest == [ret] ++ body ++ [[59],[125]] ||
           rest == [ret] ++ body ++ [[125]])
  | .java => guard (tail == [[123],ret] ++ body ++ [[59],[125],[125]])
  | _ => guard (tail == [[123],ret] ++ body ++ [[59],[125]])
  return ids
end AffineVC
