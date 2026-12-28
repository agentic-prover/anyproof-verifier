/- One read per iteration, at the current index. For a while loop the
   increment must be after the read. For a for loop it is the update
   clause or the implicit advance of the exclusive Rust range. -/
namespace AnyProof.Flow

structure NativeTraversal where
  condition : Bool
  postIncrement : Bool
  assignment : Bool

def traversalGrammar (style : NativeTraversal) (narrow : Bool) (lang : ArrayLang)
    (v : ArrayNames) (exported : Bool) : List Bytes :=
  let w := ascii
  let a := v.acc
  let i := v.item
  let xs := v.xs
  let update := [a] ++ (if style.assignment then [w "=",a,w "+"] else [w "+="]) ++
    [xs,w "[",i,w "]"] ++ (if lang == .rust && !narrow then [w "as",w "i64"] else []) ++ [w ";"]
  if lang == .rust then
    let bound := [xs,w ".",w "len",w "(",w ")"]
    let body := if style.condition then
        [w "let",w "mut",i,w "=",w "0",w ";",w "while",i,w "<"] ++ bound ++
        [w "{"] ++ update ++ [i,w "+=",w "1",w ";"]
      else [w "for",i,w "in",w "0",w ".",w "."] ++ bound ++ [w "{"] ++ update
    (if exported then [w "pub"] else []) ++
      [w "fn",v.fn,w "(",xs,w ":",w "&",w "[",w "i32",w "]",w ")",w "->",w "i64",w "{",
       w "let",w "mut",a,w ":",if narrow then w "i32" else w "i64",w "=",w "0",w ";"] ++
      body ++ [w "}",a] ++ (if narrow then [w "as",w "i64"] else []) ++ [w "}"]
  else
    let java := lang == .java
    let wide := if java then [w "long"] else [w "long",w "long"]
    let head := if java then
        [w "class",v.owner,w "{"] ++ (if exported then [w "public"] else []) ++
        [w "static",w "long",v.fn,w "(",w "int",w "[",w "]",xs,w ")",w "{"]
      else (if exported then [w "static"] else []) ++ wide ++
        [v.fn,w "(",w "const",w "int",w "*",xs,w ",",w "int",v.count,w ")",w "{"]
    let init := [w "int",i,w "=",w "0",w ";"]
    let test := [i,w "<"] ++ (if java then [xs,w ".",w "length"] else [v.count])
    let inc := if style.postIncrement then [i,w "++"] else [w "++",i]
    let body := if style.condition then
        init ++ [w "while",w "("] ++ test ++ [w ")",w "{"] ++ update ++ inc ++ [w ";"]
      else [w "for",w "("] ++ init ++ test ++ [w ";"] ++ inc ++ [w ")",w "{"] ++ update
    head ++ (if narrow then [w "int"] else wide) ++ [a,w "=",w "0",w ";"] ++ body ++
      [w "}",w "return",a,w ";",w "}"] ++ (if java then [w "}"] else [])

def acceptsTraversal (style : NativeTraversal) (narrow : Bool) (source symbol claim : Bytes)
    (rules : List Bytes) (lang : ArrayLang) (v : ArrayNames) (exported : Bool) : Bool :=
  arrayBindings lang v &&
    (lang != .rust || (!style.postIncrement && (style.condition ||
      (source.zip source.tail).any (fun p => p == (46,46))))) &&
    symbol == (if lang == .java then v.owner ++ [46] ++ v.fn else v.fn) &&
    arrayTokens (source.length+1) source == some (traversalGrammar style narrow lang v exported) &&
    (rules == arrayRules lang v || (lang == .java && rules == [v.xs ++ ascii " is not null"])) &&
    (claim == arrayResult lang v || (!narrow && (claim == ascii "No side effects" ||
     claim == ascii "No exceptions for valid inputs" ||
     (lang == .java && claim == ascii "len(" ++ v.xs ++ ascii ") == 0 implies result == 0"))))

end AnyProof.Flow
