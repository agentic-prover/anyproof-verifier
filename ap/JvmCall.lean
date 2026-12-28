namespace AnyProof.Flow

/- A closed javac wrapper. The only path to invokestatic loads the original
   array reference and all the int slots in descriptor order. -/
def invokeArgs : FillMode → Bytes
  | .whole => [42,27]
  | .leading => [42,27,28]
  | .interval => [42,27,28,29]

def invokeTarget (p : Pool) (owner fn desc : Bytes) (index : Nat) : Option Unit := do
  let .method c sig ← poolAt p index | none
  let .pair n t ← poolAt p sig | none
  guard (readClass p c == some owner && readUtf p n == some fn && readUtf p t == some desc)

def invokeMethod (p : Pool) (m : FillMode) (owner helper desc : Bytes)
    (caller : FillNames) (pub : Bool) (pre bs : Bytes) : Option Bytes := do
  let 0::flags::0::name::0::ty::tail := bs | none
  guard (flags == (if pub then 9 else 8) && readUtf p name == some caller.fn && readUtf p ty == some desc)
  let ((tag,body)::more,rest) ← attributes p tail | none
  let args := caller.buf :: fillArgs m caller
  match more with
  | [] => pure ()
  | [(key,n::data)] => guard (key == ascii "MethodParameters" && n == args.length && storeParams p args data)
  | _ => none
  let 0::depth::0::slots::0::0::0::size::data := body | none
  guard (tag == ascii "Code" && depth == args.length && slots == args.length)
  let code := data.take size
  let 0::0::nested := data.drop size | none
  let (attrs,[]) ← attributes p nested | none
  let start := pre ++ invokeArgs m
  let [184,0,index,177] := code.drop start.length | none
  guard (code == start ++ [184,0,index,177])
  invokeTarget p owner helper desc index
  let locals : List StoreLocal := args.zipIdx.map fun (x,i) =>
    (i,0,size,x,if i == 0 then ascii "[I" else ascii "I")
  let frames := if pre.isEmpty then none else
    some [0,1,if pre.getLast? == some 177 then pre.length else size-1]
  guard (storeDebug p code locals frames attrs)
  return rest

/- Read the comparison operands from the indicated slots. Early branches
   skip one return (+4); regular branches skip all loads and the call. -/
def invokeGate (m : FillMode) (pre : Bytes) (lo hi : Nat) : Option Bool :=
  let interval := match m with
    | .interval => true
    | _ => false
  let a := if interval then [27] else [3]
  let b := match m with
    | .whole => [42,190]
    | .leading => [27]
    | .interval => [28]
  let skip := 6 + (invokeArgs m).length
  if pre == [] then some true
  else if pre == a ++ b ++ [162,0,skip] || pre == b ++ a ++ [164,0,skip] then some (decide (lo < hi))
  else if pre == a ++ b ++ [160,0,4,177] || pre == b ++ a ++ [160,0,4,177] then some (lo != hi)
  else if pre == a ++ b ++ [161,0,4,177] || pre == b ++ a ++ [163,0,4,177] then some (decide (lo < hi))
  else if interval then none
  else if pre == b ++ [158,0,skip] || pre == b ++ [157,0,4,177] then some (decide (0 < hi))
  else if pre == b ++ [154,0,4,177] then some (hi != 0)
  else none

end AnyProof.Flow
