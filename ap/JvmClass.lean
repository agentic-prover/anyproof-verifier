/- Restricted class-file reader for a closed array or index sum. Decode big-endian
   lengths, follow constant pool references and consume each nested attribute
   exactly. Debug metadata cannot supply any executable instructions. -/
namespace AnyProof.Flow

inductive Constant where
  | utf (s : Bytes)
  | cls (name : Nat)
  | pair (name desc : Nat)
  | method (owner sig : Nat)

abbrev Pool := List Constant
abbrev Attrs := List (Bytes × Bytes)

def readPool : Nat → Bytes → Option (Pool × Bytes)
  | 0, rest => some ([], rest)
  | k+1, input => do
    let (entry, rest) ← match input with
      | 1::hi::lo::bs => do
        let n := hi*256+lo
        let s := bs.take n
        guard (s.length == n && s.all (fun b => 32 ≤ b && b ≤ 126))
        pure (Constant.utf s,bs.drop n)
      | 7::0::i::bs => some (.cls i,bs)
      | 12::0::i::0::j::bs => some (.pair i j,bs)
      | 10::0::i::0::j::bs => some (.method i j,bs)
      | _ => none
    let (pool, tail) ← readPool k rest
    return (entry::pool,tail)

def poolAt (pool : Pool) (i : Nat) : Option Constant := do
  guard (i > 0)
  pool[i-1]?

def readUtf (pool : Pool) (i : Nat) : Option Bytes := do
  let .utf s ← poolAt pool i | none
  return s

def readClass (pool : Pool) (i : Nat) : Option Bytes := do
  let .cls j ← poolAt pool i | none
  readUtf pool j

def objectInit (pool : Pool) (i : Nat) : Option Unit := do
  let .method c p ← poolAt pool i | none
  let .pair n d ← poolAt pool p | none
  guard (readClass pool c == some (ascii "java/lang/Object"))
  guard (readUtf pool n == some (ascii "<init>") && readUtf pool d == some (ascii "()V"))

def readAttrs (pool : Pool) : Nat → Bytes → Option (Attrs × Bytes)
  | 0, rest => some ([],rest)
  | k+1, 0::i::0::0::hi::lo::bs => do
    let name ← readUtf pool i
    let len := hi*256+lo
    let body := bs.take len
    guard (body.length == len)
    let (attrs,tail) ← readAttrs pool k (bs.drop len)
    guard (!(attrs.any (fun a => a.1 == name)))
    return ((name,body)::attrs,tail)
  | _, _ => none

def attributes (pool : Pool) : Bytes → Option (Attrs × Bytes)
  | 0::k::bs => do
    guard (k ≤ 3)
    readAttrs pool k bs
  | _ => none

inductive DirectLayout where
  | forwardFor | forwardWhile | reverseWhile
  deriving BEq

def checkLines (indexed constructor : Bool) (direct : Option DirectLayout) : Nat → Bytes → Bool
  | 0, rest => rest.isEmpty
  | n+1, 0::pc::_::_::bs =>
    (if constructor then pc == 0 else if direct == some .reverseWhile then [0,2,5,9,12,22].contains pc
     else if direct.isSome then [0,2,4,10,17,20,23].contains pc else if indexed then [0,2,4,9,13,19].contains pc else [0,2,18,24,30,36].contains pc) && checkLines indexed constructor direct n bs
  | _, _ => false

def localNames (indexed : Bool) (direct : Option DirectLayout) (p : Pool) (v : ArrayNames) (ctor : Bool) (bs : Bytes) : Bool :=
  if ctor then
    match bs with
    | [0,1,0,0,0,5,0,n,0,d,0,0] =>
      readUtf p n == some (ascii "this") && readUtf p d == some ([76] ++ v.owner ++ [59])
    | _ => false
  else if direct.isSome then
    match bs, direct with
    | [0,3,0,0,0,24,0,n,0,dn,0,0,0,2,0,22,0,a,0,da,0,1,0,5,0,19,0,i,0,di,0,3], some .reverseWhile
    | [0,3,0,4,0,19,0,i,0,di,0,3,0,0,0,25,0,n,0,dn,0,0,0,2,0,23,0,a,0,da,0,1], some .forwardFor
    | [0,3,0,0,0,25,0,n,0,dn,0,0,0,2,0,23,0,a,0,da,0,1,0,4,0,21,0,i,0,di,0,3], some .forwardWhile =>
      readUtf p i == some v.item && readUtf p n == some v.xs && readUtf p a == some v.acc &&
      readUtf p di == some (ascii "I") && readUtf p dn == some (ascii "[I") &&
      readUtf p da == some (ascii "J")
    | _, _ => false
  else if indexed then
    match bs with
    | [0,3,0,4,0,15,0,i,0,di,0,2,0,0,0,21,0,n,0,dn,0,0,0,2,0,19,0,a,0,da,0,1] =>
      readUtf p i == some v.item && readUtf p n == some v.xs && readUtf p a == some v.acc &&
      [di,dn,da].all (fun d => readUtf p d == some (ascii "I"))
    | _ => false
  else
    match bs with
    | [0,3,0,24,0,6,0,x,0,xd,0,6,0,0,0,38,0,a,0,ad,0,0,0,2,0,36,0,s,0,sd,0,1] =>
      readUtf p x == some v.item && readUtf p xd == some (ascii "I") &&
      readUtf p a == some v.xs && readUtf p ad == some (ascii "[I") &&
      readUtf p s == some v.acc && readUtf p sd == some (ascii "J")
    | _ => false

def codeAttrs (indexed : Bool) (direct : Option DirectLayout) (p : Pool) (v : ArrayNames) (ctor : Bool) (attrs : Attrs) : Bool :=
  (ctor != attrs.any (fun a => a.1 == ascii "StackMapTable")) &&
  attrs.all fun (name,b) =>
    if name == ascii "LineNumberTable" then
      match b with
      | 0::n::bs => checkLines indexed ctor direct n bs
      | _ => false
    else if name == ascii "LocalVariableTable" then localNames indexed direct p v ctor b
    else if name == ascii "StackMapTable" then
      if direct == some .reverseWhile then b == [0,2,253,0,5,4,1,16] else
      if direct == some .forwardWhile then b == [0,2,253,0,4,4,1,18] else
      if direct == some .forwardFor then b == [0,2,253,0,4,4,1,250,0,18] else
      if indexed then b == [0,2,253,0,4,1,1,250,0,14] else
      match b with
      | [0,2,255,0,11,0,5,7,0,i,4,7,0,j,1,1,0,0,248,0,24] =>
        readClass p i == some (ascii "[I") && readClass p j == some (ascii "[I")
      | _ => false
    else false

def readBody (indexed : Bool) (direct : Option DirectLayout) (p : Pool) (v : ArrayNames) (ctor : Bool) (attrs : Attrs) : Option Bytes := do
  let (name,body)::more := attrs | none
  guard (name == ascii "Code")
  match more with
  | [] => pure ()
  | [(tag,[1,0,i,0,0])] =>
    guard (!ctor && tag == ascii "MethodParameters" && readUtf p i == some v.xs)
  | _ => none
  let 0::stack::0::locals::0::0::0::n::bs := body | none
  let code := bs.take n
  guard (code.length == n)
  let 0::0::nested := bs.drop n | none
  let (debug,[]) ← attributes p nested | none
  guard (codeAttrs indexed direct p v ctor debug)
  if ctor then
    guard (stack == 1 && locals == 1)
    let [42,183,0,target,177] := code | none
    objectInit p target
  else if indexed then guard (stack == 2 && locals == 3)
  else guard (stack == 4 && locals == (if direct.isSome then 4 else 7))
  return code

def decodeLayout (indexed : Bool) (direct : Option DirectLayout) (image : Bytes) (v : ArrayNames) (pub : Bool) : Option Bytes := do
  let 202::254::186::190::0::0::0::ver::0::n::bs := image | none
  guard (52 ≤ ver && ver ≤ 67 && 1 < n && n ≤ 64)
  let (p,tail) ← readPool (n-1) bs
  let 0::32::0::self::0::base::0::0::0::0::0::2::methods := tail | none
  guard (readClass p self == some v.owner && readClass p base == some (ascii "java/lang/Object"))
  let 0::0::0::init::0::unit::afterInit := methods | none
  guard (readUtf p init == some (ascii "<init>") && readUtf p unit == some (ascii "()V"))
  let (ctor,rest) ← attributes p afterInit
  let _ ← readBody indexed direct p v true ctor
  let 0::flags::0::fn::0::ty::afterFn := rest | none
  guard (flags == (if pub then 9 else 8))
  guard (readUtf p fn == some v.fn && readUtf p ty == some (ascii (if indexed then "(I)I" else "([I)J")))
  let (attrs,endAttrs) ← attributes p afterFn
  let (metaData,[]) ← attributes p endAttrs | none
  match metaData with
  | [] => pure ()
  | [(tag,[0,i])] =>
    guard (tag == ascii "SourceFile" && readUtf p i == some (v.owner ++ ascii ".java"))
  | _ => none
  readBody indexed direct p v false attrs

def decodeMethod (indexed : Bool) := decodeLayout indexed none
def decodeJava := decodeMethod false

end AnyProof.Flow
