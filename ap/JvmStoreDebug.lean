/- Only offsets at opcode boundaries in the supported constructor and
   array loops can label lines. The enclosing theorem fixes every opcode. -/
def storePCs : Nat → Bytes → List Nat
  | _, [] => []
  | pc, 132::_::_::rest | pc, 162::_::_::rest | pc, 167::_::_::rest
  | pc, 183::_::_::rest => pc :: storePCs (pc+3) rest
  | pc, 21::_::rest | pc, 54::_::rest => pc :: storePCs (pc+2) rest
  | pc, _::rest => pc :: storePCs (pc+1) rest

def storeLines (pcs : List Nat) : Nat → Bytes → Bool
  | 0, bs => bs.isEmpty
  | k+1, 0::pc::_::_::bs => pcs.contains pc && storeLines pcs k bs
  | _, _ => false

abbrev StoreLocal := Nat × Nat × Nat × Bytes × Bytes

def storeLocals (p : Pool) : List StoreLocal → Bytes → Bool
  | [], bs => bs.isEmpty
  | (i,start,len,name,ty)::es, 0::a::0::n::0::x::0::t::0::slot::bs =>
    a == start && n == len && slot == i && readUtf p x == some name &&
      readUtf p t == some ty && storeLocals p es bs
  | _, _ => false

def storeParams (p : Pool) : List Bytes → Bytes → Bool
  | [], bs => bs.isEmpty
  | name::names, 0::x::0::0::bs => readUtf p x == some name && storeParams p names bs
  | _, _ => false

def storeDebug (p : Pool) (code : Bytes) (locals : List StoreLocal) (frames : Option Bytes)
    (attrs : Attrs) : Bool :=
  let stack := ascii "StackMapTable"
  (attrs.lookup stack == frames) && attrs.all fun (name,b) =>
    if name == stack then true
    else if name == ascii "LineNumberTable" then
      match b with
      | 0::n::bs => storeLines (storePCs 0 code) n bs
      | _ => false
    else if name == ascii "LocalVariableTable" then
      match b with
      | 0::n::bs => n == locals.length && storeLocals p locals bs
      | _ => false
    else false

def decodeStore (stack extra : Nat) (layout : FillLayout) (image owner : Bytes)
    (f : FillNames) (style : StoreStyle) : Option Bytes := do
  let (desc,locals,entry,delta) := layout.header
  let 202::254::186::190::0::0::0::ver::0::n::bs := image | none
  guard (52 ≤ ver && ver ≤ 67 && 1 < n && n ≤ 64)
  let (p,tail) ← readPool (n-1) bs
  let 0::access::0::self::0::base::0::0::0::0::0::2::methods := tail | none
  guard (access == (if style.utility then 49 else 32))
  guard (readClass p self == some owner && readClass p base == some (ascii "java/lang/Object"))
  let 0::ctorFlags::0::init::0::unit::afterInit := methods | none
  guard (ctorFlags == (if style.utility then 2 else 0))
  guard (readUtf p init == some (ascii "<init>") && readUtf p unit == some (ascii "()V"))
  let ([(ctor,0::1::0::1::0::0::0::5::42::183::0::target::177::0::0::nested)],rest) ←
    attributes p afterInit | none
  guard (ctor == ascii "Code")
  objectInit p target
  let (debug,[]) ← attributes p nested | none
  guard (storeDebug p [42,183,0,target,177] [(0,0,5,ascii "this",[76] ++ owner ++ [59])] none debug)
  let 0::flags::0::method::0::ty::afterFn := rest | none
  guard (flags == (if style.exported then 9 else 8))
  guard (readUtf p method == some f.fn && readUtf p ty == some (ascii desc))
  let ((attr,body)::more,afterCode) ← attributes p afterFn | none
  let args := f.buf :: fillArgs layout.mode f
  match more with
  | [] => pure ()
  | [(tag,n::data)] => guard (tag == ascii "MethodParameters" && n == args.length && storeParams p args data)
  | _ => none
  let (metadata,[]) ← attributes p afterCode | none
  match metadata with
  | [] => pure ()
  | [(tag,[0,i])] => guard (tag == ascii "SourceFile" && readUtf p i == some (owner ++ ascii ".java"))
  | _ => none
  let 0::depth::0::slots::0::0::0::size::data := body | none
  guard (attr == ascii "Code" && slots == locals && depth == stack)
  let 0::0::inner := data.drop size | none
  let (attrs,[]) ← attributes p inner | none
  let delta := delta + extra
  let frames := if layout == .cached then [0,2,253,0,5,1,1,249,0,delta]
    else [0,2,252,0,entry,1] ++ (if style.conditional then [delta] else [250,0,delta])
  let params : List StoreLocal := args.zipIdx.map fun (x,i) =>
    (i,0,size,x,if i == 0 then ascii "[I" else ascii "I")
  let stop := if style.conditional then size else size-1
  let idx := if layout == .interval then 3 else 2
  let vars : List StoreLocal := [(args.length,idx,stop-idx,f.idx,ascii "I")] ++
    (if layout == .cached then [(3,5,stop-5,style.cache,ascii "I")] else [])
  let entries := if style.conditional then params ++ vars else vars ++ params
  guard (storeDebug p (data.take size) entries (some frames) attrs)
  return data.take size
