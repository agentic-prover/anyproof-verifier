/- Canonical single-function Mach-O objects. Equality covers the entire file,
   including section offsets, relocation, symbol table, and alignment bytes.
   Build versions are data, not evidence about compiler provenance. -/
namespace AnyProof.Flow

def le32 (n : Nat) : Bytes :=
  [n%256, n/256%256, n/65536%256, n/16777216%256]

def wordsLE (ns : List Nat) := ns.flatMap le32

def zfill (xs : Bytes) (n : Nat) := xs ++ List.replicate (n-xs.length) 0

def component (s : Bytes) := ascii (toString s.length) ++ s

def armSymbol (lang : ArrayLang) (fn crate stamp : Bytes) : Bytes :=
  match lang with
  | .c => [95] ++ fn
  | .cpp => ascii "__Z" ++ component fn ++ ascii "PKii"
  | .rust => ascii "__ZN" ++ component crate ++ component fn ++ ascii "17h" ++ stamp ++ [69]
  | .java => []

def armExport (lang : ArrayLang) (modifier : Bool) (crate stamp : Bytes) : Bool :=
  match lang with
  | .java => false
  | .c | .cpp => !modifier && crate.isEmpty && stamp.isEmpty
  | .rust => modifier && identifier crate && stamp.length == 16 &&
      stamp.all (fun x => (48 ≤ x && x ≤ 57) || (97 ≤ x && x ≤ 102))

def machNamed (instructions : List Nat) (sym : Bytes) (minos sdk : Nat) : Bytes :=
  let code := wordsLE instructions
  let pad := (code.length + 7) / 8 * 8
  let seg := pad + 32
  let reloc := 392 + seg
  let symoff := reloc + 8
  let stroff := symoff + 48
  let strings := [0] ++ sym ++ [0] ++ ascii "ltmp1" ++ [0] ++ ascii "ltmp0" ++ [0]
  let strtab := zfill strings ((strings.length + 7)/8*8)
  wordsLE [0xfeedfacf,0x0100000c,0,1,4,360,8192,0,
    25,232,0,0,0,0,0,0,seg,0,392,0,seg,0,7,7,2,0] ++
  zfill (ascii "__text") 16 ++ zfill (ascii "__TEXT") 16 ++
  wordsLE [0,0,code.length,0,392,2,0,0,0x80000400,0,0,0] ++
  zfill (ascii "__compact_unwind") 16 ++ zfill (ascii "__LD") 16 ++
  wordsLE [pad,0,32,0,392+pad,3,reloc,1,0x02000000,0,0,0,
    50,24,1,minos,sdk,0,2,24,symoff,3,stroff,strtab.length,11,80,0,2,2,1,3,0] ++
  List.replicate 48 0 ++ zfill code pad ++
  wordsLE [0,0,code.length,0x02000000,0,0,0,0, 0,0x06000001,
    sym.length+8,0x10e,0,0, sym.length+2,0x20e,pad,0, 1,0x10f,0,0] ++ strtab

def machLayout (instructions : List Nat) (lang : ArrayLang) (fn crate stamp : Bytes) :=
  machNamed instructions (armSymbol lang fn crate stamp)

def machImage (lang : ArrayLang) := machLayout (armCode (lang == .rust)) lang

end AnyProof.Flow
