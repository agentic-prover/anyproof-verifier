"""Check a single javac forwarding method and its in-place signed array helper."""
from pathlib import Path
import re

from . import array_chain, array_guard, jvm_array, native_fill
from .core import require


def prefix(image, mode, kind):
    """Propose the bytes before the positional loads. Lean decodes them in the class."""
    if kind == "direct":
        return []
    loads = {"whole": b"\x2a\x1b", "leading": b"\x2a\x1b\x1c", "interval": b"\x2a\x1b\x1c\x1d"}[mode]
    tail = re.escape(loads) + rb"\xb8\x00.\xb1"
    # Code length is a u4 immediately before the first instruction.
    candidates = [m[1] for n in range(4, 8)
                  for m in re.finditer(bytes([0, 0, 0]) + re.escape(bytes([n+len(loads)+4])) +
                                       b"(.{" + str(n).encode() + b"})" + tail, image, re.S)]
    require(len(candidates) == 1, "Expected one guarded positional invokestatic with a final return.")
    return list(candidates[0])


def part(name, start=None, stop=None):
    text = Path(__file__).with_name(name + ".lean").read_text(encoding="utf8")
    return text[text.index(start) if start else 0:text.index(stop) if stop else None]


def reader(image):
    """Reuse the full debug reader but consume exactly one additional method."""
    stores = jvm_array.store_reader(image, True)[0]
    stores = stores[:stores.index("theorem fillBranch")]
    stores = stores[:stores.index("def FillLayout.code")] + stores[stores.index("def FillLayout.header"):]
    changes = [
        ("| pc, 183::_::_::rest", "| pc, 154::_::_::rest | pc, 157::_::_::rest | pc, 158::_::_::rest\n"
         "  | pc, 160::_::_::rest | pc, 161::_::_::rest | pc, 163::_::_::rest | pc, 164::_::_::rest\n"
         "  | pc, 184::_::_::rest | pc, 183::_::_::rest"),
        ("def decodeStore (stack", "end AnyProof.Flow\n" + part("JvmCall") +
         "\nnamespace AnyProof.Flow\ndef decodeStore (caller : FillNames) (exported : Bool) (pre : Bytes) (stack"),
        ("0::2::methods", "0::3::methods"),
        ("let (metadata,[]) ← attributes p afterCode", "let last ← invokeMethod p layout.mode internalName "
         "f.fn (ascii desc) caller exported pre afterCode\n  let (metadata,[]) ← attributes p last"),
        ("def decodeFill := decodeStore 3 0", ""),
    ]
    for old, new in changes:
        require(stores.count(old) == 1, "Unexpected JVM reader template.")
        stores = stores.replace(old, new)
    return stores + "end AnyProof.Flow\n"


def source_base():
    """Include the syntax and simulation dependencies within the checker limit."""
    base = native_fill.source_prelude()
    base = base[:base.index("inductive StorePC")] + base[base.index("structure StoreStyle"):]
    base = base[:base.index("def fillBody")] + base[base.index("def changedOnly"):]
    base = base[:base.index("def optionalWord")] + base[base.index("end AffineVC", base.index("def optionalWord")):]
    binders = base.index("namespace AffineVC", base.index("Recover the ordered integer binders"))
    base = "".join([base[:base.index("namespace AffineVC")], "namespace AffineVC\n",
                    part("Syntax", "abbrev WordBytes", "abbrev ParseResult"),
                    part("Syntax", "def digit", "def tokenize"), "end AffineVC\n", base[binders:]])
    return base


def edge_syntax():
    close = "end AnyProof.Flow"
    return [
        part("ArrayCall", stop="def forwardAccept"), close, "namespace AnyProof.Flow",
        part("ArrayPaths", "abbrev ArrayEdge", "def pathBindings"),
        part("ArrayGuard", "inductive SliceGuard", "def guardTokens"), close,
        part("ArrayEarly", stop="def earlyDeclarations"), close,
        part("CallBindings", stop="def boundCall"), close,
    ]


def prelude(image):
    close = "end AnyProof.Flow"
    return "\n".join([
        source_base(), part("IndexedArithmetic"), part("JvmClass", stop="inductive DirectLayout"), close,
        reader(image), native_fill.compiled_words(), part("JvmAdjust"),
        *edge_syntax(), part("JvmWrapper"),
    ])


def module(raw, image, symbol, claim):
    scopes, index = array_chain.resolve(raw, "java", symbol)
    f, mode, flags, domain, post = scopes[0]
    require(len(f["chain"]) == 1 and scopes[index][-1] == claim,
            "Expected a single array forwarding method and the selected method's exact postcondition.")
    c, exported = f["chain"][0]
    kind = c.get("guard", "direct")
    pre = prefix(image, mode, kind)
    ids, style, owner = native_fill.source_literals(f, flags)
    caller = native_fill.source_literals(c, ())[0]
    layout = ("cached" if "cache" in f else "live") if mode == "whole" else mode
    op, compound = f["adjust"], f["compound"]
    aug = str(compound).lower()
    header, source = native_fill.java_owner(f, raw)
    if not header:
        header = "\nopen AnyProof.Flow\ndef declaredPackage : List Bytes := []\ndef publicClass := false\n"
    binary = str(list(image)).replace(" ", "")
    entry = "caller" if index else "names"
    # Preserve the original caller theorem for existing compiled replays.
    helper_goal = "" if index else f"JAdjustMeaning layout .{op} jCode ∧\n    "
    helper_step = "" if index else "adjustJAgreement checkedBlocks, "
    text = prelude(image) + header + f"""
open AnyProof.Flow
def layout : FillLayout := .{layout}
def names : FillNames := ⟨{ids}⟩
def style : StoreStyle := ⟨{style}⟩
def owner : Bytes := {owner}
def caller : FillNames := ⟨{caller}⟩
def exposed := {str(exported).lower()}
def gate : EdgeTest := {array_guard.edge_test(kind)}
def branch : Bytes := {pre}
def javaFile : Bytes := {source}
def cut := javaFile.length - {f['forward']}
{jvm_array.adjustment_blocks(layout, op, compound)}
set_option maxRecDepth 8192 in
theorem checkedInvoke :
    adjustAccept .java layout.mode .{op} {aug} owner names style
      (javaFile.take cut ++ [125]) (owner ++ [46] ++ names.fn)
      {list(post.encode())} {[list(rule.encode()) for rule in domain]} = true ∧
    adjacentOps (javaFile.drop cut) = true ∧
    fillSource .java (javaFile.drop cut) =
      some (earlyTokens .java layout.mode (caller,exposed,names.fn) gate) ∧
    owner ++ [46] ++ {entry}.fn = {list(symbol.encode())} ∧
    updatePost layout.mode .{op} {entry} = {list(claim.encode())} ∧
    decodeStore caller exposed branch 4 (extraBytes layout {aug}) layout {binary}
      owner names style declaredPackage publicClass = some jCode ∧
    {helper_goal}invokeMeaning layout .{op} gate branch jCode := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    {helper_step}invokeAgreement _ _ _ _ _ ?_ (adjustJAgreement checkedBlocks)⟩
  intro xs lo hi dom
  unfold invokeGate
  simp [layout, FillLayout.mode, fillDomain, gate, EdgeTest.calls, branch{", invokeArgs" if pre else ""}] at dom ⊢
  all_goals omega
"""
    inventory = native_fill.WORD_LEMMAS | {"checkedInvoke", "checkedBlocks"} | {"AnyProof.Flow." + k for k in
        ("invokeAgreement", "earlyCorrespondence", "adjustJLift", "adjustJAgreement",
         "indexedTranslation", "adjustSimulation", "adjustAgreement")}
    return text + "".join(f"#print axioms {key}\n" for key in sorted(inventory)), inventory
