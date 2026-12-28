"""Bind two exported, inlined array updates to an entire ARM64 Mach-O object."""
from . import arm_object, array_chain, array_guard, native_fill
from .core import require
from .jvm_call import edge_syntax, part, source_base


def range_reader():
    """Use both byte counts for the text section and the two unwind records."""
    reader = part("ArmCall", "def machInlined", "/- The compiler")
    for old, new in (("let pad := n*2", "let m := (wordsLE second).length\n  let pad := n+m"),
                     (" n,0,n,0x02000000", " n,0,m,0x02000000")):
        require(reader.count(old) == 1, "Unexpected Mach-O reader declaration.")
        reader = reader.replace(old, new)
    return "namespace AnyProof.Flow\n" + reader + "end AnyProof.Flow\n" + part("ArmIterator")


def prelude(iterator=False):
    close = "end AnyProof.Flow"
    return "\n".join([
        source_base(), part("IndexedArithmetic"), native_fill.compiled_words(), part("ArmWord"),
        "namespace AnyProof.Flow", part("ArmFold", "def armWiden", "theorem plusExact"),
        part("ArmFold", "theorem minusExact", "def armBytes"), close, part("MachObject", stop="def machNamed"), close,
        part("ArmFill", stop="def WriteLayout.code"), part("ArmFill", "def reg64", "def writeArm"),
        close, part("ArmAdjust"), *edge_syntax(), range_reader() if iterator else part("ArmCall"),
    ])


def module(raw, image, lang, symbol, claim):
    scopes, index = array_chain.resolve(raw, lang, symbol)
    f, mode, flags, domain, post = scopes[0]
    require(len(f["chain"]) == 1 and scopes[index][-1] == claim,
            "Expected a single forwarding function and its selected entry's exact postcondition.")
    c, exported = f["chain"][0]
    layout = mode
    crate = stamp = other = b""
    if lang == "rust":
        require(mode == "whole", "Expected a Rust whole-slice loop.")
        layout = "slice" if flags[1] else "iterator"
        crate, stamp = arm_object.rust_binding(image, f["fn"])
        package, other = arm_object.rust_binding(image, c["fn"])
        require(crate == package, "Rust exports must belong to the same crate.")
    ids, style, _ = native_fill.source_literals(f, flags)
    caller = native_fill.source_literals(c, ())[0]
    op = f["adjust"]
    entry = "caller" if index else "names"
    gate = array_guard.edge_test(c.get("guard", "direct"))
    minimum, sdk = (int.from_bytes(image[i:i+4], "little") for i in (276, 280))
    # Propose symbol order only. Lean reconstructs both nlist entries and strings.
    symoff = int.from_bytes(image[296:300], "little")
    first = int.from_bytes(image[symoff+40:symoff+48], "little") != 0
    slot = symoff + (32 if first else 48)
    caller_string = image[slot:slot+4] == bytes([1,0,0,0])
    swap = mode == "interval" and image[444:448] == bytes.fromhex("487c4093")
    binary = str(list(image)).replace(" ", "")
    iterator = layout == "iterator"
    words = f"rangeWords .{op}" if iterator else f"inlineWords .{op} layout swapped"
    step = f"rangeArm .{op} hi v" if iterator else f"inlineStep .{op} layout swapped lo hi v"
    agreement = "rangeAgreement _ _" if iterator else "inlineAgreement _ _ _ _ _ (by decide)"
    text = prelude(iterator) + f"""
open AnyProof.Flow
def swapped := {str(swap).lower()}
def layout : WriteLayout := .{layout}
def lang : ArrayLang := .{lang}
def names : FillNames := ⟨{ids}⟩
def style : StoreStyle := ⟨{style}⟩
def caller : FillNames := ⟨{caller}⟩
def exposed := {str(exported).lower()}
def gate : EdgeTest := {gate}
def crate : Bytes := {list(crate)}
def stamp : Bytes := {list(stamp)}
def other : Bytes := {list(other)}
def src : Bytes := {list(raw)}
def cut := src.length - {f['forward']}
set_option maxRecDepth 8192 in
theorem checkedInline :
    adjustAccept lang layout.mode .{op} {str(f['compound']).lower()} [] names style
      (src.take cut) names.fn {list(post.encode())} {[list(r.encode()) for r in domain]} = true ∧
    adjacentOps (src.drop cut) = true ∧
    fillSource lang (src.drop cut) =
      some (earlyTokens lang layout.mode (caller,exposed,names.fn) gate) ∧
    {entry}.fn = {list(symbol.encode())} ∧
    updatePost layout.mode .{op} {entry} = {list(claim.encode())} ∧
    armExport lang style.exported crate stamp = true ∧ armExport lang exposed crate other = true ∧
    {binary} = machInlined (updateWords .{op} layout) ({words})
      (layout.symbol lang names.fn crate stamp) (layout.symbol lang caller.fn crate other)
      {str(first).lower()} {str(caller_string).lower()} {minimum} {sdk} ∧
    updateMeaning .{op} layout lang ∧
    ∀ xs lo hi v, fillDomain layout.mode xs lo hi → hi ≤ storeCap lang →
      hi ≤ 2305843009213693951 → fits32 v → remainingSafe .{op} v hi lo xs →
      ∀ out, ((gate.calls lo hi ∧ IndexedExec (adjustBody .{op} hi v) lo xs out) ∨
          (¬ gate.calls lo hi ∧ out = xs)) ↔
          Run ({step}) (writeEntry layout hi xs) out := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    {agreement}⟩
"""
    lemmas = ("rangeLift", "rangeAgreement") if iterator else ("swapTail", "swapRun", "inlineAgreement")
    inventory = native_fill.WORD_LEMMAS | {"checkedInline"} | {"AnyProof.Flow." + k for k in
        ("decodedRegisters", "indexedTranslation", "adjustSimulation", "adjustAgreement",
         "rmw_interval", "rmw_leading", "rmw_slice", "rmw_iterator", "updateIteration",
         "updateLift", "updateBegin", "updateAgreement", "earlyCorrespondence", *lemmas)}
    return text + "".join(f"#print axioms {name}\n" for name in sorted(inventory)), inventory
