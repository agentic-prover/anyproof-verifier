"""Read-only source and ARM64 Mach-O correspondence for widening sums and array writes."""
from pathlib import Path
import re

from . import array_sum, kernel, native_fill
from .core import digest, require
from .compiled_inputs import Inputs
from .jvm_array import read_local

LANG = {".c": "c", ".cpp": "cpp", ".cc": "cpp", ".cxx": "cpp", ".rs": "rust"}


def rust_binding(image, fn):
    name = fn.encode()
    match = re.search(rb"__ZN([1-9][0-9]{0,3})([A-Za-z_][A-Za-z0-9_]*)"
                      + str(len(name)).encode() + re.escape(name) + rb"17h([0-9a-f]{16})E\x00", image)
    require(match and int(match[1]) == len(match[2]), "Expected a legacy Rust crate and function symbol.")
    return match[2], match[3]


def write_prelude(*, guarded=False, arithmetic=False):
    """Select complete shared Lean declarations within the certificate size limit."""
    root = Path(__file__).parent

    def section(name, start=None, stop=None):
        text = (root / (name + ".lean")).read_text(encoding="utf8").removeprefix("import Std\n")
        return text[text.index(start) if start else 0:text.index(stop) if stop else None]

    end = "end AnyProof.Flow"
    if arithmetic:
        # The arithmetic proof needs the shared reader and register bounds,
        # but uses its own transitions for both source and object.
        common = native_fill.source_prelude()
        common = common[:common.index("inductive StorePC")] + common[common.index("structure StoreStyle"):]
        common = "\n".join([common, section("IndexedArithmetic"), native_fill.compiled_words(), section("ArmWord")])
        if guarded:
            return "\n".join([
                common, section("MachObject", stop="def machLayout"), end,
                section("GuardStore", stop="def GuardLayout.body"),
                section("ArmFill", "def reg64", "/- PC in words"),
                section("GuardStore", "def guardEntry", "set_option maxHeartbeats 1000000"),
                section("GuardStore", "inductive GuardReach", "theorem guardNoPanic"),
                section("GuardStore", "def guardedObject", "def guardedImage"), end,
                section("GuardAdjust"),
            ])
        return "\n".join([
            common, section("ArmFold", stop="def armBytes"), end,
            section("MachObject"), section("ArmFill", stop="def WriteLayout.code"),
            section("ArmFill", "def reg64", "def writeArm"), end, section("ArmAdjust"),
        ])
    target = ([section("MachObject", stop="def machLayout"), end, "namespace AnyProof.Flow",
               section("ArmFill", "def write32", "/- PC in words, offset and count"), end,
               section("GuardStore")] if guarded else
              [section("ArmFold", stop="def armBytes"), end, section("MachObject"), section("ArmFill")])
    return "\n".join([native_fill.source_prelude(), *target])


def guard_module(raw, image, symbol, claim, rules, fields, mode, flags):
    """Propose metadata only. Lean reconstructs the entire object including all relocation sites."""
    require(len(image) >= 900 and image[16:20] == bytes([5, 0, 0, 0]),
            "Expected the Rust bounds-failure panic path and Mach-O location data.")
    crate, stamp = rust_binding(image, fields["fn"])
    panic = re.search(rb"__ZN4core9panicking18panic_bounds_check17h([0-9a-f]{16})E\x00", image)
    require(panic, "Expected the Rust bounds panic symbol.")

    def word(offset):
        return int.from_bytes(image[offset:offset+4], "little")

    size, file_size, location = word(144), word(224), word(312)
    require(0 < file_size <= 512 and location + 24 <= len(image), "Unsupported Rust source metadata.")
    file = image[568+size:568+size+file_size]
    # Only a layout hint. Lean checks both nlist offsets and all string bytes.
    panic_first = str(panic.start() == word(480) + 1).lower()
    layout = mode + ("While" if flags[1] else "For")
    ids = ", ".join(str(list(fields.get(k, "").encode())) for k in ("fn", "buf", "lo", "hi", "val", "idx"))
    style = ", ".join(str(flag).lower() for flag in flags)
    declarations = f"""
open AnyProof.Flow
def layout : GuardLayout := .{layout}
def names : FillNames := ⟨{ids}⟩
def style : StoreStyle := ⟨{style}, []⟩
def crate : Bytes := {list(crate)}
def stamp : Bytes := {list(stamp)}
def panicHash : Bytes := {list(panic[1])}
"""
    if "adjust" in fields:
        op = fields["adjust"]
        compound = str(fields["compound"]).lower()
        text = write_prelude(guarded=True, arithmetic=True) + declarations + f"""
set_option maxRecDepth 4096 in
theorem checkedGuardUpdate :
    adjustAccept .rust layout.mode .{op} {compound} [] names style {list(raw)}
      {list(symbol.encode())} {list(claim.encode())} {[list(rule.encode()) for rule in rules]} = true ∧
    armExport .rust style.exported crate stamp = true ∧
    armExport .rust true crate panicHash = true ∧
    {str(list(image)).replace(' ', '')} = guardedObject (adjustGuardBody .{op} layout).length (adjustGuardCode .{op} layout)
      names.fn crate stamp panicHash {list(file)} {word(location+16)} {word(location+20)} {word(436)} {word(440)} {panic_first} ∧
    adjustGuardMeaning .{op} layout := by
  exact ⟨by decide, by decide, by decide, by decide, adjustGuardAgreement _ _⟩
"""
        inventory = native_fill.WORD_LEMMAS | {"AnyProof.Flow.decodedRegisters", "checkedGuardUpdate"} | {"AnyProof.Flow." + k for k in
            ("adjust_prefix", "adjust_rangeWhile", "adjust_rangeFor", "adjustGuardIteration",
             "adjustGuardLift", "adjustGuardBegin", "adjustGuardNoPanic", "indexedTranslation",
             "adjustSimulation", "adjustAgreement", "adjustGuardAgreement")}
        return text + "".join(f"#print axioms {key}\n" for key in sorted(inventory)), inventory
    text = write_prelude(guarded=True) + declarations + f"""
set_option maxRecDepth 4096 in
theorem checkedGuardStore :
    storeAccept .rust layout.mode [] names style {list(raw)}
      {list(symbol.encode())} {list(claim.encode())} {[list(rule.encode()) for rule in rules]} = true ∧
    armExport .rust style.exported crate stamp = true ∧
    armExport .rust true crate panicHash = true ∧
    {list(image)} = guardedImage layout names.fn crate stamp panicHash {list(file)}
      {word(location+16)} {word(location+20)} {word(436)} {word(440)} {panic_first} ∧
    indexedNativeMeaning .rust layout.mode ∧ guardMeaning layout := by
  exact ⟨by decide, by decide, by decide, by decide, indexedNativeAgreement _ _, guardAgreement layout⟩
"""
    inventory = {"checkedGuardStore"} | {"AnyProof.Flow." + k for k in
        ("writeExact", "guardIteration", "guardLift", "guardBegin", "guardNoPanic", "indexedTranslation", "fillLowering", "indexedNativeAgreement", "nativeFillSound", "guardAgreement")}
    return text + "".join(f"#print axioms {key}\n" for key in sorted(inventory)), inventory


def write_module(raw, image, lang, symbol, claim, rules):
    fields, mode, flags, _, _ = native_fill.prepare(raw, lang, symbol, claim, rules)
    require(flags[0] == (lang == "rust"), "Expected a public Rust function or external C/C++ fill.")
    layout = mode
    if lang == "rust":
        if mode != "whole":
            return guard_module(raw, image, symbol, claim, rules, fields, mode, flags)
        layout = "slice" if flags[1] else "iterator"
    crate, stamp = rust_binding(image, fields["fn"]) if lang == "rust" else (b"", b"")
    minimum, sdk = (int.from_bytes(image[i:i+4], "little") for i in (276, 280))
    ids = ", ".join(str(list(fields.get(k, "").encode())) for k in ("fn", "buf", "lo", "hi", "val", "idx"))
    style = ", ".join(str(flag).lower() for flag in flags)
    if "adjust" in fields:
        op = fields["adjust"]
        compound = str(fields["compound"]).lower()
        text = write_prelude(arithmetic=True) + f"""
open AnyProof.Flow
def layout : WriteLayout := .{layout}
def lang : ArrayLang := .{lang}
def names : FillNames := ⟨{ids}⟩
def style : StoreStyle := ⟨{style}, []⟩
def crate : Bytes := {list(crate)}
def stamp : Bytes := {list(stamp)}
set_option maxRecDepth 4096 in
theorem checkedArmUpdate :
    adjustAccept lang layout.mode .{op} {compound} [] names style {list(raw)}
      {list(symbol.encode())} {list(claim.encode())} {[list(rule.encode()) for rule in rules]} = true ∧
    armExport lang style.exported crate stamp = true ∧
    {list(image)} = machNamed (updateWords .{op} layout) (layout.symbol lang names.fn crate stamp) {minimum} {sdk} ∧
    updateMeaning .{op} layout lang := by
  exact ⟨by decide, by decide, by decide, updateAgreement _ _ _ (by decide)⟩
"""
        inventory = native_fill.WORD_LEMMAS | {"AnyProof.Flow.decodedRegisters", "checkedArmUpdate"} | {"AnyProof.Flow." + k for k in
            ("indexedTranslation", "adjustSimulation", "adjustAgreement", "rmw_interval",
             "rmw_leading", "rmw_slice", "rmw_iterator", "updateIteration", "updateLift",
             "updateBegin", "updateAgreement")}
        return text + "".join(f"#print axioms {key}\n" for key in sorted(inventory)), inventory
    text = write_prelude() + f"""
open AnyProof.Flow
def layout : WriteLayout := .{layout}
def lang : ArrayLang := .{lang}
def names : FillNames := ⟨{ids}⟩
def style : StoreStyle := ⟨{style}, []⟩
def crate : Bytes := {list(crate)}
def stamp : Bytes := {list(stamp)}
set_option maxRecDepth 4096 in
theorem checkedArmFill :
    storeAccept lang layout.mode [] names style {list(raw)}
      {list(symbol.encode())} {list(claim.encode())} {[list(rule.encode()) for rule in rules]} = true ∧
    armExport lang style.exported crate stamp = true ∧
    {list(image)} = machNamed layout.code (layout.symbol lang names.fn crate stamp) {minimum} {sdk} ∧
    indexedNativeMeaning lang layout.mode ∧ writeMeaning layout lang := by
  exact ⟨by decide, by decide, by decide, indexedNativeAgreement _ _, writeAgreement layout lang (by decide)⟩
"""
    inventory = {"checkedArmFill"} | {"AnyProof.Flow." + k for k in
        ("writeExact", "writeIteration", "writeLift", "writeBegin", "indexedTranslation", "fillLowering", "indexedNativeAgreement", "nativeFillSound", "writeAgreement")}
    return text + "".join(f"#print axioms {key}\n" for key in sorted(inventory)), inventory


def module(raw, image, lang, symbol, claim, rules):
    require(lang in LANG.values(), "Expected C, C++ or Rust.")
    fields, modifier, equation = array_sum.prepare(raw, lang, symbol, claim, rules)
    reverse = "reverse" in fields
    require(claim == equation and modifier == (lang == "rust"), "Expected an exported widening sum.")
    crate, stamp = rust_binding(image, fields["fn"]) if lang == "rust" else (b"", b"")
    minimum, sdk = (int.from_bytes(image[i:i+4], "little") for i in (276, 280))
    direct = not reverse and lang == "rust" and image[392:396] == bytes.fromhex("080080d2")
    parts = ["ArmFold", "MachObject"]
    layout, meaning, theorem = f"machImage .{lang}", f"armAgreement .{lang}", f"armSound .{lang}"
    if reverse:
        parts.extend(["ReverseArray", "ArmReverse"])
        rust = str(lang == "rust").lower()
        layout = f"machLayout (backCode {rust}) .{lang}"
        meaning, theorem = f"backAgreement .{lang}", f"backSound .{lang}"
    elif direct:
        parts.append("ArmDirect")
        layout, meaning, theorem = "machLayout sliceCode .rust", "sliceAgreement", "sliceSound"
    prelude = array_sum.array_prelude(*parts, fields=fields)
    ids = ", ".join(str(list(fields.get(k, "").encode())) for k in ("owner","fn","xs","count","acc","item"))
    inventory = {"AnyProof.Flow." + key for key in ("invariantSound", "indexedSound", "sumBounds",
                 "prefixSafe", "machineFold", "liftFold", "nativeUnique", "arraySound", "signedRead",
                 "widenExact", "plusExact", "minusExact", "bytesExact",
                 "armLoad", "armAdd", "armDec", "armPrefix", "armLoop", "armRun", "armSound")}
    if direct:
        inventory.update({"AnyProof.Flow.sliceLoop", "AnyProof.Flow.sliceSound"})
    if reverse:
        inventory.update({"AnyProof.Flow." + key for key in
                          ("reverseSound", "backIteration", "backSimulation", "backRun", "backSound")})
    inventory.add("checkedArmObject")
    text = prelude + f"""
open AnyProof.Flow
def inputNames : ArrayNames := ⟨{ids}⟩
set_option maxRecDepth 4096 in
theorem checkedArmObject :
    {array_sum.source_reader(fields)} {list(raw)} {list(symbol.encode())} {list(claim.encode())}
      {[list(rule.encode()) for rule in rules]} .{lang} inputNames {str(modifier).lower()} = true ∧
    armExport .{lang} {str(modifier).lower()} {list(crate)} {list(stamp)} = true ∧
    {list(image)} = {layout} inputNames.fn {list(crate)} {list(stamp)} {minimum} {sdk} ∧
    {meaning} := by
  exact ⟨by decide, by decide, by decide, {theorem}⟩
"""
    return text + "".join(f"#print axioms {key}\n" for key in sorted(inventory)), inventory


def check(db, path, object_file, symbol, claim, rules, inputs=None):
    """Withhold the combined result if either input changes or fails to check."""
    result = dict(status="proof_withheld", end_to_end="not established")
    try:
        require(symbol and claim and isinstance(rules, list), "Supply the exact symbol, claim and input rules.")
        suffix = Path(path).suffix
        require(suffix in LANG, "Expected C, C++ or Rust source.")
        lang = LANG[suffix]
        rules = list(rules)
        inputs = Inputs.capture(db, path) if inputs is None else inputs
        raw = read_local(db, path, suffix, 2048)
        image = read_local(db, object_file, ".o", 2048)
        result.update(path=path, object_file=object_file, sha256=digest(raw), object_sha256=digest(image),
                      symbol=symbol, language=lang, claim=claim, requires=rules)
        from . import arm_call, array_call, array_chain
        paired = array_call.matches(raw, lang)
        forwarding = paired and not array_call.is_helper(raw, symbol)
        source = inputs.source(db, path, symbol, claim, rules)
        if source.get("category") == "unsafe_element_range":
            require(source.get("sha256") == digest(raw) and source.get("language") == lang
                    and source.get("claim") == claim and source.get("requires") == rules,
                    "Source changed before checking the arithmetic example.")
            inputs.validate(db, path)
            return dict(source, binary_check="not attempted")
        formats = (array_sum.FORMAT, native_fill.FORMAT, native_fill.ADJUST_FORMAT)
        if paired:
            formats = (array_call.FORMAT, array_chain.FORMAT) if forwarding else ("anyproof-lean-array-helper-v1",)
        require(source.get("status") == "kernel_checked" and source.get("sha256") == digest(raw)
                and source.get("language") == lang and source["proof"]["format"] in formats,
                source.get("reason") or "Expected a supported widening sum or array update.")
        adjusting = paired or source["proof"]["format"] == native_fill.ADJUST_FORMAT
        filling = adjusting or source["proof"]["format"] == native_fill.FORMAT
        if paired:
            require(source.get("symbol") == symbol and source.get("claim") == claim
                    and source.get("requires") == rules, "Changed array entry or domain.")
            if not forwarding:
                native_fill.machine_domain(source, raw, lang, symbol, rules, result)
            result["domain_proof"] = source["proof"]
            text, inventory = arm_call.module(raw, image, lang, symbol, claim)
        else:
            if adjusting:
                rules = native_fill.machine_domain(source, raw, lang, symbol, rules, result)
            generate = write_module if filling else module
            text, inventory = generate(raw, image, lang, symbol, claim, rules)
        axioms = kernel.check_lean_module(text, inventory)
        require(read_local(db, path, suffix, 2048) == raw
                and read_local(db, object_file, ".o", 2048) == image, "Source or object changed during checking.")
        inputs.validate(db, path)
        scope = (array_sum.SCOPE[lang] + (array_sum.POINTER if lang != "rust" else "") +
                 "Lean checked equal results under restricted source and ARM64 instruction semantics for this "
                 "exact Mach-O object. Lean checked 32-bit sign extension, 64-bit register arithmetic, "
                 "base-relative offsets and counter updates against the source bounds. Assumes a stable readable array, nonwrapping addresses, x0 base and "
                 "w1 count (Rust x1 length), x0 return, correct instruction definitions and Lean kernel. "
                 "Excludes compiler provenance, linking, runtime, hardware and resource failures.")
        if filling:
            abi = ("Rust x0 base, x1 slice length and w2 value. Slice bytes fit isize. " if lang == "rust"
                   else "C ABI x0 base, signed w1/w2 bounds and w3 value (prefix w1 count and w2 value). "
                   + native_fill.POINTER)
            if {"checkedGuardStore", "checkedGuardUpdate"} & inventory:
                abi = ("Rust x0 base, x1 length, x2 start, x3 stop and w4 value for intervals, "
                       "x2 stop and w3 value for prefixes. Slice bytes fit isize. "
                       "Under the listed bounds execution returns without entering the panic block. ")
            if paired:
                abi += ("Two exported functions with equivalent inlined loops. Both bodies and entry offsets "
                        "are checked. The listed domain applies only to the selected entry. ")
            if adjusting:
                abi += ("Signed 32-bit elements and operand. Each selected result must fit under the listed "
                        "input condition. The model groups each exact load, arithmetic and store triple into "
                        "one transition. It checks the register fields and executes 32-bit word arithmetic. ")
            scope = (abi + "Lean checked equal final arrays under restricted source and ARM64 semantics. "
                     "Assumes exclusive aligned writable memory, nonwrapping addresses, standard operations, "
                     "unchanged preprocessing, correct instruction definitions and Lean kernel. "
                     "Excludes compiler provenance, linking, runtime, hardware and resource failures.")
        return dict(result, status="kernel_checked", scope=scope, proof=dict(
            format=("anyproof-arm64-mach-caller-v1" if forwarding else
                    "anyproof-arm64-mach-helper-v1" if paired else
                    "anyproof-arm64-mach-adjust-v1" if adjusting else
                    "anyproof-arm64-mach-fill-v1" if filling else "anyproof-arm64-mach-fold-v2"),
            theorem=text, theorem_sha256=digest(text.encode()),
            prover="Lean 4", axioms=axioms, trusted_boundary=scope))
    except (ValueError, TypeError, OSError, KeyError, ImportError, RecursionError, OverflowError) as exc:
        result.pop("domain_proof", None)
        result.pop("derived_requires", None)
        result.update(reason=str(exc)[:260], next_step="Check the source and object match. Use an ARM64 macOS sum, update or "
                      "two supported inlined update loops without vectorization, unrolling or debug sections.")
        return result
