"""Read-only certificate for a specific Java declaration and supplied class file."""

from pathlib import Path
import re

from . import array_sum, index_step, kernel, native_fill
from .core import digest, require
from .compiled_inputs import Inputs


def read_local(db, path, suffix, limit):
    name = db.relative(path)
    file = db.root / name
    require(file.suffix == suffix and file.is_file(), f"Expected a regular project {suffix} file.")
    with file.open("rb") as stream:
        raw = stream.read(limit + 1)
    require(0 < len(raw) <= limit, f"Unsupported {suffix} file size.")
    return raw


def module(raw, image, symbol, claim, rules):
    fields, modifier, equation = array_sum.prepare(raw, "java", symbol, claim, rules)
    reverse = "reverse" in fields
    require(claim == equation, "Supply the exact mathematical sum claim.")
    direct = fields.get("traversal")
    parts = ["JvmClass", "JvmArray"]
    decoder, code, meaning, theorem = "decodeJava", "jvmCode", "JVMCorrespondence", "jvmAgreement"
    if reverse:
        parts.extend(["ReverseArray", "JvmReverse"])
        decoder = "decodeLayout false (some .reverseWhile)"
        code, meaning, theorem = "reverseCode", "ReverseCorrespondence", "reverseAgreement"
    elif direct:
        parts.append("JvmDirect")
        layout = "forwardWhile" if direct[0] else "forwardFor"
        decoder = f"decodeLayout false (some .{layout})"
        code, meaning, theorem = "directCode", "DirectCorrespondence", "directAgreement"
    prelude = array_sum.array_prelude(*parts, fields=fields)
    ids = ", ".join(str(list(fields.get(k, "").encode())) for k in ("owner","fn","xs","count","acc","item"))
    inventory = {"AnyProof.Flow." + key for key in ("invariantSound", "indexedSound", "sumBounds",
                 "prefixSafe", "machineFold", "liftFold", "nativeUnique", "arraySound",
                 "addLast", "jvmRun", "jvmSound", "jvmAgreement")}
    if direct:
        inventory.update({"AnyProof.Flow.directRun", "AnyProof.Flow.directAgreement"})
    if reverse:
        inventory.update({"AnyProof.Flow.reverseSound", "AnyProof.Flow.reverseSimulation",
                          "AnyProof.Flow.reverseAgreement"})
    inventory.add("checkedJavaClass")
    text = prelude + f"""
open AnyProof.Flow
def inputNames : ArrayNames := ⟨{ids}⟩
set_option maxRecDepth 4096 in
theorem checkedJavaClass :
    {array_sum.source_reader(fields)} {list(raw)} {list(symbol.encode())} {list(claim.encode())}
      {[list(rule.encode()) for rule in rules]} .java inputNames {str(modifier).lower()} = true ∧
    {decoder} {list(image)} inputNames {str(modifier).lower()} = some {code} ∧
    {meaning} := by
  exact ⟨by decide, by decide, {theorem}⟩
"""
    return text + "".join(f"#print axioms {key}\n" for key in sorted(inventory)), inventory


def index_module(raw, image, symbol, claim, rules, source):
    """Extend only a freshly reconstructed source proof. Never accept supplied Lean text."""
    owner, fn = symbol.split(".")
    param, = source["parameters"]
    exact = claim.startswith("2 * result") or claim.endswith(" / 2")
    clip = "true" if "max((" in claim else "false"
    program = "⟨.lit 0,.x⟩"
    arg = list(param.encode())
    names = [arg]
    binding = (f"exactIndexClaim {names} {arg} {str(claim.startswith('result')).lower()}" if exact
               else f"indexClaim {names} [48] {arg} {clip} true")
    domain = [list(rule.encode()) for rule in rules]
    outcome = "2 * r = x * (x - 1)" if exact else f"r = triangle (if {clip} then max x 0 else x)"
    transfer = """  have sourcePost := valid.2 Unit Unit () []
  rw [branchValueAgreement valid.1.1, branchValueAgreement valid.1.2.1] at sourcePost
  refine ⟨equiv, total.1, ?_⟩
  intro r exec
  exact sourcePost.2 _ ((equiv Unit Unit () [] r).mpr exec)""" if exact else "  exact ⟨equiv,total⟩"
    args = f"{list(owner.encode())} {list(fn.encode())}"
    modules = Path(__file__).parent
    text = source["theorem"]
    inventory = set(re.findall(r"^#print axioms ([\w.]+)$", text, re.M))
    text += """
namespace AnyProof.Flow
abbrev Bytes := List Nat
def ascii (s : String) : Bytes := s.toList.map Char.toNat
structure ArrayNames where
  owner : Bytes
  fn : Bytes
  xs : Bytes
  count : Bytes
  acc : Bytes
  item : Bytes
end AnyProof.Flow
"""
    assigned = b"+=" not in raw
    reader = "readAssignedIndex" if assigned else "readIndexLoop"
    if not assigned:
        text += (modules / "AssignmentTokens.lean").read_text(encoding="utf8")
    for name in ("JvmClass", "JvmIndex"):
        text += (modules / (name + ".lean")).read_text(encoding="utf8")
    text += f"""
open AnyProof.Flow
def javaSource : Bytes := {list(raw)}
def javaImage : Bytes := {list(image)}
set_option maxRecDepth 4096 in
theorem checkedIndexClass :
    {reader} .java {args} javaSource = some ({names},{program}) ∧
    readIndexClass javaSource javaImage {args} = some indexCode ∧
    {binding} = some ({list(claim.encode())},{program}) ∧
    rules = {domain} ∧ (∃ x y z, textRequires true {names} rules x y z) ∧
    ∀ x y z, textRequires true {names} rules x y z →
      IndexEquivalent x ∧ Total (indexStep indexCode x) (0,0,0,[]) (fun r => {outcome}) := by
  have parsed : {reader} .java {args} javaSource = some ({names},{program}) := rfl
  refine ⟨parsed, by decide, ?_⟩
  obtain ⟨ns,p,read,bound,feasible,ok⟩ := checkedIndexSum
  have eq := Option.some.inj (read.symm.trans parsed)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ⟨bound,rfl,feasible,?_⟩
  intro x y z hx
  have valid := ok x y z hx
  obtain ⟨equiv,total⟩ := indexAgreement valid{".1" if exact else ""}
{transfer}
"""
    extra = {"checkedIndexClass", "AnyProof.Flow.indexAgreement", "AnyProof.Flow.liftIndex",
             "AnyProof.Flow.nativeUnique"}
    return text + "".join(f"#print axioms {key}\n" for key in sorted(extra)), inventory | extra


def adjustment_blocks(layout, op, compound):
    """Propose instruction bytes and proof steps. Lean checks every transition."""
    # Header, element index load, value load, increment slot, locals at the
    # loop head, and the number of instructions before the comparison.
    header, index, value, slot, locals_, tests = {
        "cached": ([3,61,42,190,62,28,29], [28], 27, 2, "array,val v,idx i,idx hi", 2),
        "live": ([3,61,28,42,190], [28], 27, 2, "array,val v,idx i", 3),
        "leading": ([3,62,29,27], [29], 28, 3, "array,idx hi,val v,idx i", 2),
        "interval": ([27,54,4,21,4,28], [21,4], 29, 4, "array,idx lo,idx hi,val v,idx i", 2),
    }[layout]
    entry = {"cached": 5, "live": 2, "leading": 2, "interval": 3}[layout]
    branch = len(header)
    target = [42, *index]
    duplicate = [92] if compound else target
    load = branch + 3 + len(target) + len(duplicate)
    store = load + 3
    back = store + 4
    end = back + 3
    code = [*header, 162, 0, end-branch, *target, *duplicate, 46, value,
            {"add": 96, "sub": 100, "mul": 104}[op], 79, 132, slot, 1, 167, 255, 256+entry-back, 177]

    def chain(steps, last):
        for step in reversed(steps):
            last = f"(.more {step} {last})"
        return last

    def hole(pc, xs="xs", local=locals_, stack=""):
        return f"(t := ({pc},{xs},[{local}],[{stack}])) ?_"

    init = {"interval": "", "leading": "have zero : lo = 0 := dom.2.2\n    subst lo",
            "live": "have zero : lo = 0 := dom.2.2.1\n    subst lo",
            "cached": "have zero : lo = 0 := dom.2.2.1\n    have size : hi = xs.length := dom.2.2.2\n    subst lo\n    subst hi"}[layout]
    initial = chain(["rfl"] * (5 if layout == "cached" else 2), "run")
    branch_steps = ["rfl"] * tests
    finish = chain(branch_steps + [hole(end)], "(.exit rfl)")
    limit = "xs.length" if layout == "live" else "hi"
    rewrite = "len rfl, " if layout == "live" else ""
    update = f"xs.set i (applyWords .{op} (BitVec.ofInt 32 x) (BitVec.ofInt 32 v)).toInt"
    next_locals = locals_.replace("idx i", "idx (i+1)")
    iteration = chain(branch_steps + [hole(branch+3)] + ["rfl"] * (3 if compound else 4)
                      + [hole(load+1, stack="val x,idx i,array"), "rfl", "rfl",
                         hole(store+1, update), hole(back, update, next_locals), "rfl"], "run")
    return f"""
open Cell
def jCode : Bytes := {code}
theorem checkedBlocks : JAdjustBlocks layout .{op} jCode := by
  constructor
  · intro lo hi v xs out dom run
    {init}
    exact {initial}
  · intro lo hi i v xs len done
    refine {finish}
    change some (Sum.inl ({branch} + (if i < {limit} then 3 else {end-branch}),xs,_,[])) = _
    rw [{rewrite}if_neg done]
  · intro lo hi i v xs out x len go width valid read run
    rw [← wordAdjustment] at run
    refine {iteration}
    · change some (Sum.inl ({branch} + (if i < {limit} then 3 else {end-branch}),xs,_,[])) = _
      rw [{rewrite}if_pos go]
    · change (xs[i]?.bind fun n => some (Sum.inl ({load+1},xs,[{locals_}],[val n,idx i,array]))) = _
      rw [read]
      rfl
    · change (if i < xs.length then some (Sum.inl ({store+1},{update},[{locals_}],[])) else none) = _
      rw [if_pos valid]
    · change (if i < 2147483647 then some (Sum.inl ({back},{update},[{next_locals}],[])) else none) = _
      rw [if_pos width]
"""


def store_reader(image, named=False):
    """Choose a closed Lean reader. Both validate the full image and exact code bytes."""
    root = Path(__file__).parent
    stores = (root / "JvmFill.lean").read_text(encoding="utf8")
    if not named and not any(tag in image for tag in (b"LineNumberTable", b"LocalVariableTable", b"SourceFile", b"MethodParameters")):
        return stores, "owner names.fn", "style.exported style.conditional style.utility"
    debug = (root / "JvmStoreDebug.lean").read_text(encoding="utf8")
    if named:
        # Keep existing unnamed certificates byte-identical. Only specialize
        # trusted Lean declarations, never splice source identifiers as code.
        for old, new in (
            ("(style : StoreStyle) : Option Bytes := do",
             "(style : StoreStyle) (pkg : List Bytes) (pub : Bool) : Option Bytes := do\n"
             "  let internalName := List.intercalate [47] (pkg ++ [owner])"),
            ("then 49 else 32", "then 49 else if pub then 33 else 32"),
            ("then 2 else 0", "then 2 else if pub then 1 else 0"),
            ("readClass p self == some owner", "readClass p self == some internalName"),
            ("[76] ++ owner ++ [59]", "[76] ++ internalName ++ [59]"),
        ):
            require(debug.count(old) == 1, "Unexpected Java class reader template.")
            debug = debug.replace(old, new)
    stores = stores[:stores.index("/- Closed javac")] + debug + stores[stores.index("def decodeFill"):]
    return stores, "owner names", "style declaredPackage publicClass" if named else "style"


def adjustment_module(raw, image, symbol, claim, rules, fields, layout, ids, style, cache, owner):
    root = Path(__file__).parent
    pool = (root / "JvmClass.lean").read_text(encoding="utf8")
    prefix, source = native_fill.java_owner(fields, raw)
    stores, binding, options = store_reader(image, bool(prefix))
    binary = str(list(image)).replace(" ", "") if prefix else str(list(image))
    op, compound = fields["adjust"], fields["compound"]
    aug = str(compound).lower()
    prelude = "\n".join([
        native_fill.source_prelude(), (root / "IndexedArithmetic.lean").read_text(encoding="utf8"),
        pool[:pool.index("inductive DirectLayout")], "end AnyProof.Flow",
        stores[:stores.index("theorem fillBranch")], "end AnyProof.Flow",
        native_fill.compiled_words(), (root / "JvmAdjust.lean").read_text(encoding="utf8"),
    ])
    text = prelude + prefix + f"""
open AnyProof.Flow
def layout : FillLayout := .{layout}
def names : FillNames := ⟨{ids}⟩
def style : StoreStyle := ⟨{style}, {cache}⟩
def owner : Bytes := {owner}
{adjustment_blocks(layout, op, compound)}
set_option maxRecDepth 4096 in
theorem checkedAdjustClass :
    adjustAccept .java layout.mode .{op} {aug} owner names style {source}
      {list(symbol.encode())} {list(claim.encode())} {[list(rule.encode()) for rule in rules]} = true ∧
    decodeStore 4 (extraBytes layout {aug}) layout {binary} {binding}
      {options} = some jCode ∧
    JAdjustMeaning layout .{op} jCode := by
  exact ⟨by decide, by decide, adjustJAgreement checkedBlocks⟩
"""
    inventory = native_fill.WORD_LEMMAS | {"checkedAdjustClass", "checkedBlocks"} | {"AnyProof.Flow." + k for k in
        ("adjustJLift", "adjustJAgreement", "indexedTranslation", "adjustSimulation", "adjustAgreement")}
    return text + "".join(f"#print axioms {key}\n" for key in sorted(inventory)), inventory


def fill_module(raw, image, symbol, claim, rules):
    """Bind both readers to one method, parameter order and update domain."""
    fields, mode, flags, _, _ = native_fill.prepare(raw, "java", symbol, claim, rules)
    layout = ("cached" if "cache" in fields else "live") if mode == "whole" else mode
    ids = ", ".join(str(list(fields.get(k, "").encode())) for k in ("fn", "buf", "lo", "hi", "val", "idx"))
    style = ", ".join(str(flag).lower() for flag in flags)
    owner = list(fields["owner"].encode())
    cache = list(fields.get("cache", "").encode())
    if "adjust" in fields:
        return adjustment_module(raw, image, symbol, claim, rules, fields, layout, ids, style, cache, owner)
    # Keep the standalone proof within the checker limit. Include complete
    # shared declarations, omitting the CPython machine and JVM sum readers.
    root = Path(__file__).parent
    pool = (root / "JvmClass.lean").read_text(encoding="utf8")
    prefix, source = native_fill.java_owner(fields, raw)
    stores, binding, options = store_reader(image, bool(prefix))
    binary = str(list(image)).replace(" ", "") if prefix else str(list(image))
    prelude = "\n".join([
        native_fill.source_prelude(),
        pool[:pool.index("inductive DirectLayout")],
        "end AnyProof.Flow",
        stores,
    ])
    text = prelude + prefix + f"""
open AnyProof.Flow
def layout : FillLayout := .{layout}
def names : FillNames := ⟨{ids}⟩
def style : StoreStyle := ⟨{style}, {cache}⟩
def owner : Bytes := {owner}
set_option maxRecDepth 4096 in
theorem checkedFillClass :
    storeAccept .java layout.mode owner names style {source}
      {list(symbol.encode())} {list(claim.encode())} {[list(rule.encode()) for rule in rules]} = true ∧
    decodeFill layout {binary} {binding} {options} = some layout.code ∧
    indexedNativeMeaning .java layout.mode ∧ FillClassMeaning layout := by
  exact ⟨by decide, by decide, indexedNativeAgreement _ _, fillAgreement layout⟩
"""
    inventory = {"checkedFillClass"} | {"AnyProof.Flow." + k for k in
        ("fillBranch", "fillIteration", "fillLift", "indexedTranslation", "fillLowering", "indexedNativeAgreement", "nativeFillSound", "fillAgreement")}
    return text + "".join(f"#print axioms {key}\n" for key in sorted(inventory)), inventory


def check(db, path, class_file, symbol, claim, rules, inputs=None):
    """Require both checks. Never fall back to the source-only result."""
    result = dict(status="proof_withheld", end_to_end="not established")
    try:
        require(symbol and claim and isinstance(rules, list), "Supply the exact symbol, claim and input rules.")
        rules = list(rules)
        inputs = Inputs.capture(db, path) if inputs is None else inputs
        raw = read_local(db, path, ".java", 2048)
        image = read_local(db, class_file, ".class", 4096)
        result.update(path=path, class_file=class_file, sha256=digest(raw), class_sha256=digest(image),
                      symbol=symbol, language="java", claim=claim, requires=rules)
        from . import array_call, array_chain, jvm_call
        paired = array_call.matches(raw, "java")
        forwarding = paired and not array_call.is_helper(raw, symbol)
        source = inputs.source(db, path, symbol, claim, rules)
        if source.get("category") == "unsafe_element_range":
            require(source.get("sha256") == digest(raw) and source.get("language") == "java"
                    and source.get("claim") == claim and source.get("requires") == rules,
                    "Source changed before checking the arithmetic example.")
            inputs.validate(db, path)
            return dict(source, binary_check="not attempted")
        helper_format = "anyproof-lean-array-helper-v1"
        formats = (array_sum.FORMAT, index_step.FORMAT, native_fill.FORMAT, native_fill.ADJUST_FORMAT)
        if paired:
            formats = (array_call.FORMAT, array_chain.FORMAT) if forwarding else (helper_format,)
        require(source.get("status") == "kernel_checked" and source.get("sha256") == digest(raw)
                and source["proof"]["format"] in formats,
                source.get("reason") or "Expected a supported Java array update, array sum or index sum.")
        indexed = source["proof"]["format"] == index_step.FORMAT
        adjusting = source["proof"]["format"] in (native_fill.ADJUST_FORMAT, helper_format)
        filling = adjusting or source["proof"]["format"] == native_fill.FORMAT
        if adjusting:
            machine_rules = native_fill.machine_domain(source, raw, "java", symbol, rules, result)
            if not paired:
                rules = machine_rules
        if paired:
            require(source.get("claim") == claim and source.get("requires") == rules
                    and source.get("symbol") == symbol, "Changed Java method intent.")
            result["domain_proof"] = source["proof"]
            text, inventory = jvm_call.module(raw, image, symbol, claim)
        elif filling:
            text, inventory = fill_module(raw, image, symbol, claim, rules)
        elif indexed:
            text, inventory = index_module(raw, image, symbol, claim, rules, source["proof"])
        else:
            text, inventory = module(raw, image, symbol, claim, rules)
        axioms = kernel.check_lean_module(text, inventory)
        require(read_local(db, path, ".java", 2048) == raw
                and read_local(db, class_file, ".class", 4096) == image, "Source or class changed during checking.")
        domain = "Signed Java int index sum under the listed input rules." if indexed else "Non-null stable Java int array."
        inputs.validate(db, path)
        if forwarding:
            domain = ("One positional static array call under the source proof's signed bounds. "
                      "The checked branch either leaves the array unchanged or invokes the matched helper. "
                      "Assumes exclusive access, a non-null int array and stable class resolution.")
        elif filling:
            domain = ("Exclusive access to a non-null int[] under the listed bounds. "
                      "The final array contents agree, including elements outside the written range.")
        if adjusting:
            domain += (" JVM arithmetic operates on 32-bit words. Each result must fit a signed 32-bit"
                       " integer under the stated input rule.")
        scope = (domain + " Lean checked the exact class image and equal results under "
                 "restricted Java source and JVM instruction semantics. Assumes class loading, verification, "
                 "the runtime and the Lean kernel. Excludes initialization, exceptions external to the method, "
                 "instrumentation and resource failures. No class was loaded or executed.")
        return dict(result, status="kernel_checked", scope=scope, proof=dict(
            format=("anyproof-java-class-call-v1" if forwarding else
                    "anyproof-java-class-helper-v1" if paired else
                    "anyproof-java-class-adjust-v1" if adjusting else
                    "anyproof-java-class-fill-v1" if filling else
                    "anyproof-java-class-index-v2" if indexed else "anyproof-java-class-fold-v1"),
            theorem=text, theorem_sha256=digest(text.encode()),
            prover="Lean 4", axioms=axioms, trusted_boundary=scope))
    except (ValueError, TypeError, OSError, KeyError, ImportError, RecursionError, OverflowError) as exc:
        result.pop("domain_proof", None)
        result.pop("derived_requires", None)
        result.update(reason=str(exc)[:260], next_step="Check the class and source match. The supported layout "
                      "uses a standalone javac array update, one forwarding call or a sum. Try --release 17 -proc:none -g:none.")
        return result
