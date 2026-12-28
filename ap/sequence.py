"""Infer and independently check exact integer folds over stable Python lists."""
import ast
from pathlib import Path
import sys

from . import affine_certificate, kernel
from .core import digest, require

FORMAT = "anyproof-lean-sequence-sum-v1"
FRAME = "anyproof-lean-sequence-frame-v1"
SCOPE = ("Exact built-in list of exact built-in integers, fixed built-in type, all, list, int, sum, len and range, no mutation "
         "during traversal. Assumes CPython 3.12, the source and opcode models, compiler, runtime and "
         "Lean kernel. Runtime object classification into exact built-in type tags is assumed. "
         "Excludes module initialization, tracing, resource exhaustion and interrupts.")


def matches(raw, lang):
    return (lang == "python" and 0 < len(raw) <= 2048 and b"list[int]" in raw
            and (b"for " in raw or b"while " in raw))


def inspect_loop(raw, symbol):
    require(matches(raw, "python") and raw.isascii() and sys.implementation.name == "cpython"
            and sys.version_info[:2] == (3, 12), "Sequence proofs require a small CPython 3.12 function.")
    tree, compiled = affine_certificate.checked_compilation(raw, "<sequence>")
    require(len(tree.body) == 1 and isinstance(tree.body[0], ast.FunctionDef)
            and tree.body[0].name == symbol, "Expected one typed list traversal.")
    fn = tree.body[0]
    code = kernel.definition_bindings(compiled, tree).get(symbol)
    require(code and code.co_argcount == 1 and code.co_nlocals == 3 and not code.co_exceptiontable
            and not code.co_cellvars and not code.co_freevars and len(code.co_code) <= 256
            and (code.co_consts[0] is None or type(code.co_consts[0]) is str)
            and all(type(x) is int and x in (0, 1) for x in code.co_consts[1:]),
            "Unsupported traversal locals, exceptions or constants.")
    xs, acc, i = code.co_varnames
    require(all(name.isascii() and name.isidentifier() for name in (symbol, xs, acc, i))
            and len({symbol, xs, acc, i}) == 4 and
            "result" not in {symbol, xs, i} and
            not {symbol, xs, acc, i}.intersection({"len","range","sum","list","int","type","all"}),
            "Ambiguous traversal bindings.")
    annotated = fn.returns is not None
    head = f"def {symbol}({xs}: list[int])" + (" -> int" if annotated else "") + ":\n    "
    doc = code.co_consts[0]
    if doc is not None:
        require(all(ch == "\n" or ch.isprintable() and ch not in ('"', chr(92)) for ch in doc),
                "Expected an unescaped, complete documentation string.")
        head += '"""' + doc + '"""\n    '
    head += f"{acc} = 0\n    "
    forms = {
        "each": f"for {i} in {xs}:\n        {acc} += {i}",
        "indexedFor": f"for {i} in range(len({xs})):\n        {acc} += {xs}[{i}]",
        "indexedWhile": f"{i} = 0\n    while {i} < len({xs}):\n        {acc} += {xs}[{i}]\n        {i} += 1",
    }
    for truth in (False, True):
        test = i if truth else f"{i} > 0"
        for sub, dec in enumerate((f"{i} -= 1", f"{i} = {i} - 1")):
            for add, update in enumerate((f"{acc} += ", f"{acc} = {acc} + ")):
                forms[truth, bool(sub), bool(add)] = (
                    f"{i} = len({xs})\n    while {test}:\n        {dec}\n        {update}{xs}[{i}]")
    mode = next((style for style, body in forms.items()
                 if raw.removesuffix(b"\n") == (head + body + f"\n    return {acc}").encode()), None)
    require(mode is not None, "Expected a complete integer sum with one list traversal.")
    require(acc != "result" or isinstance(mode, tuple), "Unsupported forward accumulator binding.")
    return code, mode, annotated, f"result == sum({xs})"


def domain(xs):
    return f"type({xs}) is list and all(type(x) is int for x in {xs})"


def validate(xs, claim, rules, mode=None):
    # A closed two-clause spelling, independently reconstructed by Lean.
    stable = [f"{xs} is a built-in list whose elements are all exact built-in integers",
              f"{xs} is not modified by anything else during the call"]
    require(rules in ([], [domain(xs)]) or (isinstance(mode, tuple) and rules == stable),
            "Input scope not established. This model requires an exact built-in list of exact integers. "
            "isinstance allows subclasses. Review the requirement separately.")
    require(claim in (f"result == sum({xs})", f"len({xs}) != 0 or result == 0",
                      "No side effects", "No exceptions for valid inputs"), "Unsupported list traversal claim.")


def traversal_module(raw, symbol, claim, code, mode, annotated, rules=()):
    root = Path(__file__).parent
    prelude = "\n".join((root / f"{part}.lean").read_text(encoding="utf8")
                        for part in ("Invariant", "SequenceLoop", "SequenceSource"))
    names = [list(n.encode()) for n in code.co_names]
    ids = " ".join(str(list(n.encode())) for n in (symbol, *code.co_varnames))
    constants = ",".join("none" if n is None or type(n) is str else f"some ({n} : Int)" for n in code.co_consts)
    words = list(zip(code.co_code[::2], code.co_code[1::2], strict=True))
    inventory = {"AnyProof.Flow." + n for n in ("invariantSound", "indexedSound", "sumFold", "sumSound")}
    inventory.add("checkedSequence")
    prelude += "\n" + (root / "IteratorMachine.lean").read_text(encoding="utf8")
    inventory.update("AnyProof.Flow." + n for n in ("iteratorRun", "uniqueExecution", "machineSound"))
    if isinstance(mode, tuple):
        prelude += "\n" + "\n".join((root / f"{part}.lean").read_text(encoding="utf8")
                                   for part in ("IndexedMachine", "SequenceDetails", "PythonReverse"))
        inventory.update("AnyProof.Flow." + n for n in (
            "descendingRun", "descendingSum", "downSimulation", "downAgreement",
            "downFrameFold", "downFrameSound", "downSound"))
        flags = " ".join(str(flag).lower() for flag in mode)
        doc = code.co_consts[0]
        literal = "none" if doc is None else f"(some {list(doc.encode())})"
        text = prelude + f"""
open AnyProof.Flow
set_option maxRecDepth 4096 in
theorem checkedSequence :
    downAccept {list(raw)} {ids} {list(claim.encode())} {str(annotated).lower()} {flags}
      {names} [{constants}] {words} {literal} {[list(r.encode()) for r in rules]} = true ∧
    downCorrespondence {words} {names} := by
  exact ⟨by decide, downSound {flags}⟩
"""
        return text + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory
    if mode == "each":
        execution = f" ∧\n    ∀ xs : List Int, Total (machine {words} xs) (0,none,none,[]) (fun r => r = xs.sum)"
        opening, closing = "⟨", ", machineSound⟩"
    else:
        prelude += "\n" + (root / "IndexedMachine.lean").read_text(encoding="utf8")
        inventory.update("AnyProof.Flow." + n for n in ("rangeRun", "rangeSound", "whileRun", "whileSound"))
        execution = (f" ∧\n    ∀ xs : List Int, Total (indexStep {words} {names} xs) "
                     "(0,none,none,[]) (fun r => r = xs.sum)")
        opening, closing = "⟨", ", rangeSound⟩" if mode == "indexedFor" else ", whileSound⟩"
    doc = code.co_consts[0]
    if doc is not None or rules or claim != f"result == sum({code.co_varnames[0]})":
        prelude += "\n" + (root / "SequenceDetails.lean").read_text(encoding="utf8")
        inventory.update({"AnyProof.Flow.detailedSound", "AnyProof.Flow.foldFrame"})
        literal = "none" if doc is None else f"(some {list(doc.encode())})"
        text = prelude + f"""
open AnyProof.Flow
set_option maxRecDepth 4096 in
theorem checkedSequence :
    detailContract {list(raw)} {ids} {list(claim.encode())} .{mode} {str(annotated).lower()}
      {names} [{constants}] {words} {literal} {[list(r.encode()) for r in rules]}{execution} := by
  exact {opening}⟨by decide, by decide, by decide, by decide, detailedSound⟩{closing}
"""
        return text + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory
    text = prelude + f"""
open AnyProof.Flow
set_option maxRecDepth 4096 in
theorem checkedSequence :
    sequenceContract {list(raw)} {ids} {list(claim.encode())} .{mode} {str(annotated).lower()}
      {names} [{constants}] {words}{execution} := by
  exact {opening}⟨by decide, sumSound⟩{closing}
"""
    return text + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory


def step_expression(code, mode):
    """Use the same decoded step in the universal theorem and concrete applications."""
    words = list(zip(code.co_code[::2], code.co_code[1::2], strict=True))
    names = [list(n.encode()) for n in code.co_names]
    if mode == "each":
        step = f"machine {words} xs"
    elif isinstance(mode, tuple):
        step = f"downStep (List.map integerWord {words}) {names} xs"
    else:
        step = f"indexStep {words} {names} xs"
    return step


def module(raw, symbol, claim, code, mode, annotated, rules=()):
    """Lift execution from mathematical integer lists to the exact tagged domain."""
    text, inventory = traversal_module(raw, symbol, claim, code, mode, annotated, rules)
    ids = [list(n.encode()) for n in (symbol, *code.co_varnames)]
    step = step_expression(code, mode)
    execution = "fun xs => (checkedSequence.2 xs).2.1" if isinstance(mode, tuple) else "checkedSequence.2"
    rule = domain(code.co_varnames[0])
    text += Path(__file__).with_name("SequenceDomain.lean").read_text(encoding="utf8")
    text += f"""
set_option maxRecDepth 4096 in
theorem checkedSequenceDomain :
    domainBinding {ids} {ids[1]} {list(rule.encode())} = true ∧
    ∀ arg, exactArgument arg ↔ ∃ xs, readArgument arg = some xs ∧
      Total ({step}) (0,none,none,[]) (fun r => r = xs.sum) := by
  exact ⟨by decide, liftExact _ ({execution})⟩
"""
    additional = {"checkedSequenceDomain", "AnyProof.Flow.argumentExact", "AnyProof.Flow.integerRoundTrip",
                  "AnyProof.Flow.liftExact"}
    return text+"".join(f"#print axioms {n}\n" for n in sorted(additional)), inventory | additional


def prove(raw, symbol, claim, rules, replay):
    from . import fill
    if fill.matches(raw):
        return fill.prove(raw, symbol, claim, rules, replay)
    code, mode, annotated, expected = inspect_loop(raw, symbol)
    validate(code.co_varnames[0], claim, rules, mode)
    statement, inventory = module(raw, symbol, claim, code, mode, annotated, rules)
    kind = FRAME if claim in ("No side effects", "No exceptions for valid inputs") else FORMAT
    full_hash = digest(statement.encode())
    receipt_text = statement
    fields = dict(format=kind, parameters=[code.co_varnames[0]], theorem_sha256=full_hash)
    header = dict(status="kernel_checked", sha256=digest(raw), symbol=symbol, claim=claim, requires=rules, language="python")
    if replay is not None:
        require(isinstance(replay, dict) and all(replay.get(k) == v for k,v in header.items()),
                "Changed sequence claim or input.")
        supplied = replay.get("proof")
        if isinstance(supplied, dict) and supplied.get("theorem_sha256") != full_hash:
            # Legacy receipts identify the original traversal prefix. Always recheck
            # the stronger module, including the current input-domain theorem.
            receipt_text, _ = traversal_module(raw, symbol, claim, code, mode, annotated, rules)
            require(statement.startswith(receipt_text), "Changed traversal prefix.")
            fields["theorem_sha256"] = digest(receipt_text.encode())
        require(isinstance(supplied, dict) and all(supplied.get(k) == v for k,v in fields.items())
                and supplied.get("domain_theorem_sha256", full_hash) == full_hash
                and supplied.get("input_domain", domain(code.co_varnames[0])) == domain(code.co_varnames[0])
                and supplied.get("theorem", receipt_text) == receipt_text, "Changed traversal certificate.")
    axioms = kernel.check_lean_module(statement, inventory)
    proof = dict(**fields, theorem=receipt_text, axioms=axioms, prover="Lean 4", trusted_boundary=SCOPE,
                 domain_theorem_sha256=full_hash,
                 input_domain=domain(code.co_varnames[0]),
                 input_check="Lean checked exact type tags and integer-list conversion. Runtime inputs are unchecked.",
                 source_check=("Lean matched the declaration and proved total execution of the supplied words "
                               "in the direct list iterator machine." if mode == "each" else
                               "Lean matched the declaration and proved total execution with checked list indexing."),
                 contract_check=("The counter decreases before each read. The suffix sum is exact and the input is preserved."
                                 if isinstance(mode, tuple) else
                                 "The prefix sum is preserved, each read is in bounds and the remaining length decreases."))
    return dict(**header, proof=proof, scope=SCOPE, end_to_end="not established",
                bytecode_proof=dict(prover="Lean 4", theorem_sha256=fields["theorem_sha256"],
                                    statement="The source and CPython 3.12 words match the same traversal model."))


def suggestion(db, contract):
    """Show a candidate, never turn the observed implementation into intent."""
    path = contract["path"]
    if not path.endswith(".py") or len(contract["units"]) != 1:
        return {}
    try:
        with (db.root / db.relative(path)).open("rb") as stream:
            raw = stream.read(2049)
        if not matches(raw, "python") or digest(raw) != contract["sha256"]:
            return {}
        symbol, = contract["units"]
        from . import fill
        if fill.matches(raw):
            unit = contract["units"][symbol]
            if unit.get("clauses") or unit.get("waived") or unit.get("translation_issue"):
                return {}
            *_, update, rules, equation = fill.inspect_fill(raw, symbol)
            guidance = "This function writes to its input. Confirm the affected region with callers. "
            if update and update[0] in ("//", "%"):
                guidance += "Confirm the divisor is nonzero whenever the selected range is nonempty. "
            return dict(symbol=symbol, status="proposal_only", requires=rules, ensures=[equation],
                        guidance=guidance + fill.SCOPE)
        unit = contract["units"][symbol]
        if unit.get("clauses") or unit.get("waived") or unit.get("translation_issue"):
            return {}
        code, _, _, equation = inspect_loop(raw, symbol)
        xs = code.co_varnames[0]
        return dict(symbol=symbol, status="proposal_only", requires=[domain(xs)],
                    ensures=[equation, f"len({xs}) != 0 or result == 0"],
                    guidance="Compare with the request and callers before specifying. This scope excludes "
                             "subclasses, unlike isinstance. Never narrow an existing requirement to get a proof.")
    except (OSError, SyntaxError, ValueError, TypeError, IndexError, OverflowError, RecursionError):
        return {}
