"""External frame checks for closed, guarded CPython integer functions."""
import ast
from pathlib import Path
import sys
from types import CodeType

import z3

from . import affine_certificate, conditional, kernel
from .core import digest, require, solver_session

CLAIM = "no mutation, state write or I/O"
FORMAT = "anyproof-lean-integer-frame-v3"


KINDS = {CLAIM: "effects", "No side effects": "effects", "none": "effects",
         "No exceptions for valid inputs": "raises", "None for valid inputs": "raises"}


def supported(name, clause):
    from . import native_frame, size_branch, verified
    lang = verified.LANG.get(Path(name).suffix)
    if lang == "cpp" and (text := size_branch.canonical_text(clause["text"])) in size_branch.KINDS:
        return clause["kind"] == size_branch.KINDS[text]
    if lang and lang != "python" and native_frame.event_pair(clause["text"]):
        return clause["kind"] == "effects"
    kinds = KINDS if lang == "python" else native_frame.KINDS
    return bool(lang and clause["kind"] in ("effects", "raises")
                and kinds.get(clause["text"]) == clause["kind"])


def stream(raw, symbol, names):
    require(sys.implementation.name == "cpython" and sys.version_info[:2] in ((3, 11), (3, 12)),
            "Frame checking requires CPython 3.11 or 3.12.")
    tree, module = affine_certificate.checked_compilation(raw, "<frame>")
    code = kernel.definition_bindings(module, tree)[symbol]
    require(list(code.co_varnames) == names and code.co_argcount == len(names)
            and not code.co_names and not code.co_freevars and not code.co_cellvars
            and not code.co_exceptiontable and 0 < len(code.co_code) <= 512
            and all(x is None or type(x) is int for x in code.co_consts),
            "Only closed integer arguments and constants are supported.")
    return list(zip(code.co_code[::2], code.co_code[1::2], strict=True))


def module(raw, symbol, claim, names, rules, body, lean, point, words, constants, direct=False):
    root = Path(__file__).parent
    prelude = "\n".join((root / (part + ".lean")).read_text(encoding="utf8") for part in
                        ("Affine", "Syntax", "Bindings", "ContractText", "Bounds", "Machine32", "Branch", "CountedLoop", "LoopCode", "EffectTrace"))
    hypotheses = " ∧ ".join(f"({term})" for term in lean) or "True"
    params = " ".join(n if n in hypotheses else "_" + n for n in ("x0", "x1", "x2"))
    values = " ".join(f"({x} : Int)" for x in point)
    minor = sys.version_info.minor
    inventory = {"AffineVC.frameSound", "AffineVC.branchNormal", "inputAgreement", "checkedFrame"}
    if direct:
        prelude += "\n" + "\n".join((root / (n + ".lean")).read_text(encoding="utf8")
                                     for n in ("HelperCall", "DirectFrame"))
        inventory.remove("AffineVC.branchNormal")
    program_type = "Expr" if direct else "Branch"
    contract = "directFrame" if direct else "effectContract"
    obligations = ("⟨ids, program, _, rfl, rfl, rfl, ?_, fun _ _ _ _ => rfl⟩" if direct else
                   "⟨ids, program, rfl, rfl, ?_, branchNormal program⟩")
    code = prelude + f"""
open AffineVC
def ids : Words := {[list(s.encode()) for s in names]}
def rules : Words := {[list(s.encode()) for s in rules]}
def program : {program_type} := {body}
def inputs ({params} : Int) : Prop := {hypotheses}
theorem inputAgreement : textRequires false ids rules = inputs := by rfl
set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
theorem checkedFrame : {contract} {list(raw)} {list(symbol.encode())} {list(KINDS[claim].encode())} {list(claim.encode())}
    rules {minor} [{constants}] {words} := by
  refine ⟨by decide, by decide, {"" if direct else "by decide, "}{obligations}, frameSound (by decide)⟩
  rw [inputAgreement]
  have h : inputs {values} := by
    unfold inputs
    {"simp only [fits, value] <;> decide" if lean else "trivial"}
  exact ⟨{point[0]}, {point[1]}, {point[2]}, h⟩
"""
    return code + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory


@solver_session
def direct_return(raw, symbol, rules):
    from . import helper_call, verified
    require(0 < len(raw) <= 4096 and raw.isascii() and len(rules) <= 10 and all(
        isinstance(t, str) and 0 < len(t) <= 250 and t.isascii() and t.isprintable()
        and "#" not in t for t in rules), "Expected a small typed integer return.")
    tree = ast.parse(raw)
    require(len(tree.body) == 1 and isinstance(tree.body[0], ast.FunctionDef),
            "Expected one direct integer function.")
    name, names, node = helper_call.definition(tree.body[0])
    require(name == symbol and 1 <= len(names) <= 3 and "result" not in names and len(names) == len(set(names)),
            "Expected distinct integer arguments.")
    env = {n: z3.Int(f"x{i}") for i,n in enumerate(names)}
    body, _ = verified.encode(node, env, [])
    scope, lean = verified.input_conditions(env, False, rules)
    return names, list(env.values()), scope, body, lean, "result == " + ast.unparse(node)


@solver_session
def prove(raw, symbol, claim, rules, replay=None):
    require(claim in KINDS and raw.isascii(), "Unsupported frame claim.")
    direct = not conditional.matches(raw, "python")
    if direct:
        names, xs, scope, body, lean, equation = direct_return(raw, symbol, rules)
    else:
        names, test, yes, no = conditional.parse(raw, "python", symbol)
        equation = "result == (" + ast.unparse(ast.IfExp(test=test, body=yes, orelse=no)) + ")"
        _, xs, scope, _, _, body, lean, _, _ = conditional.prepare(raw, "python", symbol, equation, rules)
    words = stream(raw, symbol, names)
    compiled = compile(raw, "<frame>", "exec", dont_inherit=True, optimize=0)
    bodies = [c for c in compiled.co_consts if isinstance(c, CodeType) and c.co_name == symbol]
    require(all(type(x) is int and 0 <= x <= 255 for pair in words for x in pair)
            and len(bodies) == 1 and bodies[0].co_code == bytes(x for pair in words for x in pair), "Mismatched physical instructions.")
    if replay is None:
        solver = z3.Solver()
        solver.set(timeout=1200)
        solver.add(*scope)
        require(solver.check() == z3.sat, "Frame input domain empty or feasibility unknown.")
        point = [solver.model().eval(x, model_completion=True).as_long() for x in xs] + [0]*(3-len(xs))
    else:
        point = replay.get("feasible_input")
    require(type(point) is list and len(point) == 3 and all(type(x) is int and x.bit_length() <= 512
            for x in point) and not any(point[len(xs):]), "Invalid feasible input.")
    constants = ",".join("none" if x is None else f"some ({x} : Int)" for x in bodies[0].co_consts)
    code, inventory = module(raw, symbol, claim, names, rules, body, lean, point, words, constants, direct)
    fields = dict(format=FORMAT, parameters=names, feasible_input=point, theorem_sha256=digest(code.encode()))
    require(replay is None or replay == fields, "Changed frame certificate.")
    axioms = kernel.check_lean_module(code, inventory)
    bytecode = kernel.check(raw, symbol, equation, rules,
                            {"format": affine_certificate.FORMAT, "feasible_input": point[:len(xs)]})
    literal = "[" + ",".join(f"({op},{arg})" for op, arg in words) + "]"
    definitions = [line for line in bytecode["theorem"].splitlines() if line.startswith("def physicalSource ")]
    require(len(definitions) == 1 and f":= (executeWords {sys.version_info.minor} " in definitions[0]
            and f" [{constants}] [] [] {literal} {len(words)} 0 [" in definitions[0],
            "Frame stream differs from the independent instruction proof.")
    trust = ("Exact built-in integer arguments, the supported CPython opcode effects, compiler and runtime, fixed bindings, "
             "Lean kernel and standard library. Excludes module initialization, tracing, custom dispatch, "
             "resource exhaustion and external interrupts.")
    proof = dict(**fields, theorem=code, prover="Lean 4", axioms=axioms, trusted_boundary=trust,
                 source_check=("Lean decoded the same direct expression from source and physical code units."
                               if direct else "Lean decoded the same branch from source and physical code units."),
                 contract_check="Every modeled trace preserves external state and emits no I/O. Each valid input returns normally.")
    return dict(status="kernel_checked", symbol=symbol, claim=claim, requires=rules, sha256=digest(raw),
                language="python", scope=trust, end_to_end="not established", proof=proof,
                bytecode_proof=bytecode, bytecode_claim=equation)
