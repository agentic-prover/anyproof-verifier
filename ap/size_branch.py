"""Guarded C++17 size subtraction with independent unsigned arithmetic checks."""
import ast
from pathlib import Path
import re
import z3

from . import affine_certificate, conditional, kernel, verified
from .core import digest, require, solver_session

FORMAT = "anyproof-lean-cpp-size64-v1"
MAX = 2**64 - 1


def matches(raw, lang):
    return lang == "cpp" and b"std::size_t" in raw and len(raw) <= 4096


def parse(raw, symbol):
    from tree_sitter import Language, Parser
    import tree_sitter_cpp
    require(0 < len(raw) <= 4096 and raw.isascii() and b"\\" not in raw
            and raw.startswith(b"#include <cstddef>\n"), "Expected the standard cstddef header.")
    tree = Parser(Language(tree_sitter_cpp.language())).parse(raw)
    nodes = [node.type for node in tree.root_node.named_children if node.type != "comment"]
    require(not tree.root_node.has_error and nodes == ["preproc_include", "function_definition"],
            "Expected one complete size function.")
    ident = r"[A-Za-z_][A-Za-z_0-9]*"
    val = rf"(?:0|{ident}(?:\s*-\s*{ident})?)"
    decl = (rf"#include <cstddef>\n(?:\s*//[^\r\n]*\n){{0,8}}\s*std::size_t\s+({ident})\s*"
            rf"\(\s*std::size_t\s+({ident})\s*,\s*std::size_t\s+({ident})\s*\)\s*\{{\s*"
            rf"if\s*\(\s*({ident}\s*(?:<=|>=|==|!=|<|>)\s*{ident})\s*\)\s*"
            rf"(?P<block>\{{\s*)?return\s+({val})\s*;\s*(?(block)\}}\s*)return\s+({val})\s*;\s*\}}\s*")
    match = re.fullmatch(decl, raw.decode("ascii"))
    require(match and match[1] == symbol and match[2] != match[3] and "result" not in match.group(2, 3),
            "Use two distinct std::size_t arguments and a guarded difference.")
    nodes = [ast.parse(text, mode="eval").body for text in match.group(4, 6, 7)]
    return list(match.group(2, 3)), *nodes


def infer(raw, symbol):
    _, test, yes, no = parse(raw, symbol)
    return "result == (" + ast.unparse(ast.IfExp(test=test, body=yes, orelse=no)) + ")"


@solver_session
def prepare(raw, symbol, claim, rules):
    names, test, yes, no = parse(raw, symbol)
    require(len(rules) <= 10 and all(type(t) is str and t.isascii() and t.isprintable()
            and 0 < len(t) <= 250 and "#" not in t for t in [claim, *rules]), "Invalid unsigned contract text.")
    env = {name: z3.Int(f"x{i}") for i, name in enumerate(names)}
    xs = list(env.values())
    scope, lean = verified.input_conditions(env, False, rules)
    scope.extend(z3.And(x >= 0, x <= MAX) for x in xs)
    body, actual, *_ = conditional.encode_choice(test, yes, no, env)
    rhs = affine_certificate.claim_expression(claim)
    require(isinstance(rhs, ast.IfExp), "Supply a guarded equation for the size calculation.")
    expected, spec, *_ = conditional.encode_choice(rhs.test, rhs.body, rhs.orelse, env)
    return names, xs, scope, lean, body, expected, actual, spec


def module(raw, symbol, claim, rules, names, point, lean, body, expected):
    root = Path(__file__).parent
    code = "\n".join((root / (name + ".lean")).read_text(encoding="utf8") for name in
                     ("Affine", "Syntax", "Bindings", "ContractText", "Bounds", "Machine32",
                      "Branch", "Piecewise", "SizeBranch"))
    domain = " ∧ ".join(f"({t})" for t in lean) or "True"
    params = " ".join(n if n in domain else "_" + n for n in ("x0", "x1", "x2"))
    inventory = {"AffineVC.sizeAgreement", "AffineVC.sizeSound", "sizeClaim", "sizeDomain", "checkedSize"}
    code += f"""
open AffineVC
def ids : Words := {[list(n.encode()) for n in names]}
def rules : Words := {[list(r.encode()) for r in rules]}
def claimText : WordBytes := {list(claim.encode())}
def program : Branch := {body}
def assumptions ({params} : Int) : Prop := {domain}
theorem sizeDomain : textRequires false ids rules = assumptions := by rfl
theorem sizeClaim (x0 x1 : Int) :
    piecePost ids claimText x0 x1 0 = (fun r => pieceHolds x0 x1 0 r {expected}) := by rfl
set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
theorem checkedSize : sizeContract {list(symbol.encode())} {list(raw)} claimText rules := by
  refine ⟨ids,program,rfl,?_,?_⟩
  · refine ⟨{point[0]}, {point[1]}, by unfold fitsSize; decide, by unfold fitsSize; decide, ?_⟩
    rw [sizeDomain]
    unfold assumptions
    {"simp only [value] <;> decide" if lean else "trivial"}
  · intro x0 x1 lo hi h
    rw [sizeDomain] at h
    rw [sizeClaim]
    apply sizeSound
    simp [assumptions, fitsSize, sizeVC, program, atomHolds, pieceHolds, value] at * <;> omega
"""
    return code + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory


@solver_session
def prove(raw, symbol, claim, rules, replay=None):
    names, xs, scope, lean, body, expected, actual, spec = prepare(raw, symbol, claim, rules)
    header = dict(status="kernel_checked", sha256=digest(raw), language="cpp", symbol=symbol,
                  claim=claim, requires=rules)
    if replay is None:
        solver = z3.Solver()
        solver.set(timeout=1200)
        solver.add(*scope)
        require(solver.check() == z3.sat, "Empty or unknown size domain.")
        point = [solver.model().eval(x, model_completion=True).as_long() for x in xs]
        for bad, reason in ((z3.Or(actual < 0, actual > MAX), "Unsigned subtraction can wrap."),
                            (actual != spec, "The size result differs from the requested formula.")):
            status = solver.check(bad)
            if status == z3.sat:
                return dict(status="proof_withheld", end_to_end="not established", reason=reason,
                            evidence="Z3 model only", model_witness=conditional.small_witness(solver, bad, names, xs))
            require(status == z3.unsat, "Inconclusive size check.")
    else:
        require(isinstance(replay, dict) and all(replay.get(k) == val for k, val in header.items())
                and isinstance(replay.get("proof"), dict), "Changed unsigned source or contract.")
        point = replay["proof"].get("feasible_input")
    require(type(point) is list and len(point) == 2 and all(type(x) is int and 0 <= x <= MAX for x in point),
            "Invalid unsigned feasibility witness.")
    code, inventory = module(raw, symbol, claim, rules, names, point, lean, body, expected)
    fields = dict(format=FORMAT, parameters=names, feasible_input=point, theorem_sha256=digest(code.encode()),
                  machine_theorem="AffineVC.sizeSound", machine_semantics="unsigned 64-bit guarded subtraction")
    if replay is not None:
        require(all(replay["proof"].get(k) == v for k, v in fields.items())
                and replay["proof"].get("theorem", code) == code, "Changed unsigned proof.")
    axioms = kernel.check_lean_module(code, inventory)
    scope = ("C++17 with 64-bit std::size_t, standard cstddef and no preprocessing changes. "
             "Assumes compiler and runtime fidelity, Lean kernel and standard library.")
    proof = dict(**fields, theorem=code, prover="Lean 4", axioms=axioms, trusted_boundary=scope,
                 source_check="Lean read the header, size parameters, guard and both returns.",
                 contract_check="Unsigned comparison, selected arithmetic without wraparound and guarded result.")
    return dict(**header, proof=proof, scope=scope, end_to_end="not established")


FRAME_FORMAT = "anyproof-lean-cpp-size64-frame-v1"
KINDS = {"No side effects": "effects", "none": "effects", "no mutation, state write or I/O": "effects",
         "none: pure function, no mutable state read or written": "effects",
         "No exceptions": "raises", "never": "raises", "No exceptions for valid inputs": "raises",
         "None for valid inputs": "raises"}


ALIASES = {"No mutable state is read or changed.": "No side effects",
           "None": "No exceptions", "nothing": "No exceptions"}


def canonical_text(claim, names=None):
    match = re.fullmatch(r"none: pure function of ([a-zA-Z_]\w*) and ([a-zA-Z_]\w*)", claim, re.ASCII)
    if match and (names is None or list(match.groups()) == names):
        return "No side effects"
    return ALIASES.get(claim, claim)


@solver_session
def frame(raw, symbol, claim, rules, replay=None):
    canonical = canonical_text(claim, parse(raw, symbol)[0])
    require(canonical in KINDS, "Unsupported unsigned frame claim.")
    equation = infer(raw, symbol)
    names, xs, scope, lean, body, expected, actual, _ = prepare(raw, symbol, equation, rules)
    if replay is None:
        solver = z3.Solver()
        solver.set(timeout=1200)
        solver.add(*scope)
        require(solver.check() == z3.sat, "Empty or unknown size domain.")
        point = [solver.model().eval(x, model_completion=True).as_long() for x in xs]
        require(solver.check(z3.Or(actual < 0, actual > MAX)) == z3.unsat, "Cannot exclude size wraparound.")
    else:
        point = replay.get("feasible_input")
    require(type(point) is list and len(point) == 2 and all(type(x) is int and 0 <= x <= MAX for x in point),
            "Invalid unsigned frame witness.")
    code, inventory = module(raw, symbol, equation, rules, names, point, lean, body, expected)
    code += "\n" + Path(__file__).with_name("SizeOutcome.lean").read_text(encoding="utf8")
    code += f"""
set_option maxRecDepth 4096 in
theorem checkedSizeFrame : sizeFrame {list(symbol.encode())} {list(raw)}
    {list(KINDS[canonical].encode())} {list(canonical.encode())} rules := by
  exact sizeFrameSound (ids := ids) (b := program) (by decide) rfl ⟨rfl,rfl,rfl⟩ checkedSize
#print axioms AffineVC.sizeReturns
#print axioms AffineVC.sizeFrameSound
#print axioms checkedSizeFrame
"""
    if canonical != claim:
        code += "\n" + Path(__file__).with_name("SizeAliases.lean").read_text(encoding="utf8")
        code += f"""
set_option maxRecDepth 4096 in
theorem checkedSizeAlias :
    sizeAlias ids {list(KINDS[canonical].encode())} {list(claim.encode())} {list(canonical.encode())} = true ∧
    readSize {list(symbol.encode())} {list(raw)} = some (ids,program) ∧
    sizeFrame {list(symbol.encode())} {list(raw)}
      {list(KINDS[canonical].encode())} {list(canonical.encode())} rules := by
  exact ⟨by decide, rfl, checkedSizeFrame⟩
#print axioms checkedSizeAlias
"""
        inventory.add("checkedSizeAlias")
    fields = dict(format=FRAME_FORMAT, parameters=names, feasible_input=point, theorem_sha256=digest(code.encode()))
    require(replay is None or replay == fields, "Changed unsigned frame certificate.")
    axioms = kernel.check_lean_module(code, inventory | {"AffineVC.sizeReturns", "AffineVC.sizeFrameSound",
                                                       "checkedSizeFrame"})
    scope = ("C++17, 64-bit std::size_t, standard header, unmodified preprocessing, compiler and runtime "
             "fidelity, Lean kernel and standard library. Function body only. Excludes startup, "
             "instrumentation, interrupts and resource exhaustion.")
    proof = dict(**fields, theorem=code, prover="Lean 4", axioms=axioms, trusted_boundary=scope,
                 source_check="Lean read the original C++ size function and every arm.",
                 contract_check="Only value arguments and local arithmetic. A normal unsigned result fits every input.")
    return dict(status="kernel_checked", symbol=symbol, claim=claim, requires=rules, sha256=digest(raw),
                language="cpp", scope=scope, end_to_end="not established", proof=proof)
