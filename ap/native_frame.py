"""Normal results and external observations of guarded native integer bodies."""
import ast
from pathlib import Path

import z3

from . import conditional, kernel
from .core import digest, require, solver_session

FORMAT = "anyproof-lean-native-frame-v1"
KINDS = {"No side effects": "effects", "none": "effects", "no mutation, state write or I/O": "effects",
         "No side effects, allocations or library calls": "effects",
         "pure: no allocation, no library calls": "effects",
         "No exceptions for valid inputs": "raises", "None for valid inputs": "raises"}


def event_pair(claim):
    if not claim.startswith("No "):
        return None
    nouns = {"side effects", "allocations", "library calls", "writes", "I/O"}
    parts = claim[3:].split(" or ")
    return parts if len(parts) == 2 and all(part in nouns for part in parts) else None


def module(raw, lang, symbol, claim, rules, names, point, body, lean, post, equation):
    code, inventory = conditional.module(raw, lang, symbol, names, rules, equation, point, body, lean, post)
    owner, _, name = symbol.rpartition(".")
    head = f"nativeContract .{lang} {list(owner.encode())} {list(name.encode())}"
    pair = event_pair(claim)
    canonical = "No side effects" if pair else claim
    suffix = f"{list(KINDS[canonical].encode())} {list(canonical.encode())} rules"
    statement = f"{head} {list(raw)} {suffix}"
    argument = "guardedContract"
    opening = ""
    if lang == "java" and b"/**" in raw:
        statement = f"documentedJava {list(raw)} (fun src => {head} src {suffix})"
        opening = "  obtain ⟨src,hd,h⟩ := guardedContract\n  refine ⟨src,hd,?_⟩\n"
        argument = "h"
    code += "\n" + Path(__file__).with_name("NativeFrame.lean").read_text(encoding="utf8")
    code += f"""
set_option maxRecDepth 4096 in
theorem explicitFrame : {statement} := by
{opening}  exact frameFromPiece (by decide) (by decide) {argument}
"""
    extra = {"AffineVC.nativeNormal", "AffineVC.observedAgreement", "explicitFrame"}
    if pair:
        code += "\n" + Path(__file__).with_name("NativePhrase.lean").read_text(encoding="utf8")
        a, b = (list(part.encode()) for part in pair)
        code += f"""
theorem exactPhrase : noEventPair {list(claim.encode())} {a} {b} ∧ ({statement}) :=
  ⟨⟨by decide, by decide, rfl⟩, explicitFrame⟩
"""
        extra.add("exactPhrase")
    return code + "".join(f"#print axioms {n}\n" for n in sorted(extra)), inventory | extra


@solver_session
def prove(raw, lang, symbol, claim, rules, replay=None):
    require(lang in ("java", "rust", "cpp", "c") and (claim in KINDS or event_pair(claim)),
            "Unsupported native frame claim.")
    names, test, yes, no = conditional.parse(raw, lang, symbol)
    equation = "result == (" + ast.unparse(ast.IfExp(test=test, body=yes, orelse=no)) + ")"
    _, xs, scope, safe, _, body, lean, post, _ = conditional.prepare(raw, lang, symbol, equation, rules)
    if replay is None:
        solver = z3.Solver()
        solver.set(timeout=1200)
        solver.add(*scope)
        require(solver.check() == z3.sat, "Empty or unknown native frame domain.")
        point = [solver.model().eval(x, model_completion=True).as_long() for x in xs] + [0]*(3-len(xs))
        require(solver.check(z3.Not(safe)) == z3.unsat, "Cannot exclude overflow in evaluated expressions.")
    else:
        point = replay.get("feasible_input")
    require(type(point) is list and len(point) == 3 and all(type(x) is int and -(2**31) <= x < 2**31
            for x in point) and not any(point[len(xs):]), "Invalid native frame input.")
    code, inventory = module(raw, lang, symbol, claim, rules, names, point, body, lean, post, equation)
    fields = dict(format=FORMAT, parameters=names, feasible_input=point, theorem_sha256=digest(code.encode()))
    require(replay is None or replay == fields, "Changed native frame receipt.")
    axioms = kernel.check_lean_module(code, inventory)
    scope = ("Guarded 32-bit primitive integer body under the listed inputs. Assumes fixed bindings, "
             "no preprocessing changes, compiler and runtime fidelity, Lean kernel and standard library. "
             "Excludes startup, class initialization, instrumentation, resource failures and interrupts.")
    proof = dict(**fields, theorem=code, prover="Lean 4", axioms=axioms, trusted_boundary=scope,
                 source_check="Lean read the guarded declaration and checked all evaluated operations fit.",
                 contract_check="The modeled body returns normally without writes, I/O, allocation or calls.")
    return dict(status="kernel_checked", symbol=symbol, claim=claim, requires=rules, sha256=digest(raw),
                language=lang, scope=scope, end_to_end="not established", proof=proof)
