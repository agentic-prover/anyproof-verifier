"""Source-bound mutation proofs for CPython 3.12 list fills and arithmetic updates."""
import ast
import operator
import re
from pathlib import Path
import sys
from typing import NamedTuple

from . import affine_certificate, fill_guard, kernel
from .core import digest, require

FORMAT = "anyproof-lean-list-fill-v1"
UPDATE_FORMAT = "anyproof-lean-list-arithmetic-v1"
OPERATORS = {"+": "add", "-": "sub", "*": "mul", "//": "floorDiv", "%": "remainder"}
SCOPE = ("Exact built-in list and integers, exclusive access during the call, fixed built-in range "
         "and len. old denotes a snapshot of the original contents. Aliases see the same updates. "
         "Assumes CPython 3.12, compilation, the restricted source and opcode models and Lean kernel. "
         "Excludes initialization, tracing, external interruption and resource failures.")


def matches(raw):
    _, body = fill_guard.peel(raw)
    lines = body.split(b"\n", 3)
    return (len(lines) >= 3 and b"list[int]" in lines[0] and lines[1].startswith(b"    for ")
            and b" in range(" in lines[1] and any(op in lines[2] for op in (b"] = ", b"] += ", b"] -= ", b"] *= ", b"] //= ", b"] %= ")))


def inspect_fill(raw, symbol):
    from .sequence import domain
    require(matches(raw) and len(raw) <= 2048 and raw.isascii() and sys.implementation.name == "cpython"
            and sys.version_info[:2] == (3, 12), "Expected a small CPython 3.12 list fill.")
    tree, compiled = affine_certificate.checked_compilation(raw, "<list fill>")
    require(len(tree.body) == 1 and isinstance(tree.body[0], ast.FunctionDef)
            and tree.body[0].name == symbol, "Expected one complete list fill.")
    code = kernel.definition_bindings(compiled, tree).get(symbol)
    require(code and 2 <= code.co_argcount <= 4 and code.co_nlocals == code.co_argcount + 1
            and not code.co_exceptiontable and not code.co_cellvars
            and not code.co_freevars and len(code.co_code) <= 128, "Unsupported fill locals or constants.")
    buf, *bounds, val, idx = code.co_varnames
    ids = (symbol, *code.co_varnames)
    require(all(n.isascii() and n.isidentifier() for n in ids) and len(set(ids)) == len(ids)
            and "j" not in ids[:-1] and not set(ids).intersection(
                {"range", "len", "int", "list", "old", "result", "type", "all"}),
            "Ambiguous fill bindings.")
    mode = ("whole", "leading", "interval")[len(bounds)]
    lo = bounds[0] if len(bounds) == 2 else "0"
    hi = bounds[-1] if bounds else f"len({buf})"
    span = ", ".join(bounds) if bounds else hi
    annotated = tree.body[0].returns is not None
    args = "".join(f", {n}: int" for n in [*bounds, val])
    target = f"{buf}[{idx}]"
    prefix = (f"def {symbol}({buf}: list[int]{args})" + (" -> None" if annotated else "") +
            f":\n    for {idx} in range({span}):\n        {target} ")
    condition, body = fill_guard.peel(raw)
    source = body.removesuffix(b"\n").decode("ascii")
    forms = {f"= {val}": None}
    for sign in OPERATORS:
        forms[f"{sign}= {val}"] = (sign, True)
        forms[f"= {target} {sign} {val}"] = (sign, False)
    assignment = source.removeprefix(prefix)
    require(source.startswith(prefix) and assignment in forms,
            "Expected a single write using the same list and index inside range.")
    update = forms[assignment]
    result = f"old({buf})[j] {update[0]} {val}" if update else val
    rules = [domain(buf), *(f"type({n}) is int" for n in [*bounds, val])]
    if bounds:
        rules.append(" <= ".join(["0", *bounds, f"len({buf})"]))
    if update and update[0] in ("//", "%"):
        rules.append(f"{val} != 0 or {lo} == {hi}")
    claim = (f"result is None and len({buf}) == len(old({buf})) and all({buf}[j] == "
             f"({result} if {lo} <= j < {hi} else old({buf})[j]) for j in range(len({buf})))")
    fields = (symbol, buf, lo if len(bounds) == 2 else "", hi if bounds else "", val, idx)
    kind = fill_guard.identify(condition, mode, fields) if condition is not None else None
    expected = (None, 0) if kind in ("zero", "nonpositive") else (None,)
    require(code.co_consts == expected and all(x is None or type(x) is int for x in code.co_consts),
            "Unexpected constant in the list update.")
    return code, mode, annotated, fields, update, rules, claim


class MissingDivisor(ValueError):
    """The original bounds permit an active division with a zero divisor."""


class EmptyDivisor(ValueError):
    """No integer meets all of the caller's divisor conditions."""


class DivisorGuard(NamedTuple):
    term: str
    witness: int
    grouped: bool


def divisor_comparison(name, text):
    """Return one rendered Lean term and the adjacent integer test points."""
    number = r"(0|-?[1-9][0-9]{0,9})"
    cmp = r"(<=|>=|==|!=|<|>)"
    pattern = rf"(?:{number} {cmp} )?{re.escape(name)}(?: {cmp} {number})?"
    match = re.fullmatch(pattern, text)
    require(match and (match[2] or match[3]), "Expected an integer comparison on the divisor.")
    ops = {"<": operator.lt, "<=": operator.le, ">": operator.gt,
           ">=": operator.ge, "==": operator.eq, "!=": operator.ne}
    a, left, right, b = match.groups()
    lo, hi = int(a or 0), int(b or 0)
    def accepts(v):
        return (not left or ops[left](lo, v)) and (not right or ops[right](v, hi))

    def side(op, n):
        return f"some (.{ops[op].__name__}, ({n}))" if op else "none"

    term = f"(⟨{side(left, lo)}, {side(right, hi)}⟩ : DivGuard)"
    return term, accepts, [lo, hi, lo-1, lo+1, hi-1, hi+1, 1, -1]


def divisor_guard(parsed, rules):
    """Find a joint witness without sampling unbounded integer intervals."""
    _, _, _, fields, update, expected, _ = parsed
    if not update or update[0] not in ("//", "%") or rules == expected or rules == expected[:-1]:
        return None
    base = len(expected)-1
    require(base < len(rules) <= base+12 and rules[:base] == expected[:-1],
            "Keep the exact list, integer and index requirements and at most 12 comparisons.")
    groups, tests, candidates = [], [], [0]
    for rule in rules[base:]:
        require(isinstance(rule, str) and len(rule) <= 512, "Expected a short divisor comparison.")
        terms = []
        for clause in rule.split(" and "):
            require(len(tests) < 12, "Use at most 12 divisor comparisons.")
            term, accepts, points = divisor_comparison(fields[4], clause)
            terms.append(term)
            tests.append(accepts)
            candidates.extend(points)
        groups.append("[" + ", ".join(terms) + "]")
    # Truth can change only at a literal or its immediate integer neighbours.
    # Try zero first so any admissible fault is preferred. Lean rechecks it.
    witness = next((v for v in candidates if all(test(v) for test in tests)), None)
    if witness is None:
        raise EmptyDivisor("No integer satisfies all divisor comparisons. Review the caller requirements.")
    if len(tests) == 1:
        return DivisorGuard(term, witness, False)
    return DivisorGuard("(⟨[" + ", ".join(groups) + "]⟩ : DivSet)", witness, True)


def guard_evidence(parsed, rules, ids, op, *, fault=False):
    guard = divisor_guard(parsed, rules)
    if guard is None:
        return "", "", ""
    term, witness, grouped = guard
    mode = parsed[1]
    prelude = Path(__file__).with_name("DivisorRange.lean").read_text(encoding="utf8")
    name = f"(⟨{ids}⟩ : FillNames).val"
    if grouped:
        prelude += Path(__file__).with_name("DivisorSet.lean").read_text(encoding="utf8")
        rendered = f"{term}.rules {name}"
        simplify = "by simp [DivSet.holds, DivGuard.holds, DivCmp.test]"
        safety = f"DivSet.safe _ _ ({simplify})"
    else:
        # Keep the original single-comparison certificates byte-for-byte replayable.
        rendered = f"[{term}.rule {name}]"
        simplify = "by simp [DivGuard.holds, DivCmp.test]"
        safety = "by intro lo hi v h _; left; simp [DivGuard.holds, DivCmp.test] at h; omega"
    binding = f"fillRules .{mode} ⟨{ids}⟩ ++ {rendered} = {[list(r.encode()) for r in rules]}"
    if fault:
        return prelude, f"({binding} ∧ {term}.holds 0)", f"⟨by decide, {simplify}⟩"
    statement = (f"({binding} ∧ {term}.holds ({witness}) ∧ "
                 f"∀ (lo hi : Nat) (v : Int), {term}.holds v → pyDomain .{op} lo hi v)")
    proof = f"⟨by decide, {simplify}, {safety}⟩"
    return prelude, statement + " ∧", proof + ","


def prepare(raw, symbol, claim, rules):
    parsed = inspect_fill(raw, symbol)
    require(claim is None or claim == parsed[-1], "A list update mutates its argument. Check the exact post-state.")
    guard = divisor_guard(parsed, rules)
    if guard and guard.witness != 0:
        return parsed
    if guard or (parsed[4] and parsed[4][0] in ("//", "%") and rules == parsed[-2][:-1]):
        raise MissingDivisor("The input rules allow zero division on the first list element.")
    require(rules == parsed[-2], f"Review the exact list, integer and bounds requirements. Expected {parsed[-2]!r}.")
    return parsed


def arithmetic_prelude(root, *, fault=False):
    """Keep the opcode and invariant definitions, excluding unrelated sum and fill proofs."""
    def part(name, start=None, stop=None):
        text = (root / f"{name}.lean").read_text(encoding="utf8")
        return text[text.index(start) if start else 0:text.index(stop) if stop else None]

    if fault:
        # A concrete fault needs the same transitions, without the induction
        # theorems for successful executions.
        return "\n".join([
            part("Invariant"), part("SequenceSource", stop="def declaration"),
            part("SequenceDetails", "def exactType", "def acceptedDomain"),
            part("Fill", "inductive FillMode", "def fillWords"),
            part("Fill", "inductive FillCell", "def fillMachine"),
            part("Fill", "def fillDomain", "def fillCorrespondence"),
            part("Fill", "structure FillNames", "def fillText"),
            part("Fill", "def fillRules", "def fillClaim"), "end AnyProof.Flow",
            part("PythonAdjust", stop="theorem pyDivModExact"),
            part("PythonAdjust", "def pyBinary", "theorem pyBinaryExact"),
            part("PythonAdjust", "def pyDomain", "theorem pyDomainExact"),
            part("PythonAdjust", "def pyUpdateStep", "theorem pyIteration"),
            part("PythonAdjust", "def PyAdjust.sign"), part("PythonZero"),
        ])

    return "\n".join([
        part("Invariant"), part("SequenceSource", stop="def declaration"),
        part("IteratorMachine", "theorem uniqueExecution", "theorem machineSound"),
        part("SequenceDetails", "def exactType", "def acceptedDomain"), "end AnyProof.Flow",
        part("Fill", stop="def fillBody"), part("Fill", "def changedOnly", "def fillWords"),
        part("Fill", "inductive FillCell", "def fillMachine"),
        part("Fill", "def fillHead (", "theorem fillSimulation"),
        part("Fill", "def fillDomain", "def fillCorrespondence"),
        part("Fill", "structure FillNames", "def fillText"),
        part("Fill", "def fillRules", "def fillClaim"), "end AnyProof.Flow", part("PythonAdjust"),
    ])


def compiled_literals(code, fields):
    """Keep the same physical instruction and binding data in both proof paths."""
    words = list(zip(code.co_code[::2], code.co_code[1::2], strict=True))
    ids = ", ".join(str(list(n.encode())) for n in fields)
    require(all(x is None or type(x) is int and x == 0 for x in code.co_consts),
            "Only None and an exact integer zero are supported.")
    constants = ",".join("none" if x is None else "some 0" for x in code.co_consts)
    names = [list(n.encode()) for n in code.co_names]
    locals_ = [list(n.encode()) for n in code.co_varnames]
    return words, ids, constants, names, locals_


def zero_module(raw, symbol, claim, rules, parsed):
    if fill_guard.peel(raw)[0] is not None:
        return fill_guard.module(raw, symbol, claim, rules, parsed, fault=True)
    code, mode, annotated, fields, update, safe_rules, _ = parsed
    sign, augmented = update
    op, aug = OPERATORS[sign], str(augmented).lower()
    words, ids, constants, names, locals_ = compiled_literals(code, fields)
    root = Path(__file__).parent
    extra, binding, proof = guard_evidence(parsed, rules, ids, op, fault=True)
    if not extra:
        binding = f"fillRules .{mode} ⟨{ids}⟩ = {[list(r.encode()) for r in rules]}"
        proof = "by decide"
    text = arithmetic_prelude(root, fault=True) + extra + f"""
open AnyProof.Flow
set_option maxRecDepth 4096 in
theorem checkedZero :
    pyUpdateAccept .{op} {aug} .{mode} ⟨{ids}⟩ {str(annotated).lower()} {list(raw)} {list(symbol.encode())}
      {list(claim.encode())} {[list(r.encode()) for r in safe_rules]} {locals_} {names} [{constants}] {words} = true ∧
    {binding} ∧
    pyZeroFault .{mode} .{op} {aug} {words} := by
  exact ⟨by decide, {proof}, pyZeroSound _ _ _ _ rfl (by decide)⟩
#print axioms checkedZero
#print axioms AnyProof.Flow.faultTraceSound
#print axioms AnyProof.Flow.pyZeroSound
"""
    return text, {"checkedZero", "AnyProof.Flow.faultTraceSound", "AnyProof.Flow.pyZeroSound"}


def zero_report(raw, symbol, claim, rules):
    parsed = inspect_fill(raw, symbol)
    _, mode, _, fields, update, safe_rules, post = parsed
    guard = divisor_guard(parsed, rules)
    require(update and update[0] in ("//", "%") and (rules == safe_rules[:-1] or guard and guard.witness == 0)
            and claim in (None, post),
            "Expected the exact list update with only its divisor guard missing.")
    _, buf, lo, hi, val, _ = fields
    inputs = {buf: [7], val: 0}
    if mode == "interval":
        inputs[lo] = 0
    if mode != "whole":
        inputs[hi] = 1
    report = dict(status="proof_withheld", category="zero_divisor", end_to_end="not established",
                  language="python", symbol=symbol, claim=post, requires=rules, sha256=digest(raw),
                  counterexample=dict(inputs=inputs, index=0, operation=update[0], divisor=0),
                  counterexample_check="unchecked", proposed_requires=safe_rules,
                  reason="The input rules allow zero division on the first list element.",
                  next_step="Handle zero explicitly or confirm the proposed guard with callers. Empty ranges are safe.",
                  scope=SCOPE + " The witness concerns a failed BINARY_OP in the opcode model. "
                                "Exception handling and caller reachability are outside this check.")
    if guard:
        report["next_step"] = ("Keep the existing divisor condition. Handle zero explicitly or review an "
                               "additional nonzero requirement for active ranges with callers.")
        del report["proposed_requires"]
    try:
        text, names = zero_module(raw, symbol, post, rules, parsed)
        axioms = kernel.check_lean_module(text, names)
    except (ValueError, OSError, RecursionError, OverflowError) as exc:
        report["counterexample_reason"] = str(exc)[:240]
    else:
        report.update(counterexample_check="kernel_checked",
                      counterexample_proof=dict(prover="Lean 4", theorem=text,
                                                theorem_sha256=digest(text.encode()), axioms=axioms))
    return report


def module(raw, symbol, claim, rules, parsed):
    if fill_guard.peel(raw)[0] is not None:
        return fill_guard.module(raw, symbol, claim, rules, parsed, fault=False)
    code, mode, annotated, fields, update, _, _ = parsed
    root = Path(__file__).parent
    words, ids, constants, names, locals_ = compiled_literals(code, fields)
    if update:
        sign, augmented = update
        op = OPERATORS[sign]
        aug = str(augmented).lower()
        extra, statement, proof = guard_evidence(parsed, rules, ids, op)
        if extra:
            rules = parsed[-2]
            statement += "\n    "
            proof += " "
        prelude = arithmetic_prelude(root) + extra
        text = prelude + f"""
open AnyProof.Flow
set_option maxRecDepth 4096 in
theorem checkedPyUpdate :
    pyUpdateAccept .{op} {aug} .{mode} ⟨{ids}⟩ {str(annotated).lower()} {list(raw)} {list(symbol.encode())}
      {list(claim.encode())} {[list(r.encode()) for r in rules]} {locals_} {names} [{constants}] {words} = true ∧
    {statement}pyUpdateCorrespondence .{mode} .{op} {words} := by
  exact ⟨by decide, {proof}pyUpdateSound _ _ {aug}⟩
"""
        inventory = {"checkedPyUpdate"} | {"AnyProof.Flow." + key for key in
            ("indexedTranslation", "sweepSound", "pyDivModExact", "pyDivModLaw", "pyDomainExact",
             "pyBinaryExact", "pyIteration", "pyUpdateSimulation", "pyUpdateSound")}
        return text + "".join(f"#print axioms {key}\n" for key in sorted(inventory)), inventory
    prelude = "\n".join((root / f"{part}.lean").read_text(encoding="utf8") for part in
                        ("Invariant", "SequenceLoop", "SequenceSource", "IteratorMachine", "SequenceDetails", "Fill"))
    text = prelude + f"""
open AnyProof.Flow
set_option maxRecDepth 4096 in
theorem checkedFill :
    fillAccept .{mode} ⟨{ids}⟩ {str(annotated).lower()} {list(raw)} {list(symbol.encode())}
      {list(claim.encode())} {[list(r.encode()) for r in rules]} {locals_} {names} [{constants}] {words} = true ∧
    fillCorrespondence .{mode} {words} := by
  exact ⟨by decide, fillSound _⟩
"""
    inventory = {"checkedFill"} | {"AnyProof.Flow." + key for key in
        ("invariantSound", "uniqueExecution", "sweepSound", "indexedTranslation", "fillLowering", "fillSimulation", "fillSound")}
    return text + "".join(f"#print axioms {key}\n" for key in sorted(inventory)), inventory


def prove(raw, symbol, claim, rules, replay):
    parsed = prepare(raw, symbol, claim, rules)
    require(claim is not None, "Supply a postcondition.")
    text, names = module(raw, symbol, claim, rules, parsed)
    header = dict(status="kernel_checked", language="python", symbol=symbol, sha256=digest(raw),
                  claim=claim, requires=rules)
    receipt = dict(format=UPDATE_FORMAT if parsed[4] else FORMAT, parameters=list(parsed[0].co_varnames[:-1]), theorem_sha256=digest(text.encode()))
    if replay is not None:
        require(isinstance(replay, dict) and all(replay.get(k) == v for k, v in header.items()),
                "Changed fill source or specification.")
        proof = replay.get("proof")
        require(isinstance(proof, dict) and all(proof.get(k) == v for k, v in receipt.items())
                and proof.get("theorem", text) == text, "Changed fill certificate.")
    axioms = kernel.check_lean_module(text, names)
    scope = SCOPE
    if fill_guard.peel(raw)[0] is not None:
        scope += " Lean checked the early return block and the rebased loop under ordered bounds."
    if parsed[4] and parsed[4][0] in ("//", "%"):
        scope += (" The divisor must be nonzero whenever the selected range is nonempty. "
                  "Division rounds down. A nonzero remainder has the divisor's sign.")
    return dict(**header, end_to_end="not established", scope=scope,
                proof=dict(**receipt, theorem=text, prover="Lean 4", axioms=axioms, trusted_boundary=scope,
                           source_check="Lean matched the declaration, list write, parameter slots and bounds.",
                           contract_check="Each store is in bounds and preserves length and every other index."),
                bytecode_proof=dict(prover="Lean 4", theorem_sha256=receipt["theorem_sha256"],
                                    statement="The modeled CPython stores agree with the source post-state."))
