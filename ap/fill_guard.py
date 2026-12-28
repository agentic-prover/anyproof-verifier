"""Bind a CPython return block to the original source and unchanged range loop."""
from pathlib import Path

from .core import require


def peel(raw):
    """Separate only the two-line early return. The declaration stays in both inputs."""
    lines = raw.split(b"\n", 3)
    if len(lines) == 4 and lines[1].startswith(b"    if ") and lines[1].endswith(b":") and lines[2] == b"        return":
        return lines[1][7:-1], lines[0] + b"\n" + lines[3]
    return None, raw


def identify(condition, mode, fields):
    _, buf, lo, hi, _, _ = fields
    choices = {
        "whole": {f"not {buf}": "empty"},
        "leading": {f"not {hi}": "noCount", f"{hi} == 0": "zero", f"{hi} <= 0": "nonpositive"},
        "interval": {f"{lo} == {hi}": "same", f"{hi} == {lo}": "reverse",
                     f"{lo} >= {hi}": "ge", f"{hi} <= {lo}": "le"},
    }
    kind = choices[mode].get(condition.decode("ascii"))
    require(kind, "Expected an empty-range return using the actual loop bounds.")
    return kind


def module(raw, symbol, claim, rules, parsed, *, fault=False):
    """Check the real prefix, exact fall-through code, locals, constants and global slots."""
    from . import fill
    code, mode, _, fields, update, _, _ = parsed
    condition, body = peel(raw)
    kind = identify(condition, mode, fields)
    base = fill.inspect_fill(body, symbol)
    require(base[1:] == parsed[1:], "The return block changed the loop or its contract.")
    generate = fill.zero_module if fault else fill.module
    text, names = generate(body, symbol, claim, rules, base)
    words, ids, constants, globals_, locals_ = fill.compiled_literals(code, fields)
    base_words, _, _, base_globals, base_locals = fill.compiled_literals(base[0], fields)
    guard = Path(__file__).with_name("FillGuard.lean").read_text(encoding="utf8")
    if fault:
        guard = guard.split("end AnyProof.Flow", 1)[0] + "end AnyProof.Flow\n"
    text += guard + f"""
open AnyProof.Flow
def exitKind : ListExit := .{kind}
def physicalWords : Units := {words}
def bodyWords := loopBlock exitKind physicalWords
set_option maxRecDepth 4096 in
theorem checkedExitSource :
    exitAccept exitKind .{mode} ⟨{ids}⟩ {list(raw)} {list(body)}
      {locals_} {globals_} {base_locals} {base_globals} [{constants}] physicalWords {base_words} = true := by
  decide
"""
    names = names | {"checkedExitSource", "AnyProof.Flow.exitExact"}
    if update:
        sign, augmented = update
        op = fill.OPERATORS[sign]
    if fault:
        text += f"""
theorem checkedExitFault :
    exitBlock exitKind.mode [7] 0 1 (physicalWords.take exitKind.header.length) = some false ∧
    pyZeroFault .{mode} .{op} {str(augmented).lower()} bodyWords := by
  exact ⟨by decide,checkedZero.2.2⟩
"""
        more = {"checkedExitFault"}
    else:
        if update:
            step = f"pyUpdateStep .{mode} bodyWords lo hi v"
            source = f"pyUpdateBody .{op} hi v"
            effect = f"fun _ x => PyAdjust.eval .{op} x v"
            domain = f"pyDomain .{op} lo hi v → "
            base_proof = "checkedPyUpdate.2" + (".2" if rules != parsed[-2] else "")
            args = " valid"
        else:
            step = f"fillStep .{mode} bodyWords lo hi v"
            source = "fillBody hi v"
            effect = "fun _ _ => v"
            domain, base_proof, args = "", "checkedFill.2", ""
        text += f"""
set_option maxRecDepth 4096 in
theorem checkedExit :
    ∀ xs lo hi v, fillDomain .{mode} xs lo hi → {domain}
      exitMeaning exitKind physicalWords xs lo hi ({effect})
        (Run ({step}) (0,xs,none,[])) (IndexedExec ({source}) lo xs) := by
  intro xs lo hi v dom{args}
  have prior := {base_proof} xs lo hi v dom{args}
  exact liftExit _ _ _ _ _ _ _ _ (by decide) dom prior.1 prior.2
"""
        more = {"checkedExit", "AnyProof.Flow.liftExit"}
    added = more | {"checkedExitSource", "AnyProof.Flow.exitExact"}
    return text + "".join(f"#print axioms {key}\n" for key in sorted(added)), names | more
