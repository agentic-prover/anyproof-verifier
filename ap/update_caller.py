"""Bind closed Python caller source to the code, constants and import actually compiled."""
from pathlib import Path

from . import affine_certificate, kernel
from .core import require


def constant(item):
    if item is None:
        return ".nil"
    if type(item) is int:
        return f".scalar ({item})"
    require(type(item) is tuple and all(type(x) is int for x in item),
            "Expected a tuple of exact integers in the caller.")
    return f".packed {list(item)}"


def compiled(raw, symbol, use):
    tree, module = affine_certificate.checked_compilation(raw, "<list update caller>")
    code = kernel.definition_bindings(module, tree).get(symbol)
    require(code is not None and module.co_flags == 0 and not module.co_exceptiontable
            and len(module.co_consts) == 4 and type(module.co_consts[0]) is int
            and module.co_consts[0] == 0 and module.co_consts[1] == (use["unit"],)
            and module.co_consts[2] is code and module.co_consts[3] is None,
            "Unexpected update import or function binding.")
    require(code.co_flags == 3 and not code.co_argcount and not code.co_kwonlyargcount
            and not code.co_exceptiontable and not code.co_cellvars and not code.co_freevars
            and code.co_nlocals == 1 and len(code.co_code) <= 128,
            "Expected one local, no arguments or exception handlers.")

    def words(obj):
        return list(zip(obj.co_code[::2], obj.co_code[1::2], strict=True))

    tables = " ".join(str([list(n.encode()) for n in names])
                      for names in (module.co_names, code.co_names, code.co_varnames))
    pool = ", ".join(map(constant, code.co_consts))
    return tables, words(module), pool, words(code)


def certificate(raw, symbol, use, source, mode, xs, lo, hi, v, expected, ys):
    tables, module, pool, words = compiled(raw, symbol, use)
    args = f"updateArgs .{mode} ({lo}) ({hi}) ({v})"
    assertion = "none" if expected is None else f"(some {expected})"
    text = Path(__file__).with_name("UpdateCaller.lean").read_text() + f"""
def callerSite := decodeUpdate [{pool}] {words}
set_option maxRecDepth 8192 in
theorem checkedCallerBinding :
    updateLink {source} {tables} {module} callerSite := by
  unfold updateLink
  decide
"""
    inventory = {"checkedCallerBinding", "AnyProof.Flow.callerExact"}
    if ys is not None:
        passed = str(expected is None or ys == expected).lower()
        result = "checkedUpdateResult" if expected is None else "checkedUpdateResult.1"
        text += f"""
set_option maxRecDepth 8192 in
theorem checkedCallerExecution :
    ∀ out normal, callerRun callerSite {xs} ({args}) sourceOutcome out normal ↔
      out = {ys} ∧ normal = {passed} := by
  exact callerExact _ _ _ {assertion} _ _ _ checkedCallerBinding.2 {result} (by decide)
"""
        inventory.add("checkedCallerExecution")
    return text, inventory
