"""Supplement an existing Python instruction proof with an independent source check."""
import ast
from pathlib import Path
import re
import z3

from . import helper_call, kernel
from .core import digest, require, solver_session

FORMAT = "anyproof-lean-named-import-v1"


def without_docs(raw):
    """Remove only complete simple docstring lines at the start of a module or function."""
    lines = raw.split(b"\n")
    for i, line in enumerate(lines):
        if i == 0:
            text = line
        elif lines[i-1].startswith(b"def ") and lines[i-1].endswith(b":") and line.startswith(b"    "):
            text = line[4:]
        else:
            continue
        if len(text) >= 6 and text[:3] == text[-3:] == b'"' * 3 and all(
                32 <= b < 127 and b not in (34, 92) for b in text[3:-3]):
            lines[i] = b""
    return b"\n".join(lines)


def proposal(modules, entry, symbol):
    """Propose a local pair. The kernel independently checks the unmodified files."""
    if len(modules) != 2 or entry not in modules or "/" in entry:
        return
    raw = modules[entry]
    if any(len(b) > 1800 or not b.isascii() or any(c in b for c in (b"\r", b"\t", b"#", b"\\"))
           or b.count(b"\n") > 10 for b in modules.values()):
        return
    raw = without_docs(raw).lstrip(b"\n")
    statement, sep, caller = raw.partition(b"\n")
    match = re.fullmatch(rb"from +([a-zA-Z_]\w*) +import +([a-zA-Z_]\w*)(?: +as +([a-zA-Z_]\w*))? *", statement)
    if not sep or not match:
        return
    path = match[1].decode() + ".py"
    require(path in modules and path != entry, "Import does not match the supplied helper module.")
    helper = match[2].decode()
    alias = (match[3] or match[2]).decode()
    tree = ast.parse(caller)
    if len(tree.body) != 1 or not isinstance(tree.body[0], ast.FunctionDef):
        return
    fn = tree.body[0]
    if fn.name != symbol or len(fn.body) != 1 or not isinstance(fn.body[0], ast.Return):
        return
    call = fn.body[0].value
    if not isinstance(call, ast.Call) or not isinstance(call.func, ast.Name) or call.keywords:
        return
    require(call.func.id == alias and alias != symbol and alias not in {a.arg for a in fn.args.args},
            "Shadowed or different imported function.")
    if helper == symbol or helper in {a.arg for a in fn.args.args}:
        return
    location = sum(map(len, caller.splitlines(keepends=True)[:call.func.lineno-1])) + call.func.col_offset
    require(caller[location:location+len(alias)] == alias.encode(), "Ambiguous call location.")
    rewritten = caller[:location] + helper.encode() + caller[location+len(alias):]
    # The local reader has a bounded line budget. Compact only the proposed
    # pair. Lean still decodes each original file, including blank lines.
    pair = without_docs(modules[path]) + b"\n" + rewritten
    return path, helper, b"\n".join(line for line in pair.split(b"\n") if line) + b"\n"


def effect_words(modules, entry, symbol, path, helper):
    """Bind both streams to the exact, independently compiled modules."""
    from . import affine_certificate
    import sys
    require(sys.implementation.name == "cpython" and sys.version_info[:2] in ((3, 11), (3, 12)),
            "Expected CPython 3.11 or 3.12.")
    streams = []
    for name, fn in ((entry, symbol), (path, helper)):
        tree, compiled = affine_certificate.checked_compilation(modules[name], "<linked-frame>")
        code = kernel.definition_bindings(compiled, tree).get(fn)
        require(code and 1 <= code.co_argcount <= 3 and not code.co_kwonlyargcount
                and not code.co_exceptiontable and not code.co_cellvars and not code.co_freevars
                and 0 < len(code.co_code) <= 512, "Unsupported named-call frame.")
        if name == entry:
            bindings = kernel.import_bindings(tree, entry)
            require(len(code.co_names) == 1 and bindings == {code.co_names[0]: (path, helper)},
                    "Expected one fixed helper binding.")
        else:
            require(not code.co_names, "The target must be a closed integer helper.")
            arity = code.co_argcount
        streams.append(list(zip(code.co_code[::2], code.co_code[1::2], strict=True)))
    return sys.version_info.minor, arity, *streams


def effect_theorem(modules, entry, symbol, path, helper, text):
    minor, arity, caller, callee = effect_words(modules, entry, symbol, path, helper)
    root = Path(__file__).parent
    prelude = "\n".join((root / (part + ".lean")).read_text(encoding="utf8")
                        for part in ("CountedLoop", "LoopCode", "EffectTrace", "LinkedEffects"))
    return "\n" + prelude + f"""
set_option maxRecDepth 4096 in
theorem checkedNamedEffects :
    linkedContract {list(path.encode())} {list(symbol.encode())} {list(helper.encode())}
      {list(modules[entry])} {list(modules[path])} claimText rules helperRules ∧
    acceptedFrameText (asciiWord "effects") {list(text.encode())} = true ∧
    namedPreserved {minor} {arity} {caller} {callee} := by
  exact ⟨checkedLinked, by decide, namedSound (by decide) (by decide)⟩
#print axioms AffineVC.namedSound
#print axioms checkedNamedEffects
"""


def forwarding(modules, entry, symbol, declared):
    """Propose unchanged argument lists. Lean reads every original wrapper again."""
    if not 3 <= len(modules) <= 8 or "/" in entry:
        return
    remaining = dict(modules)
    frames = []
    names = None
    while len(remaining) > 2:
        raw = remaining.pop(entry, None)
        if not raw or len(raw) > 1800 or not raw.isascii() or raw.count(b"\n") > 10 or any(
                b in raw for b in (b"\r", b"\t", b"#", b"\\")):
            return
        body = ast.parse(without_docs(raw)).body
        if len(body) != 2 or not isinstance(body[0], ast.ImportFrom) or not isinstance(body[1], ast.FunctionDef):
            return
        imp, fn = body
        if imp.level or not imp.module or "." in imp.module or len(imp.names) != 1 or fn.name != symbol:
            return
        target = imp.names[0]
        path = imp.module + ".py"
        if path not in remaining or len(fn.body) != 1 or not isinstance(fn.body[0], ast.Return):
            return
        call = fn.body[0].value
        ids = [a.arg for a in fn.args.args]
        if (not isinstance(call, ast.Call) or not isinstance(call.func, ast.Name) or call.keywords
                or call.func.id != (target.asname or target.name) or not all(isinstance(a, ast.Name) for a in call.args)
                or [a.id for a in call.args] != ids or (names is not None and names != ids)):
            return
        key = path + ":" + target.name
        require(key in declared, "Missing forwarding contract.")
        frames.append((entry, path, target.name, declared[key]))
        entry, symbol, names = path, target.name, ids
    candidate = proposal(remaining, entry, symbol)
    if candidate:
        return frames, entry, symbol, names, candidate


def route_theorem(modules, first, frames, entry, symbol, path, helper, names, solver):
    """Discharge intermediate guards for every input satisfying the original caller."""
    from . import verified
    env = {n: z3.Int(f"x{i}") for i, n in enumerate(names)}
    data, proofs = [], []
    code = ""
    for i, (caller, dep, remote, guards) in enumerate(frames):
        checks, parts = verified.input_conditions(env, False, guards)
        require(solver.check(z3.Not(z3.And(*checks))) == z3.unsat, "Unestablished forwarding requirement.")
        data.append(f"({list(modules[caller])}, {list(dep.encode())}, {list(remote.encode())}, routeRules{i})")
        code += f"""
def routeRules{i} : Words := {[list(r.encode()) for r in guards]}
def routeInputs{i} {helper_call.domain(parts)}
theorem routeGuard{i} : ∀ x y z, textRequires false ids rules x y z →
    textRequires false ids routeRules{i} x y z := by
  have agreement : textRequires false ids routeRules{i} = routeInputs{i} := by rfl
  rw [callerAgreement, agreement]
  intro x y z h
  simp [inputs, routeInputs{i}, value] at * <;> omega
"""
        proofs.append(f"⟨rfl, routeGuard{i}, ")
    return code + f"""
set_option maxRecDepth 4096 in
theorem checkedRoute : routedContract {list(first.encode())} [{', '.join(data)}]
    {list(path.encode())} {list(symbol.encode())} {list(helper.encode())}
    {list(modules[entry])} {list(modules[path])} claimText rules helperRules := by
  apply routedSound (ids := ids) (params := params) (p := program) _ rfl checkedLinked
  exact {''.join(proofs)}rfl{'⟩' * len(proofs)}
#print axioms AffineVC.routedSound
#print axioms checkedRoute
"""


@solver_session
def check(modules, entry, symbol, claim, rules, declared, *, normal=None, witness=None):
    frames = []
    original, first = entry, symbol
    if len(modules) > 2 and normal is None:
        proposed = forwarding(modules, entry, symbol, declared)
        if not proposed:
            return
        frames, entry, symbol, names, candidate = proposed
    else:
        candidate = proposal(modules, entry, symbol)
    if not candidate:
        return
    path, helper, joined = candidate
    if len(modules) > 2:
        current = original
        seen = {path}
        for caller, dep, remote, guards in frames:
            require(caller == current and caller not in seen and declared.get(dep + ":" + remote) == guards,
                    "Forwarding path or declared requirements changed.")
            seen.add(caller)
            current = dep
        require(frames and current == entry and frames[-1][2] == symbol and entry not in seen
                and seen | {entry} == set(modules), "Incomplete forwarding chain.")
    key = path + ":" + helper
    require(key in declared, "Missing target contract.")
    requirements = declared[key]
    try:
        prepared = helper_call.prepare(joined, "python", symbol, claim, rules, requirements)
    except (ValueError, SyntaxError):
        # Non-affine expressions and unsupported contracts retain only the prior instruction proof.
        return
    require(prepared[0] == helper, "Imported definition mismatch.")
    if frames and list(prepared[2]) != names:
        return
    tests, xs, scope = prepared[7:10]
    solver = z3.Solver()
    solver.set(timeout=1200)
    solver.add(*scope)
    require(solver.check() == z3.sat, "Empty or inconclusive caller domain.")
    if witness is None:
        point = [solver.model().eval(x, model_completion=True).as_long() for x in xs] + [0]*(3-len(xs))
    else:
        point = list(witness)
    require(len(point) == 3 and all(type(x) is int and x.bit_length() <= 512 for x in point)
            and not any(point[len(xs):]), "Invalid named call feasibility witness.")
    # The supplied point only instantiates the existential in checkedCall.
    # Never constrain the universal obligations below to this one example.
    for predicate, reason in tests:
        require(solver.check(z3.Not(predicate)) == z3.unsat, "Linked source check inconclusive. " + reason)
    code, inventory = helper_call.module(joined, "python", symbol, claim, rules, requirements, point, prepared)
    code += "\n" + Path(__file__).with_name("LinkedCall.lean").read_text(encoding="utf8")
    code += f"""
set_option maxRecDepth 4096 in
theorem checkedLinked : linkedContract {list(path.encode())} {list(symbol.encode())} {list(helper.encode())}
    {list(modules[entry])} {list(modules[path])} claimText rules helperRules := by
  exact linkedSound (ids := ids) (params := params) (p := program)
    (joined := {list(joined)}) rfl rfl checkedCall
#print axioms AffineVC.linkedSound
#print axioms checkedLinked
"""
    from .effects import KINDS
    if KINDS.get(normal) == "effects":
        code += effect_theorem(modules, entry, symbol, path, helper, normal)
        inventory.update({"AffineVC.namedSound", "checkedNamedEffects"})
    elif normal is not None:
        code += "\n" + Path(__file__).with_name("LinkedReturn.lean").read_text(encoding="utf8")
        code += f"""
set_option maxRecDepth 4096 in
theorem checkedNormal : linkedReturn {list(path.encode())} {list(symbol.encode())} {list(helper.encode())}
    {list(modules[entry])} {list(modules[path])} {list(normal.encode())} rules helperRules := by
  exact linkedReturns (by decide) checkedLinked
#print axioms AffineVC.linkedReturns
#print axioms checkedNormal
"""
        inventory.update({"AffineVC.linkedReturns", "checkedNormal"})
    if frames:
        # Two-file receipts replay the exact prior theorem, including its prelude.
        code += "\n" + Path(__file__).with_name("ForwardRoute.lean").read_text(encoding="utf8")
        code += route_theorem(modules, first, frames, entry, symbol, path, helper, names, solver)
        inventory.update({"AffineVC.routedSound", "checkedRoute"})
    axioms = kernel.check_lean_module(code, inventory | {"AffineVC.linkedSound", "checkedLinked"})
    detail = {}
    if frames:
        detail["forwarding"] = [dict(caller=caller, target=dep + ":" + remote, requires=guards)
                                for caller, dep, remote, guards in frames]
    return dict(format="anyproof-lean-forward-route-v1" if frames else FORMAT, feasible_input=point,
                theorem_sha256=digest(code.encode()), theorem=code, axioms=axioms, **detail,
                files={p: digest(b) for p,b in modules.items()}, helper=key, helper_requires=requirements,
                scope="Exact integers. Fixed named import bound to the supplied file. Excludes initialization, "
                      "runtime rebinding, import hooks and resource exhaustion.", end_to_end="not established")
