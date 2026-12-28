"""Check a literal or locally constructed list call against a live Python traversal contract."""
import ast
from functools import lru_cache
import json
from pathlib import Path

from . import contracts, examples, finite_certificate, kernel, sequence
from .core import digest, require

FORMAT = "anyproof-lean-list-call-v1"
SCOPE = "literal Python list input"
RESULT_SCOPE = "literal Python list call"
WRITE_SCOPE = "local list write"


def candidate(use):
    rules = use.get("requires")
    return (isinstance(use.get("path"), str) and use["path"].endswith(".py")
            and isinstance(rules, list) and bool(rules) and isinstance(rules[0], str)
            and rules[0].startswith("type(") and " is list and all(" in rules[0])


def literal(node):
    if isinstance(node, ast.Constant):
        if type(node.value) is bool:
            return f"(.boolean {str(node.value).lower()})", "bool"
        if node.value is None:
            return ".other", "None"
    return f"(.integer ({integer(node)}))", None


def integer(node):
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        sign, node = -1, node.operand
    else:
        sign = 1
    require(isinstance(node, ast.Constant) and type(node.value) is int and node.value < 10**20,
            "Expected a short signed decimal literal, bool or None.")
    return sign * node.value


def local_argument(stmts, arg, alias):
    """Propose the final list using Python references. Lean recomputes it from locations."""
    if not stmts:
        require(isinstance(arg, ast.List), "Expected a list literal or a locally constructed list.")
        return arg.elts, [], None
    require(isinstance(arg, ast.Name) and arg.id != alias, "Expected one local list argument.")
    env, edits = {}, []
    fault = None
    for pc, stmt in enumerate(stmts):
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            dst, value = stmt.targets[0].id, stmt.value
            require(dst != alias, "Assignment shadows the imported helper.")
            name = list(dst.encode())
            if isinstance(value, ast.List):
                require(len(value.elts) <= 32, "List literal exceeds 32 elements.")
                env[dst] = list(value.elts)
                tags = ", ".join(literal(node)[0] for node in value.elts)
                edits.append(f".create {name} [{tags}]")
            else:
                require(isinstance(value, ast.Name) and value.id in env, "Expected an existing list binding.")
                env[dst] = env[value.id]
                edits.append(f".bind {name} {list(value.id.encode())}")
        elif isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Subscript):
            target = stmt.targets[0]
            require(isinstance(target.value, ast.Name) and target.value.id in env,
                    "Expected an indexed write to a local list.")
            dst = target.value.id
            index = integer(target.slice)
            item = literal(stmt.value)[0]
            edits.append(f".write {list(dst.encode())} ({index}) {item}")
            if fault is None:
                try:
                    env[dst][index] = stmt.value
                except IndexError:
                    fault = (pc, dst, index, len(env[dst]))
        else:
            require(isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call),
                    "Expected a local list assignment, append or indexed write.")
            call = stmt.value
            require(isinstance(call.func, ast.Attribute) and call.func.attr == "append"
                    and isinstance(call.func.value, ast.Name) and call.func.value.id in env
                    and len(call.args) == 1 and not call.keywords, "Expected a local list append.")
            dst = call.func.value.id
            item = call.args[0]
            edits.append(f".append {list(dst.encode())} {literal(item)[0]}")
            env[dst].append(item)
            require(len(env[dst]) <= 32, "List exceeds 32 elements after append.")
    require(arg.id in env, "Expected a defined local list.")
    return env[arg.id], edits, fault


def parse(raw, symbol, use):
    require(raw.isascii() and len(raw) <= 2048, "Expected a small ASCII list caller.")
    tree = ast.parse(raw.decode("ascii"))
    # Parsing alone permits illegal bindings such as an assignment to __debug__.
    compile(tree, "<list caller>", "exec", dont_inherit=True, optimize=0)
    require(len(tree.body) == 2 and isinstance(tree.body[0], ast.ImportFrom)
            and isinstance(tree.body[1], ast.FunctionDef), "Expected a named import and one function.")
    imp, fn = tree.body
    helper = use["unit"]
    alias = use.get("local_name", helper)
    require(imp.level == 0 and imp.module+".py" == use["path"] and len(imp.names) == 1
            and imp.names[0].name == helper and (imp.names[0].asname or helper) == alias
            and fn.name == symbol and alias != symbol and not fn.decorator_list and 1 <= len(fn.body) <= 17,
            "Unsupported list caller binding.")
    stmt = fn.body[-1]
    expected = None
    if isinstance(stmt, ast.Assert):
        test = stmt.test
        require(stmt.msg is None and isinstance(test, ast.Compare) and len(test.ops) == 1
                and isinstance(test.ops[0], ast.Eq), "Expected one direct equality assertion.")
        expected = integer(test.comparators[0])
        call = test.left
    else:
        require(isinstance(stmt, ast.Return), "Expected a return or assertion.")
        call = stmt.value
    require(isinstance(call, ast.Call) and isinstance(call.func, ast.Name) and call.func.id == alias
            and len(call.args) == 1 and not call.keywords, "Expected one positional list argument.")
    nodes, edits, fault = local_argument(fn.body[:-1], call.args[0], alias)
    require(len(nodes) <= 32, "Expected up to 32 elements.")
    return imp, fn, call, expected, nodes, edits, fault


def module(raw, symbol, use, data):
    imp, fn, call, expected, nodes, edits, fault = parse(raw, symbol, use)
    items = [literal(node) for node in nodes]
    helper = use["unit"]
    code, mode, ann, claim = sequence.inspect_loop(data, helper)
    xs = code.co_varnames[0]
    require(use["requires"] == [sequence.domain(xs)], "Expected the exact list requirement.")
    text, names = sequence.module(data, helper, claim, code, mode, ann, use["requires"])
    text += Path(__file__).with_name("ListCaller.lean").read_text(encoding="utf8")
    bad = next((i for i, (_, kind) in enumerate(items) if kind), None)
    ids = " ".join(str(list(n.encode())) for n in (use["path"], imp.module, helper, call.func.id, symbol))
    gap = fn.lineno-imp.lineno
    tagged = ", ".join(t for t, _ in items)
    conclusion = (f"literalItems[{bad}]? = some {items[bad][0]} ∧ ¬ exactArgument (.plainList literalItems)"
                  if bad is not None else "exactArgument (.plainList literalItems)")
    proof = (f"⟨rfl, rejectedItem _ {bad} {items[bad][0]} rfl (by simp [exactItem])⟩"
             if bad is not None else "by simp [literalItems, exactArgument, exactItem]")
    observed = "none" if expected is None else "(some assertedValue)"
    if expected is not None:
        text += f"\ndef assertedValue : Int := {expected}\n"
    prefix = f"{list(raw)} {ids} {str(imp.names[0].asname is not None).lower()}"
    flags = f"{str(fn.returns is not None).lower()} {gap}"
    accepted = f"listCallAccept {prefix}\n      {flags} literalItems {observed} = true"
    if edits:
        text += Path(__file__).with_name("ListLocals.lean").read_text(encoding="utf8")
        text += f"\ndef localEdits : List ListEdit := [{', '.join(edits)}]\n"
        arg = list(call.args[0].id.encode())
        for lemma in ("listPositionBounds", "listPositionExact", "listWriteFrame"):
            names.add("AnyProof.Flow."+lemma)
            text += f"#print axioms AnyProof.Flow.{lemma}\n"
        if fault is not None:
            pc, dst, index, size = fault
            text += f"""
set_option maxRecDepth 4096 in
theorem checkedListWriteFault :
    localCallAccept {prefix}
      {flags} localEdits {arg} {observed} = true ∧
    invalidListWrite localEdits {pc} {list(dst.encode())} ({index}) {size} = true ∧
    listPosition {size} ({index}) = none ∧
    listLocalValue localEdits {arg} = none := by
  exact ⟨by decide, by rfl, by rfl, by rfl⟩
#print axioms checkedListWriteFault
"""
            names.add("checkedListWriteFault")
            return text, names, fn.lineno + pc + 1, None, [], None, None, True, fault
        accepted = (f"(localCallAccept {prefix}\n      {flags} localEdits {arg} {observed} = true ∧\n"
                    f"     listLocalValue localEdits {arg} = some literalItems)")
    evidence = "⟨by decide, by rfl⟩" if edits else "by decide"
    text += f"""
def literalItems : List ItemTag := [{tagged}]
set_option maxRecDepth 4096 in
theorem checkedListCall :
    {accepted} ∧
    {conclusion} := by
  exact ⟨{evidence}, {proof}⟩
#print axioms checkedListCall
"""
    names = names | {"checkedListCall"}
    result = None
    if bad is None:
        values = [integer(node) for node in nodes]
        result = sum(values)
        compare = "" if expected is None else f" ∧ ({result} : Int) {'=' if result == expected else '≠'} assertedValue"
        finish = "exact run" if expected is None else "exact ⟨run, by decide⟩"
        text += f"""
set_option maxRecDepth 4096 in
theorem checkedListResult :
    let xs : List Int := {values}
    Total ({sequence.step_expression(code, mode)}) (0,none,none,[]) (fun r => r = ({result} : Int)){compare} := by
  obtain ⟨ys, decoded, run⟩ := (checkedSequenceDomain.2 _).mp checkedListCall.2
  have concrete : readArgument (.plainList literalItems) = some ({values} : List Int) := by rfl
  have same := Option.some.inj (decoded.symm.trans concrete)
  subst ys
  have total : ({values} : List Int).sum = ({result} : Int) := by decide
  rw [total] at run
  {finish}
#print axioms checkedListResult
"""
        names.add("checkedListResult")
    return text, names, call.lineno, bad, items, result, expected, bool(edits), None


@lru_cache(maxsize=32)
def checked(text, inventory, revision):
    return tuple(kernel.check_lean_module(text, inventory))


def inspect(db, contract, symbol, use):
    row, _ = inspect_inputs(db, contract, symbol, use)
    return row


def inspect_inputs(db, contract, symbol, use):
    """Return the checked row and a read-only final check over the exact inputs."""
    name, target = contract["path"], use["path"]
    require(use.get("state") != "stale",
            f"Refresh {target} and then {name}. Helper source, dependencies or examples changed.")
    require(candidate(use) and name != target and "/" not in target and "/" not in name
            and use.get("state") != "waived", "Expected a current top-level helper.")
    path = contracts.file_for(db, target)
    caller = db.root / db.relative(name)
    helper = db.root / db.relative(target)

    def snapshot():
        require(db.relative(name) == name and db.relative(target) == target
                and contracts.file_for(db, target) == path, "List module path changed.")
        require(not path.is_symlink() and path.is_file() and path.stat().st_size < 4000000,
                "Missing list helper contract.")
        require(caller.stat().st_size <= 2048 and helper.stat().st_size <= 2048,
                "Expected small list modules.")
        source, data = caller.read_bytes(), helper.read_bytes()
        finite_certificate.check_module_path(db.root, target, data)
        finite_certificate.check_module_path(db.root, name, source)
        return source, data, path.read_bytes()

    raw, data, record = snapshot()
    saved = json.loads(record)
    require(saved["path"] == target and saved["version"] == 1 and saved["sha256"] == digest(data)
            and contract["sha256"] == digest(raw), "List caller or helper source changed.")
    require(not examples.input_issue(db, saved), f"Refresh {target} after changes to its examples.")
    unit = saved["units"][use["unit"]]
    require(not any(unit.get(k) for k in ("waived", "translation_issue", "example_conflict"))
            and [c["text"] for c in unit["clauses"] if c["kind"] == "requires"] == use["requires"],
            "List helper requirements changed.")
    revision = contracts.checker_revision()

    def unchanged():
        require(snapshot() == (raw, data, record) and revision == contracts.checker_revision()
                and not examples.input_issue(db, saved), "Inputs changed during list checking.")

    if len(use["requires"]) > 1:
        from . import fill_boundary
        row = fill_boundary.inspect(raw, symbol, use, data, unit, revision, name)
        unchanged()
        return row, unchanged
    text, inventory, line, bad, items, result, expected, local, fault = module(raw, symbol, use, data)
    axioms = checked(text, frozenset(inventory), revision)
    unchanged()
    note = ("The literal satisfies the helper's exact integer-list requirement." if bad is None else
            f"List element at index {bad} is {items[bad][1]}. The helper requires exact built-in integers.")
    evidence = dict(format=FORMAT, files={name:digest(raw), target:digest(data)},
                    theorem_sha256=digest(text.encode()), axioms=list(axioms))
    row = dict(target=target+":"+use["unit"], requirement=use["requires"][0], line=line,
               status="proved" if bad is None else "refuted", scope=SCOPE, list_certificate=evidence)
    if fault is not None:
        _, dst, index, size = fault
        row.update(status="refuted", scope=WRITE_SCOPE, write_index=str(index), list_length=size,
                   requirement=f"-len({dst}) <= index < len({dst})")
        note = (f"{dst}[{index}] is out of bounds for a list of length {size}. "
                "The modeled write fails before the helper call.")
    if result is not None:
        row.update(modeled_result=str(result), scope=RESULT_SCOPE)
        note += f" Modeled helper result is {result}."
        if expected is not None:
            row.update(asserted_result=str(expected), requirement=f"helper result == {expected}",
                       status="proved" if expected == result else "refuted")
            note = f"Assertion expects {expected}. Modeled helper result is {result}. Input requirement met."
    if local:
        row["binding"] = "local list"
        note = note.replace("The literal", "The local list")
    row["note"] = note+" Assumes static local imports. Caller execution is unchecked."
    return row, unchanged


def needs_replay(unit, row):
    """Outcome fields are evidence even if stored provenance has been removed."""
    if any(key in row for key in ("list_certificate", "caller_outcome", "modeled_result",
                                  "asserted_result", "write_index", "list_length")):
        return True
    if row.get("scope") in (SCOPE, RESULT_SCOPE, WRITE_SCOPE):
        return True
    uses = unit.get("uses", [])
    return row.get("status") in ("proved", "refuted") and any(
        candidate(u) and (len(uses) == 1 or row.get("target") == u["path"]+":"+u["unit"])
        for u in uses)


def withhold(row):
    row.clear()
    row.update(target="list helper", requirement="exact integer list", status="review", scope=SCOPE,
               note="List input evidence could not be replayed. Refresh both contracts.")


def restore(db, contract, symbol, unit, row):
    """Rebuild one boundary, then recheck its inputs after the last proof runs."""
    try:
        uses = unit.get("uses", [])
        require(len(uses) == 1 and candidate(uses[0]) and not unit.get("translation_issue")
                and len(unit.get("boundaries", [])) == 1 and "list_certificate" in row,
                "Missing unique list helper or certificate.")
        fresh, recheck = inspect_inputs(db, contract, symbol, uses[0])
        require(json.dumps(fresh, sort_keys=True) == json.dumps(row, sort_keys=True), "Evidence changed.")
        return recheck
    except (ValueError, TypeError, KeyError, AttributeError, OSError, SyntaxError, RecursionError, OverflowError, RuntimeError):
        withhold(row)


def finish(row, recheck):
    try:
        recheck()
    except (ValueError, TypeError, KeyError, AttributeError, OSError, SyntaxError, RecursionError, OverflowError, RuntimeError):
        withhold(row)
