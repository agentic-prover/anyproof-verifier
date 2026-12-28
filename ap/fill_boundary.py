"""Compose a checked Python update with a closed local-list caller."""
import ast
import operator
from pathlib import Path

from . import fill, fill_guard, update_caller
from .core import digest, require


def parse(raw, symbol, use, mode):
    from .list_caller import integer
    require(raw.isascii(), "Expected ASCII source.")
    tree = ast.parse(raw.decode("ascii"))
    compile(tree, "<list update caller>", "exec", dont_inherit=True, optimize=0)
    require(len(tree.body) == 2 and isinstance(tree.body[0], ast.ImportFrom)
            and isinstance(tree.body[1], ast.FunctionDef), "Expected a named import and a caller.")
    imp, fn = tree.body
    alias = use.get("local_name", use["unit"])
    require(imp.level == 0 and imp.module + ".py" == use["path"] and len(imp.names) == 1
            and imp.names[0].name == use["unit"] and (imp.names[0].asname or use["unit"]) == alias
            and fn.name == symbol and alias != symbol and len(fn.body) in (2, 3),
            "Expected a single update and optional list assertion.")
    init, stmt, *rest = fn.body
    require(isinstance(init, ast.Assign) and len(init.targets) == 1 and isinstance(init.targets[0], ast.Name)
            and init.targets[0].id != alias, "Expected a fresh local list.")
    local = init.targets[0].id

    def items(node):
        require(isinstance(node, ast.List) and len(node.elts) <= 32, "Expected up to 32 integer literals.")
        return [integer(x) for x in node.elts]

    xs = items(init.value)
    require(isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call), "Expected an update call.")
    call = stmt.value
    require(isinstance(call.func, ast.Name) and call.func.id == alias and not call.keywords
            and len(call.args) == {"whole": 2, "leading": 3, "interval": 4}[mode]
            and isinstance(call.args[0], ast.Name) and call.args[0].id == local,
            "Expected positional arguments using the local list.")
    *bounds, v = map(integer, call.args[1:])
    lo = bounds[0] if len(bounds) == 2 else 0
    hi = bounds[-1] if bounds else len(xs)
    expected = None
    if rest:
        check = rest[0]
        require(isinstance(check, ast.Assert) and check.msg is None and isinstance(check.test, ast.Compare)
                and isinstance(check.test.left, ast.Name) and check.test.left.id == local
                and len(check.test.ops) == 1 and isinstance(check.test.ops[0], ast.Eq),
                "Expected an equality assertion on the updated list.")
        expected = items(check.test.comparators[0])
    header = [use["path"], imp.module, use["unit"], alias, symbol, local]
    bindings = " ".join(str(list(name.encode())) for name in header)
    named = str(imp.names[0].asname is not None).lower()
    return bindings, named, fn.lineno - 1, call.lineno, xs, lo, hi, v, expected


def result_proof(parsed, guarded, xs, lo, hi, v, ys, expected):
    update = parsed[4]
    if update:
        op = fill.OPERATORS[update[0]]
        proof = "checkedPyUpdate.2"
        body = f"pyUpdateBody .{op} {hi} ({v})"
        effect = f"fun _ x => PyAdjust.eval .{op} x ({v})"
        valid = " (by unfold pyDomain; decide)"
    else:
        proof, body, effect, valid = "checkedFill.2", f"fillBody {hi} ({v})", f"fun _ _ => ({v})", ""
    source = f"IndexedExec ({body}) {lo} {xs} out"
    if guarded:
        proof = "checkedExit"
        source = f"if exitKind.test {xs} {lo} {hi} then out = {xs} else {source}"
    equivalence = "prior.2.2" if guarded else "prior.2"
    compare = "" if expected is None else f" ∧ ({ys} : List Int) {'=' if ys == expected else '≠'} {expected}"
    finish = "exact result" if not compare else "exact ⟨result, by decide⟩"
    return f"""
def sourceOutcome (out : List Int) : Prop := {source}
set_option maxRecDepth 8192 in
theorem checkedUpdateResult :
    ((∃ out, sourceOutcome out) ∧ ∀ out, sourceOutcome out → out = {ys}){compare} := by
  have prior := {proof} {xs} {lo} {hi} ({v}) (by unfold fillDomain; decide){valid}
  have same := {equivalence}
  have unique := updateResult {xs} {ys} {lo} {hi} ({effect}) (by decide) (by decide)
  have result : (∃ out, sourceOutcome out) ∧ ∀ out, sourceOutcome out → out = {ys} := by
    constructor
    · obtain ⟨⟨out,r⟩,run⟩ := {('prior.1' if guarded else 'prior.1.1')}
      have post := {('prior.2.1' if guarded else 'prior.1.2')} _ run
      have eq : r = none := post.1
      subst r
      exact ⟨out,(same out).mpr run⟩
    · intro out h
      exact unique out ({('prior.2.1' if guarded else 'prior.1.2')} _ ((same out).mp h)).2
  {finish}
"""


def inspect(raw, symbol, use, data, unit, revision, name):
    from .list_caller import checked, RESULT_SCOPE
    parsed = fill.inspect_fill(data, use["unit"])
    _, mode, _, _, update, rules, claim = parsed
    require(rules == use["requires"] and claim in [c["text"] for c in unit["clauses"] if c["kind"] == "ensures"],
            "Expected the exact update contract and its ordered input conditions.")
    bindings, named, gap, line, xs, lo, hi, v, expected = parse(raw, symbol, use, mode)
    text, inventory = fill.module(data, use["unit"], claim, rules, parsed)
    root = Path(__file__).parent
    text += (root / "ListCaller.lean").read_text().split("def literalItem")[0] + "end AnyProof.Flow\n"
    text += (root / "FillBoundary.lean").read_text()
    assertion = "none" if expected is None else f"(some {expected})"
    divides = update and update[0] in ("//", "%")
    safe = 0 <= lo <= hi <= len(xs) and (not divides or v != 0 or lo == hi)
    domain = f"0 ≤ ({lo} : Int) ∧ ({lo} : Int) ≤ ({hi}) ∧ ({hi} : Int) ≤ ({xs} : List Int).length"
    if divides:
        domain += f" ∧ (({v} : Int) ≠ 0 ∨ ({lo} : Int) = ({hi}))"
    source = f"{list(raw)} {bindings} {named} {gap} .{mode} {xs} ({lo}) ({hi}) ({v}) {assertion}"
    text += f"""
set_option maxRecDepth 8192 in
theorem checkedUpdateInput :
    updateCaller {source} = true ∧
    {'' if safe else '¬'}({domain}) := by decide
"""
    added = {"checkedUpdateInput", "AnyProof.Flow.updateResult"}
    row = dict(target=use["path"]+":"+use["unit"], requirement=" and ".join(rules), line=line,
               status="proved" if safe else "refuted", scope=RESULT_SCOPE)
    if safe:
        ops = {"+": operator.add, "-": operator.sub, "*": operator.mul,
               "//": operator.floordiv, "%": operator.mod}
        ys = xs.copy()
        for i in range(lo, hi):
            ys[i] = ops[update[0]](xs[i], v) if update else v
        text += result_proof(parsed, fill_guard.peel(data)[0] is not None, xs, lo, hi, v, ys, expected)
        added.add("checkedUpdateResult")
        row["modeled_result"] = str(ys)
        note = f"Modeled list after the call is {ys}."
        if expected is not None:
            row.update(asserted_result=str(expected), requirement=f"updated list == {expected}",
                       status="proved" if expected == ys else "refuted")
            note += f" Caller expects {expected}."
    else:
        note = (f"Range [{lo}, {hi}) violates bounds for length {len(xs)}."
                if not 0 <= lo <= hi <= len(xs) else "Zero divisor on a nonempty range.")
    caller, checked_names = update_caller.certificate(
        raw, symbol, use, source, mode, xs, lo, hi, v, expected, ys if safe else None)
    text += caller
    added.update(checked_names)
    text += "".join(f"#print axioms {key}\n" for key in sorted(added))
    axioms = checked(text, frozenset(inventory | added), revision)
    row["list_certificate"] = dict(format="anyproof-lean-list-update-call-v2",
        files={name: digest(raw), use["path"]: digest(data)}, theorem_sha256=digest(text.encode()), axioms=list(axioms))
    if safe:
        row["caller_outcome"] = "return_none" if row["status"] == "proved" else "assertion_error"
        note += " Lean checked the caller block and its assertion outcome."
    else:
        note += " Caller execution is unchecked beyond the invalid call."
    row["note"] = note + " Assumes static local imports and CPython 3.12 with assertions enabled."
    return row
