"""Checked source paths through local positional array wrappers."""
from pathlib import Path
import re

from . import array_call, array_guard, call_bindings, kernel, native_fill, related_inputs
from .core import digest, require

FORMAT = "anyproof-lean-array-chain-v1"


def matches(raw):
    count = len(re.findall(array_call.HEADER, raw))
    return count > 2 or (count == 2 and re.search(rb"\bif\b", raw) is not None)


def read(raw, lang, symbol, *, shared=False):
    """Read a strict chain or resolve the selected path through earlier local definitions."""
    require(array_call.matches(raw, lang) and b"/" not in raw, "Expected a local array chain.")
    headers = list(re.finditer(array_call.HEADER, raw))
    names = [h[1].decode() for h in headers]
    require(len(set(names)) == len(names), "Expected distinct local definitions.")
    prefix = symbol.rpartition(".")[0] + "." if lang == "java" else ""
    qualified = [prefix + n for n in names]
    require(symbol in qualified, "Select a definition in this array chain.")
    ends = [raw.rfind(b"}", a.end(), b.start()) + 1 for a, b in zip(headers, headers[1:])]
    require(all(ends), "Incomplete forwarding definition.")
    close = b"}" if lang == "java" else b""
    base = native_fill.inspect_fill(raw[:ends[0]] + close, lang, qualified[0])
    require(base[0].get("adjust") in ("add", "sub", "mul"), "Expected signed addition, subtraction or multiplication.")
    scopes, links, parents = [base], [], []
    positions = {name: i for i, name in enumerate(names)}
    for i, start in enumerate(ends, 1):
        fragment = raw[start:ends[i]] + close if i < len(ends) else raw[start:]
        call = re.search(rb"[{};]\s*(?!if\b)([A-Za-z][A-Za-z0-9_]*)\s*\(", fragment)
        require(call is not None, "Expected a single direct local call.")
        target = positions.get(call[1].decode(), -1)
        require(0 <= target < i and (shared or target == i-1),
                "Expected an earlier local target without recursion.")
        parents.append(target)
        prior = scopes[target]
        parsed, exported = array_call.wrapper(lang, prior, names[i], fragment)
        fields = dict(parsed[0], fn=names[i])
        scopes.append((fields, *parsed[1:]))
        links.append((fields, exported))
    base[0].update(chain=links, forward=len(raw)-ends[0])
    selected = qualified.index(symbol)
    if any(f.get("guard", "direct") != "direct" for f, _ in links):
        base[0]["guarded"] = True
        if any(f.get("guard", "").startswith(("early_", "bare_")) for f, _ in links):
            base[0]["early"] = True
    elif parents == list(range(len(links))):
        return scopes, selected
    path = []
    while selected:
        path.append(selected)
        selected = parents[selected-1]
    path.reverse()
    base[0].update(parents=parents, path=path)
    return [base] + [scopes[i] for i in path], len(path)


def resolve(raw, lang, symbol):
    """Return only obligations reachable from this entry, ordered from leaf to entry."""
    scopes, index = read(raw, lang, symbol, shared=True)
    return scopes[:index+1], index


def requirements(raw, lang, symbol, saved):
    scopes, index = resolve(raw, lang, symbol)
    prefix = symbol.rpartition(".")[0] + "." if lang == "java" else ""
    return [array_call.stored_requirements(saved, prefix + p[0]["fn"]) for p in scopes[:index]]


def prepare(raw, lang, symbol, claim, rules, helper_rules):
    scopes, index = resolve(raw, lang, symbol)
    entry = scopes[index]
    require(index and claim == entry[-1], "Expected the selected wrapper's exact update.")
    problem = related_inputs.analyze(entry, rules)
    require(problem.fault is None, "The entry conditions permit signed overflow.")
    require(isinstance(helper_rules, list) and len(helper_rules) == index,
            "Expected requirements for every downstream function.")
    targets = []
    for scope, conditions in zip(scopes, helper_rules):
        require(isinstance(conditions, list), "Expected ordered downstream requirements.")
        domain = scope[-2]
        if not conditions or conditions in (domain, domain[:-1]):
            targets.append(([], domain[:-1]))
        else:
            targets.append((related_inputs.analyze(scope, conditions).clauses, conditions))
    return scopes, index, problem, targets


def suggestion(raw, lang, contract):
    """Merge translated preconditions, retaining the source of each requirement."""
    name = re.findall(array_call.HEADER, raw)[-1].decode()
    symbol, = [s for s in contract["units"] if s.rsplit(".", 1)[-1] == name]
    unit = contract["units"][symbol]
    if any(unit.get(k) for k in ("waived", "translation_issue", "example_conflict", "clauses")):
        return {}
    scopes, index = resolve(raw, lang, symbol)
    entry = scopes[index]
    rules = entry[-2][:-1]
    for scope, cs in zip(scopes, requirements(raw, lang, symbol, contract)):
        if not cs or cs in (scope[-2], scope[-2][:-1]):
            continue
        related_inputs.analyze(scope, cs)
        for rule in cs[len(scope[-2])-1:]:
            mapped = call_bindings.translate(rule, scope[0], entry[0])
            if mapped not in rules:
                rules.append(mapped)
    if len(rules) == len(entry[-2])-1:
        return {}
    allowed = related_inputs.analyze(entry, rules)
    extra = call_bindings.additional_bounds(entry, rules) if allowed.fault else []
    prefix = symbol.rpartition(".")[0] + "." if lang == "java" else ""
    return dict(symbol=symbol, helper=prefix + scopes[-2][0]["fn"], status="proposal_only",
                requires=rules+extra, ensures=[entry[-1]], additional_conditions=extra,
                guidance="Review all downstream requirements and certify the selected entry separately.")


def selection(fields, mode, lang, raw, standalone=False):
    prefix, source = native_fill.java_owner(fields, raw)
    text = Path(__file__).with_name("ArrayChain.lean").read_text(encoding="utf8")
    if standalone:
        grammar = Path(__file__).with_name("ArrayCall.lean").read_text(encoding="utf8")
        prefix += grammar[:grammar.index("def forwardAccept")] + "end AnyProof.Flow\n"
        text = text.split("end AnyProof.Flow", 1)[0] + "end AnyProof.Flow\n"
    if "parents" in fields:
        paths = Path(__file__).with_name("ArrayPaths.lean").read_text(encoding="utf8")
        if fields.get("guarded"):
            text = array_guard.prelude(text, paths, standalone, early=fields.get("early", False))
        else:
            text += paths
        return path_selection(fields, mode, lang, prefix+text, source)
    prefix += text + "\nopen AnyProof.Flow\n"
    links = []
    for i, (f, exported) in enumerate([(fields, False)] + fields["chain"]):
        ids = native_fill.source_literals(f, ())[0]
        prefix += f"def scope{i} : FillNames := ⟨{ids}⟩\n"
        if i:
            links.append(f"(scope{i}, {str(exported).lower()})")
    return prefix, (f"(chainBody .{lang} .{mode} scope0 [{', '.join(links)}] "
                    f"{fields['forward']} {source})")


def path_selection(fields, mode, lang, prefix, source):
    """Share the same Lean binders between file order and the checked call path."""
    prefix += "\nopen AnyProof.Flow\n"
    selected = {position: f"scope{i}" for i, position in enumerate([0] + fields["path"])}
    names, edges = [], []
    for i, (f, exported) in enumerate([(fields, False)] + fields["chain"]):
        name = selected.get(i, f"sibling{i}")
        names.append(name)
        ids = native_fill.source_literals(f, ())[0]
        prefix += f"def {name} : FillNames := ⟨{ids}⟩\n"
        if i:
            parent = names[fields["parents"][i-1]]
            edge = f"({name}, {str(exported).lower()}, {parent}.fn)"
            if fields.get("early"):
                kind = array_guard.edge_test(f.get("guard", "direct"))
                prefix += f"def e{name} : EdgeTest := {kind}\ndef g{name} := e{name}.normal\n"
                edge = f"({edge}, e{name})"
            elif fields.get("guarded"):
                prefix += f"def g{name} : SliceGuard := .{f.get('guard', 'direct')}\n"
                edge = f"({edge}, g{name})"
            edges.append(edge)
    path = [names[i] for i in fields["path"]]
    reader = "pathBody"
    if fields.get("guarded"):
        tag = "e" if fields.get("early") else "g"
        path = [f"({name}, {tag}{name})" for name in path]
        reader = "earlyBody" if fields.get("early") else "guardBody"
    return prefix, (f"({reader} .{lang} .{mode} scope0 [{', '.join(edges)}] [{', '.join(path)}] "
                    f"{fields['forward']} {source})")


def module(raw, lang, symbol, claim, rules, prepared, failure=None):
    scopes, index, problem, targets = prepared
    fields, mode, flags, domain, _ = scopes[0]
    _, style, owner = native_fill.source_literals(fields, flags)
    prefix, source = selection(fields, mode, lang, raw)
    # Keep the common execution model and the rule syntax. The two-function
    # readers and their execution theorem are not needed by the chain reader.
    text = call_bindings.prelude(fields["adjust"])
    text = text[:text.index("inductive StorePC")] + text[text.index("structure StoreStyle"):]
    text = text[:text.index("def forwardAccept")] + text[text.index("def operandOnly"):]
    end = text.index("namespace AnyProof.Flow", text.index("theorem forwardSound"))
    text = text[:text.index("inductive ForwardRun")] + "end AnyProof.Flow\n" + text[end:]
    text = text[:text.index("def boundCall")] + "end AnyProof.Flow\n" + prefix
    names, checks = [], []
    for i, (terms, cs) in enumerate(targets + [(problem.clauses, rules)]):
        names.append(f"req{i}")
        text += f"def req{i} : List PairClause := [{', '.join(terms)}]\n"
        checks.append(f"pairRules .{lang} .{mode} scope{i} req{i} == {[list(r.encode()) for r in cs]}")
    args = f".{lang} .{mode} .{fields['adjust']}"
    compound = str(fields["compound"]).lower()
    qualify = f"{owner} ++ [46] ++ " if lang == "java" else ""
    checks += [f"({qualify}scope{index}.fn) == {list(symbol.encode())}",
               f"updatePost .{mode} .{fields['adjust']} scope{index} == {list(claim.encode())}"]
    if failure and fields.get("guarded"):
        j, point = failure
        reached = array_guard.reach(index, j)
        checks.append(f"{str(point.cell is not None).lower()} || {reached}.all (fun g => g == .direct)")
    check = " &&\n      ".join(f"({term})" for term in checks)
    x, v = problem.witness
    if failure:
        j, (k, cell, scalar) = failure
        atoms, conditions = targets[j]
        short = scopes[j][-2][:-1] + [conditions[len(scopes[j][-2])-1+k]]
        xs = "[]" if cell is None else f"[({cell})]"
        n = int(cell is not None)
        witness = Path(__file__).with_name("CallerWitness.lean").read_text(encoding="utf8")
        text += witness[:witness.index("def rejectedCall")] + "end AnyProof.Flow\n"
        text += f"""
def unmet : PairClause := {atoms[k]}
attribute [local simp] {' '.join(names)} unmet emptyCall singleCall pairInput PairClause.holds
  PairExpr.eval PairAtom.eval SignedRange.holds InputInterval.contains SignedCmp.test fits32
  operandInput operandOnly
set_option maxRecDepth 4096 in
theorem checkedChainFailure :
    adjustAccept {args} {compound} {owner} scope0 ⟨{style}⟩ {source}
      ({qualify}scope0.fn) (updatePost .{mode} .{fields['adjust']} scope0)
      {[list(r.encode()) for r in domain]} = true ∧
    ({check}) = true ∧ req{j}[{k}]? = some unmet ∧
    pairRules .{lang} .{mode} scope{j} [unmet] = {[list(r.encode()) for r in short]} ∧
    fillDomain .{mode} {xs} 0 {n} ∧ {n} ≤ storeCap .{lang} ∧
    callDomain req{index} {xs} 0 {n} ({scalar}) ∧ ¬ callDomain [unmet] {xs} 0 {n} ({scalar}) ∧
    ¬ callDomain req{j} {xs} 0 {n} ({scalar}) := by
  refine ⟨by decide, by decide, rfl, by decide, by simp [fillDomain], by decide, ?_, ?_, ?_⟩
  all_goals simp <;> omega
#print axioms checkedChainFailure
"""
        if fields.get("early"):
            return text + "#print axioms AnyProof.Flow.earlyCorrespondence\n", {
                "checkedChainFailure", "AnyProof.Flow.earlyCorrespondence"}
        return text, {"checkedChainFailure"}
    extra, safety, more = call_bindings.arithmetic(scopes[index], rules)
    text += extra
    text += f"""
attribute [local simp] {' '.join(names)} pairInput PairClause.holds PairExpr.eval PairAtom.eval
  SignedRange.holds InputInterval.contains SignedCmp.test Adjust.eval fits32 operandInput operandOnly
set_option maxRecDepth 4096 in
theorem checkedChain :
    adjustAccept {args} {compound} {owner} scope0 ⟨{style}⟩ {source}
      ({qualify}scope0.fn) (updatePost .{mode} .{fields['adjust']} scope0)
      {[list(r.encode()) for r in domain]} = true ∧
    ({check}) = true ∧ pairInput req{index} ({x}) ({v}) ∧
    """
    if fields.get("guarded"):
        text += array_guard.proof(args, index, scopes, safety)
        inventory = {"checkedChain", "AnyProof.Flow.guardSound", "AnyProof.Flow.pairAgreement",
                     "AnyProof.Flow.adjustAgreement", "AnyProof.Flow.indexedTranslation"}
    else:
        text += f"""chainMeaning {args} req{index} [{', '.join(reversed(names[:-1]))}] := by
  refine ⟨by decide, by decide, by simp <;> omega,
          chainSound _ _ _ _ _ (pairAgreement _ _ _ _ ?_) ?_ ?_⟩
  · intro x v h
    simp at h ⊢
    {safety}
  · intro v h
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    simp at h ⊢
    all_goals (repeat' constructor) <;> omega
  · intro x v h
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    simp at h ⊢
    all_goals (repeat' constructor) <;> omega
"""
        inventory = {"checkedChain", "AnyProof.Flow.chainSound", "AnyProof.Flow.chainSteps",
                 "AnyProof.Flow.pairAgreement", "AnyProof.Flow.adjustAgreement", "AnyProof.Flow.indexedTranslation"}
    inventory.update(more)
    if fields.get("early"):
        inventory.update({"AnyProof.Flow.earlyCorrespondence", "AnyProof.Flow.earlyRunIff", "AnyProof.Flow.liftEarly"})
    return text + "".join(f"#print axioms {n}\n" for n in sorted(inventory)), inventory


def prove(raw, lang, symbol, claim, rules, replay, helper_rules):
    prepared = prepare(raw, lang, symbol, claim, rules, helper_rules)
    scopes, index = prepared[:2]
    text, inventory = module(raw, lang, symbol, claim, rules, prepared)
    header = dict(status="kernel_checked", sha256=digest(raw), language=lang, symbol=symbol,
                  claim=claim, requires=rules)
    receipt = dict(format=FORMAT, helper=[p[0]["fn"] for p in scopes[:index]],
                   helper_requires=helper_rules, theorem_sha256=digest(text.encode()))
    if replay is not None:
        require(isinstance(replay, dict) and all(replay.get(k) == v for k, v in header.items()),
                "Changed array chain source or contract.")
        proof = replay.get("proof")
        require(isinstance(proof, dict) and all(proof.get(k) == v for k, v in receipt.items())
                and proof.get("theorem", text) == text, "Changed array chain requirements or proof.")
    axioms = kernel.check_lean_module(text, inventory)
    scope = (native_fill.SCOPE[lang] + (native_fill.POINTER if lang in ("c", "cpp") else "") +
             f"Checks {index} direct positional calls under the selected entry conditions. "
             "Assumes well-formed source, unchanged preprocessing and local binding, exclusive access, "
             "restricted source semantics and Lean kernel. Excludes compilation, runtime failures and "
             "independent correctness for other entry conditions.")
    if scopes[0][0].get("guarded"):
        scope += " Strict slice guards skip downstream calls on empty ranges. Earlier obligations still apply."
    return dict(**header, end_to_end="not established", scope=scope,
                proof=dict(**receipt, prover="Lean 4", theorem=text, axioms=axioms, trusted_boundary=scope))


def failure_report(raw, lang, symbol, claim, rules, helper_rules, prepared):
    """Check a violating input against the selected entry and the exact unmet clause."""
    from . import caller_witness
    scopes, index, _, targets = prepared
    for j in reversed(range(index)):
        if not targets[j][0]:
            continue
        guarded = any(p[0].get("guard", "direct") != "direct" for p in scopes[j+1:])
        point = caller_witness.find(scopes[index], rules, scopes[j], helper_rules[j], nonempty=guarded)
        if point is None:
            continue
        text, names = module(raw, lang, symbol, claim, rules, prepared, (j, point))
        axioms = kernel.check_lean_module(text, names)
        k, cell, scalar = point
        values = dict(buf=[] if cell is None else [cell], lo=0, hi=int(cell is not None), val=scalar)

        def inputs(fields):
            return {fields[key]: values[key] for key in call_bindings.ROLES if key in fields}

        helper = (symbol.rpartition(".")[0]+"." if lang == "java" else "") + scopes[j][0]["fn"]
        rule = helper_rules[j][len(scopes[j][-2])-1+k]
        return dict(status="proof_withheld", end_to_end="not established", category="array_call_mismatch",
                    sha256=digest(raw), language=lang, symbol=symbol, claim=claim, requires=rules,
                    reason=f"{symbol} allows inputs excluded by {helper}'s requirement {rule}.",
                    next_step="Review the downstream requirement and the entry conditions.",
                    scope="Incompatible entry and downstream input domains under unchanged positional forwarding. "
                          "Runtime failure and reachability from external callers are unchecked.",
                    counterexample=dict(inputs=inputs(scopes[index][0]), helper=helper,
                                        helper_inputs=inputs(scopes[j][0]), helper_requires=helper_rules,
                                        unmet_requirement=rule),
                    counterexample_check="kernel_checked",
                    counterexample_proof=dict(prover="Lean 4", theorem=text,
                                              theorem_sha256=digest(text.encode()), axioms=axioms))
    return None
