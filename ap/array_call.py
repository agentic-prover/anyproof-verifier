"""One positional forwarding call to a signed slice update."""
from pathlib import Path
import re

from . import call_bindings, kernel, native_fill, related_inputs
from .core import digest, require
from .native_names import check_names

FORMAT = "anyproof-lean-forwarded-array-v1"
HEADER = rb"\b(?:void|fn)\s+([a-zA-Z][a-zA-Z0-9_]*)\s*\("


def matches(raw, lang):
    return native_fill.matches(raw, lang) and len(re.findall(HEADER, raw)) >= 2


def split(raw, lang, symbol):
    """The Lean reader independently binds both fragments to the untouched file."""
    require(matches(raw, lang) and b"/" not in raw, "Expected two uncommented array functions.")
    first, second = list(re.finditer(HEADER, raw))
    helper, caller = first[1].decode(), second[1].decode()
    cut = raw.rfind(b"}", first.end(), second.start()) + 1
    require(cut and helper != caller, "Expected a distinct helper before the forwarding function.")
    before, after = raw[:cut], raw[cut:]
    body = before + (b"}" if lang == "java" else b"")
    prefix = symbol.rpartition(".")[0]+"." if lang == "java" else ""
    require(symbol == prefix+caller, "Select the forwarding function.")
    parsed = native_fill.inspect_fill(body, lang, prefix+helper)
    f, mode, _, _, _ = parsed
    require(f.get("adjust") in ("add", "sub", "mul") and helper not in [f.get(k) for k in ("buf","lo","hi","val")],
            "Expected an unshadowed signed addition, subtraction or multiplication helper.")
    parsed, exported = wrapper(lang, parsed, caller, after)
    return parsed, body, prefix+helper, before, after, caller, exported


def wrapper(lang, parsed, caller, after):
    """Read one complete forwarding declaration against its immediate target."""
    f, mode = parsed[:2]
    helper = f["fn"]
    check_names(lang, caller, [])
    tokens = re.findall(r"[A-Za-z0-9_]+|==|<=|>=|[^ \t\r\n]", after.decode())
    marker = {"c":"static", "cpp":"static", "java":"public", "rust":"pub"}[lang]
    exported = tokens[:1] == [marker]
    head = native_fill.pattern(lang, mode, False, False).split(" { ")
    signature = head[1 if lang == "java" else 0].split()[1:]
    parsed = call_bindings.bind(lang, parsed, caller, signature, tokens[int(exported):])
    names = dict(parsed[0], fn=caller)
    params = [names[k] for k in call_bindings.ROLES if k in names]
    expected = [names[t[1:]] if t.startswith("@") else t for t in signature]
    from . import array_guard
    call = [helper, "(", params[0]] + [t for n in params[1:] for t in (",", n)] + [")", ";"]
    kind = array_guard.form(lang, mode, names, tokens[int(exported):], expected, call)
    if kind != "direct" or "guard" in parsed[0]:
        parsed = (dict(parsed[0], guard=kind), *parsed[1:])
    return parsed, exported


def is_helper(raw, symbol):
    """Route the first name only. split validates its full qualification and both bodies."""
    first = re.search(HEADER, raw)
    return bool(first and symbol and first[1].decode() == symbol.rsplit(".", 1)[-1])


def inspect_helper(raw, lang, symbol):
    """Recover the helper's own domain without inheriting narrower caller assumptions."""
    from . import array_chain
    if array_chain.matches(raw):
        return array_chain.resolve(raw, lang, symbol)[0][0]
    _, second = list(re.finditer(HEADER, raw))
    owner = symbol.rpartition(".")[0] + "." if lang == "java" else ""
    caller = owner + second[1].decode()
    parsed, body, helper, _, after, name, exported = split(raw, lang, caller)
    require(symbol == helper, "Expected the exact qualified helper name.")
    original = native_fill.inspect_fill(body, lang, helper)
    fields = original[0]
    params = dict(parsed[0], fn=fields["fn"])
    fields["forward"] = (params, name, exported, len(after))
    return original


def helper_source(fields, mode, lang, raw):
    """Keep the entire source in the theorem, including the independently parsed caller."""
    prefix, source = native_fill.java_owner(fields, raw)
    if "forward" not in fields:
        return prefix, source
    if "chain" in fields:
        from . import array_chain
        return array_chain.selection(fields, mode, lang, raw, standalone=True)
    params, name, exported, size = fields["forward"]
    ids = native_fill.source_literals(params, ())[0]
    grammar = Path(__file__).with_name("ArrayCall.lean").read_text(encoding="utf8")
    prefix += grammar[:grammar.index("def forwardAccept")] + "end AnyProof.Flow\n"
    prefix += Path(__file__).with_name("ArrayHelper.lean").read_text(encoding="utf8")
    return prefix, (f"(selectArrayHelper .{lang} .{mode} ⟨{ids}⟩ {list(name.encode())} "
                    f"{str(exported).lower()} {size} {source})")


def requirements(raw, lang, symbol, saved):
    from . import array_chain
    if array_chain.matches(raw):
        return array_chain.requirements(raw, lang, symbol, saved)
    return stored_requirements(saved, split(raw, lang, symbol)[2])


def stored_requirements(saved, helper):
    if not saved:
        return []
    from . import contracts
    unit = saved["units"].get(helper)
    require(unit and not (unit.get("waived") or unit.get("example_conflict") or unit.get("translation_issue")
                          or contracts.scope_changes(unit)), "Refresh and resolve the array helper contract first.")
    return [c["text"] for c in unit["clauses"] if c["kind"] == "requires"]


def prepare(raw, lang, symbol, claim, rules, helper_rules):
    from . import array_chain
    if array_chain.matches(raw):
        return array_chain.prepare(raw, lang, symbol, claim, rules, helper_rules)
    parts = split(raw, lang, symbol)
    parsed = parts[0]
    require(claim is None or claim == parsed[-1], "Expected the helper's exact array post-state.")
    problem = related_inputs.analyze(parsed, rules)
    require(problem.fault is None, "Caller conditions allow overflow in the forwarded update.")
    require(isinstance(helper_rules, list), "Expected ordered helper conditions.")
    helper = native_fill.inspect_fill(parts[1], lang, parts[2])
    domain = helper[-2]
    target = None
    if helper_rules and helper_rules not in (domain, domain[:-1]):
        target = related_inputs.analyze(helper, helper_rules)
    return parts, problem, target


def module(raw, lang, symbol, claim, rules, helper_rules, prepared):
    parts, problem, target = prepared
    parsed, body, helper, before, after, caller, exported = parts
    f, mode, flags, domain, _ = parsed
    # Use the two-scope reader for Java declaration prefixes too. It binds
    # the full file once, including when the parameter names coincide.
    if f["adjust"] == "mul" or f["fn"] == caller or "package" in f or "public_class" in f:
        return call_bindings.module(raw, lang, symbol, claim, rules, helper_rules, prepared)
    text, names = related_inputs.evidence(body, lang, helper, claim, rules, parsed, problem)
    text += Path(__file__).with_name("ArrayCall.lean").read_text(encoding="utf8")
    ids, style, owner = native_fill.source_literals(f, flags)
    args = f".{lang} .{mode} .{f['adjust']}"
    terms = target.clauses if target else []
    # Access and canonical fits conditions are checked by forwardAccept and forwardSound.
    bound = helper_rules if target else domain[:-1]
    text += f"""
def forwardSource : Bytes := {list(raw)}
def helperPairs : List PairClause := [{', '.join(terms)}]
attribute [local simp] helperPairs operandInput operandOnly
set_option maxRecDepth 4096 in
theorem checkedForward :
    forwardAccept {args} {str(f['compound']).lower()} {owner} ⟨{ids}⟩ ⟨{style}⟩
      (forwardSource.take {len(before)}) (forwardSource.drop {len(before)}) {list(caller.encode())} {str(exported).lower()}
      forwardSource {list(symbol.encode())} {list(claim.encode())} {[list(r.encode()) for r in domain]} = true ∧
    pairRules .{lang} .{mode} ⟨{ids}⟩ callerPairs = {[list(r.encode()) for r in rules]} ∧
    pairRules .{lang} .{mode} ⟨{ids}⟩ helperPairs = {[list(r.encode()) for r in bound]} ∧
    forwardingMeaning {args} callerPairs helperPairs := by
  refine ⟨by decide, checkedPairs.1, by decide, forwardSound _ _ _ _ _ checkedPairs.2.2 ?_ ?_⟩
  · intro v h
    simp at h ⊢
    all_goals omega
  · intro x v h
    simp at h ⊢
    all_goals omega
#print axioms checkedForward
#print axioms AnyProof.Flow.forwardSound
"""
    return text, names | {"checkedForward", "AnyProof.Flow.forwardSound"}


def prove(raw, lang, symbol, claim, rules, replay, helper_rules):
    from . import array_chain
    if array_chain.matches(raw):
        return array_chain.prove(raw, lang, symbol, claim, rules, replay, helper_rules)
    prepared = prepare(raw, lang, symbol, claim, rules, helper_rules)
    require(claim is not None, "Supply the forwarded update claim.")
    text, inventory = module(raw, lang, symbol, claim, rules, helper_rules, prepared)
    helper = prepared[0][2]
    header = dict(status="kernel_checked", sha256=digest(raw), language=lang, symbol=symbol,
                  claim=claim, requires=rules)
    receipt = dict(format=FORMAT, helper=helper, helper_requires=helper_rules, theorem_sha256=digest(text.encode()))
    if replay is not None:
        require(isinstance(replay, dict) and all(replay.get(k) == v for k,v in header.items()),
                "Changed array caller or contract.")
        proof = replay.get("proof")
        require(isinstance(proof, dict) and all(proof.get(k) == v for k,v in receipt.items())
                and proof.get("theorem", text) == text, "Changed helper obligations or forwarding proof.")
    axioms = kernel.check_lean_module(text, inventory)
    scope = (native_fill.SCOPE[lang] + (native_fill.POINTER if lang in ("c","cpp") else "") +
             "One direct call to the local definition with unchanged arguments. Caller conditions imply "
             "the helper input requirements and safe signed 32-bit arithmetic, including scalar obligations "
             "on empty slices. Assumes exclusive access, standard operations, well-formed source, unchanged "
             "preprocessing and binding, restricted source semantics and Lean kernel. Excludes compilation, "
             "linking, runtime failures and other helper claims.")
    return dict(**header, end_to_end="not established", scope=scope,
                proof=dict(**receipt, prover="Lean 4", theorem=text, axioms=axioms, trusted_boundary=scope))


def suggestion(raw, lang, contract):
    """Reuse current helper requirements as tentative caller intent, never as evidence."""
    names = re.findall(HEADER, raw)
    from . import array_chain
    if array_chain.matches(raw):
        return array_chain.suggestion(raw, lang, contract)
    if len(names) != 2:
        return {}
    targets = [k for k in contract["units"] if k.rsplit(".", 1)[-1] == names[1].decode()]
    if len(targets) != 1:
        return {}
    symbol, = targets
    unit = contract["units"][symbol]
    if any(unit.get(k) for k in ("waived", "translation_issue", "example_conflict", "clauses")):
        return {}
    parsed, body, helper, *_ = split(raw, lang, symbol)
    rules = requirements(raw, lang, symbol, contract)
    # A helper without recorded caller constraints gives no independent basis
    # for narrowing inputs. Ask for review instead of adopting a stronger scope.
    original = native_fill.inspect_fill(body, lang, helper)
    if not rules or rules == original[-2]:
        return {}
    if parsed[0] != original[0]:
        related_inputs.analyze(original, rules)
        rules = [call_bindings.translate(rule, original[0], parsed[0]) for rule in rules]
    allowed = related_inputs.analyze(parsed, rules)
    extra = call_bindings.additional_bounds(parsed, rules) if allowed.fault else []
    return dict(symbol=symbol, helper=helper, status="proposal_only", requires=rules+extra,
                ensures=[parsed[-1]], additional_conditions=extra,
                guidance="Review inherited helper requirements and any additional overflow conditions "
                         "against callers. Check scalar conditions even on empty slices. "
                         "Certify the forwarding function before relying on this proposal.")
