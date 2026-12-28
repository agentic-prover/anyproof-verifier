"""Language-neutral selection, evidence and execution. Adapters own syntax."""

import argparse
import ast
import json

from . import integer_adapter, recipes
from .core import require, solver_session

ADAPTERS = [integer_adapter]


def with_example_conflict(plan, unit):
    """Keep the formula verdict separate from agreement with independent examples."""
    conflict = unit.get("example_conflict")
    review = unit.get("example_review")
    if not (conflict or review) or plan["claim_source"] != "requested":
        return plan
    note = ""
    if conflict:
        plan["example_conflict"] = conflict
        note = "An example disagrees. " + conflict
    if review:
        plan["example_review"] = review
        note = (note + " " + review).strip()
    if plan["status"] == "proved":
        plan["status"] = "review_required"
        note = "Requested claim proved in the model. " + note
    plan["notes"].insert(0, note)
    plan["steps"][0]["reason"] = note + " " + plan["steps"][0]["reason"]
    return plan


def inferred_plan(db, name, symbol, claim):
    """Rebuild model results from source alone, ignoring stored or agent-written evidence."""
    from . import affixes, batches, contracts, examples, limits, ranges, units
    from .core import digest
    if name.endswith(".py") and symbol in ("clamp", "clip", "clamp_value"):
        engine = ranges
    elif name.endswith(".py") and symbol in batches.NAMES:
        engine = batches
    elif name.endswith(".py") and symbol in affixes.NAMES:
        engine = affixes
    elif name.endswith(".py"):
        engine = examples
    elif name.endswith(".ts") and symbol.endswith(("PositiveLimit", "ActionLimit")):
        engine = limits
    else:
        return
    with (db.root / name).open("rb") as stream:
        raw = stream.read(65537)
    if len(raw) > 65536:
        return
    _, found = units.extract(name, raw)
    matches = [u for u in found if u["name"] == symbol]
    if len(matches) != 1:
        return
    unit = dict(matches[0], clauses=[], next=1)
    sha = digest(raw)
    contract = dict(path=name, units={symbol: unit}, sha256=sha)
    saved_claims = set()
    scope_reviews = []
    if engine is batches:
        saved = contracts.load(db, name)
        stored = (saved or {}).get("units", {}).get(symbol)
        if stored and any(c["kind"] == "requires" for c in stored["clauses"]):
            require(saved["sha256"] == sha, "Refresh the batch contract after editing its source.")
            scope_reviews = contracts.scope_changes(stored)
            for cl in stored["clauses"]:
                if cl["kind"] == "requires":
                    contracts.add(unit, "requires", cl["text"], "input condition")
        if claim:
            contracts.add(unit, "raises" if claim.startswith("ValueError when ") else "ensures",
                          claim, "planner request")
    if engine is examples:
        from . import composition
        # Only input requirements constrain which docstring examples are in scope.
        # Rebuild the output model independently and never reuse saved verdicts.
        saved = contracts.load(db, name)
        if saved and saved["sha256"] == sha:
            stored = saved["units"].get(symbol)
            if stored and not claim:
                scope_reviews = contracts.scope_changes(stored)
            for cl in (stored or {}).get("clauses", []):
                if cl["kind"] == "requires":
                    contracts.add(unit, "requires", cl["text"], "input condition")
                elif not claim and cl["kind"] == "ensures" and examples.named_equality(cl["text"]):
                    if cl["origin"] in ("agent", "confirmed via CLI"):
                        contracts.add(unit, "ensures", cl["text"], cl["origin"])
                        saved_claims.add(cl["text"])
                    elif cl["origin"] == examples.ORIGIN:
                        # Refit from live examples. A previous guess alone carries no authority.
                        contracts.add(unit, "ensures", cl["text"], examples.ORIGIN)
        request = None
        normalized = " ".join(claim.lower().split()).removesuffix(".")
        if (claim.isprintable() and len(claim) <= 200
                and composition.operational_match(composition.operational_phrases({}), "effects", normalized)):
            request = contracts.add(unit, "effects", claim, "planner request")
        elif claim and len(claim) <= 200 and claim.isprintable() and (
                "*" in claim or " if " in claim or claim == "type(result) is int" or examples.named_equality(claim)):
            request = contracts.add(unit, "ensures", claim, "planner request")
        examples.infer(db, contract, raw, request=request)
        examples.ensure_current(db, contract)
        if unit.get("translation_issue"):
            raise ValueError(unit["translation_issue"])
    else:
        engine.infer(contract, raw)
        if unit.get("translation_issue"):
            raise ValueError(unit["translation_issue"])
    results = [dict(claim=c["text"], **c["evidence"]) for c in unit["clauses"]
               if c.get("evidence") and (not claim or claim == c["text"])]
    if unit.get("example_conflict") and claim and not results:
        results.append(dict(claim=claim, tool=examples.TOOL, status="review_required",
                            note="Requested claim unchecked. Resolve the conflicting example first."))
    elif unit.get("example_conflict") and not claim:
        results.append(dict(claim="Match the literal examples", tool=examples.TOOL,
                            status="refuted", note=unit["example_conflict"]))
    if not results:
        return
    results.sort(key=lambda r: (r["status"] != "refuted", r["status"] == "proved",
                                r["claim"] not in saved_claims))
    selected = results[0]
    require(recipes.hash_file(db.root / name) == sha, "source changed, discard results")
    summary = dict(path=name, symbol=symbol, sha256=sha, claim=selected["claim"],
                status=selected["status"], requires_execution=False,
                assurance=contracts.assurance(selected, sha, symbol, selected["claim"]),
                claim_source="requested" if claim else "contract" if selected["claim"] in saved_claims else "inferred",
                **({"docstring_check": unit["docstring_check"]} if unit.get("docstring_check") else {}),
                origin="inferred", order=[selected["tool"]], steps=[dict(tool=selected["tool"],
                available=True, reason=selected["note"])], inferred_results=results,
                notes=["Static check complete. Read inferred_results and compare the claim with caller intent. Do not call run_verification for this plan."])
    if engine is batches:
        summary["assumptions"] = [c["text"] for c in unit["clauses"] if c["kind"] == "requires"]
    if selected.get("certificate", {}).get("requires"):
        summary["assumptions"] = selected["certificate"]["requires"]
    if "witness" in selected:
        summary["witness"] = selected["witness"]
        if selected["witness"].get("requires"):
            summary["assumptions"] = selected["witness"]["requires"]
    if scope_reviews:
        summary["confirmation_changes"] = scope_reviews
        summary["notes"].insert(0, "Review the previously confirmed scope. " + scope_reviews[0]["reason"])
        if summary["status"] == "proved":
            summary["status"] = "review_required"
            summary["steps"][0]["reason"] = summary["notes"][0] + " " + selected["note"]
    return with_example_conflict(summary, unit)


def composition_plan(db, name, symbol, claim):
    """Check a chain using fresh source and explicit assumptions. Never trust saved verdicts."""
    from . import composition, contracts
    if not name.endswith(".py") or len(claim) > 500 or (claim and not claim.isprintable()):
        return
    saved = contracts.load(db, name)
    if not saved or symbol not in saved["units"]:
        return
    with (db.root / name).open("rb") as stream:
        raw = stream.read(65537)
    if len(raw) > 65536 or contracts.digest(raw) != saved["sha256"]:
        return
    current, _ = contracts.refresh(db, name, write=False)
    unit = current["units"].get(symbol)
    if not unit:
        return
    if unit.get("translation_issue"):
        raise ValueError(unit["translation_issue"])
    if not (unit.get("example_conflict") or any(
            b.get("scope") == "integer call chain" for b in unit.get("boundaries", [])) or any(
            (cl.get("evidence") or {}).get("tool") == "z3-compose"
            and cl["evidence"].get("fingerprint") == unit["fingerprint"] for cl in unit["clauses"])):
        return
    if claim:
        try:
            tree = ast.parse(claim, mode="eval")
            functions = [f for f in ast.parse(raw).body if isinstance(f, ast.FunctionDef) and f.name == symbol]
            if len(functions) != 1:
                return
            names = composition.params(functions[0])
            if not any(isinstance(n, ast.Name) and n.id == "result" for n in ast.walk(tree)):
                return
            positional = {f"arg{i}": n for i, n in enumerate(names)}
            refs = [n for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id != "result"]
            if any(n.id in positional for n in refs):
                if (any(n.id not in positional for n in refs)
                        or any(k in names and k != v for k, v in positional.items())):
                    return
                for n in refs:
                    n.id = positional[n.id]
            formula = ast.unparse(tree)
        except (ValueError, SyntaxError, RecursionError):
            return
    unit["clauses"] = [cl for cl in unit["clauses"] if cl["kind"] == "requires" or
                       (not claim and cl["kind"] == "ensures")]
    if claim:
        contracts.add(unit, "ensures", formula, "planner request")
    for cl in unit["clauses"]:
        cl.pop("evidence", None)
    composition.inspect(db, current, raw)
    from . import examples
    examples.ensure_current(db, current)
    boundaries = unit.get("boundaries", [])
    if any(b.get("scope") != "integer call chain" for b in boundaries):
        return
    assumptions = [cl["text"] for cl in unit["clauses"] if cl["kind"] == "requires"]
    results = [dict(claim=claim or cl["text"], **cl["evidence"]) for cl in unit["clauses"]
               if (cl.get("evidence") or {}).get("tool") == "z3-compose"
               and cl["evidence"].get("fingerprint") == unit["fingerprint"]]
    if unit.get("example_conflict") and claim and not results:
        results.append(dict(claim=claim, tool="z3-compose", status="review_required",
                            note="Requested claim unchecked. Resolve the conflicting example first."))
    elif unit.get("example_conflict") and not claim:
        results.append(dict(claim="Match the literal examples", tool="z3-compose",
                            status="refuted", note=unit["example_conflict"]))
    failure = next((b for b in boundaries if b["status"] == "refuted"), None)
    if failure:
        results = [dict(claim=claim or "Meet linked input requirements", tool="z3-compose",
                        status="review_required" if claim else "refuted",
                        note=("Output unchecked. " if claim else "") + failure["note"])]
    if not results:
        return
    results.sort(key=lambda r: r["status"] == "proved")
    chosen = results[0]
    require(recipes.hash_file(db.root / name) == current["sha256"], "source changed, discard results")
    summary = dict(path=name, symbol=symbol, sha256=current["sha256"], claim=chosen["claim"],
                origin="inferred", claim_source="requested" if claim else "contract",
                status=chosen["status"], requires_execution=False, assumptions=assumptions,
                assurance=contracts.assurance(chosen, current["sha256"], symbol, chosen["claim"]),
                **({"docstring_check": unit["docstring_check"]} if unit.get("docstring_check") else {}),
                boundaries=boundaries, inferred_results=results, order=["z3-compose"],
                steps=[dict(tool="z3-compose", available=True, reason=chosen["note"])],
                notes=["Static composition complete. Check the assumptions and each call before relying on the result."])
    if "witness" in chosen:
        summary["witness"] = chosen["witness"]
    return with_example_conflict(summary, unit)


@solver_session
def source_plan(db, name, symbol, claim):
    """Route an exact, current saved claim to the read-only source checker."""
    from pathlib import Path
    import z3
    from . import affine_certificate, contracts, kernel, verified
    lang = verified.LANG.get(Path(name).suffix)
    if not lang or not symbol:
        return
    saved = contracts.load(db, name)
    if not saved or symbol not in saved["units"]:
        return
    unit = saved["units"][symbol]
    from . import effects
    choices = [c for c in unit["clauses"] if (not claim or c["text"] == claim)
               and (c["kind"] == "ensures" or claim and effects.supported(name, c))]
    if len(choices) != 1:
        return
    clause, = choices
    text = clause["text"]
    bound = verified.bound_claim(text)
    prior = clause.get("evidence") or {}
    receipt = {}
    if (prior.get("tool") == "lean-affine" and prior.get("fingerprint") == unit["fingerprint"]
            and isinstance(prior.get("certificate"), contracts.LeanReceipt)):
        checked = contracts.assurance(prior, saved["sha256"], symbol, text)
        if checked.get("kernel") == "Lean 4" and checked.get("certificate") == "checked":
            receipt = checked
    if lang == "python" and prior and not (receipt or contracts.current_search(unit, clause, prior)):
        return
    if unit.get("waived") or unit.get("example_conflict") or unit.get("translation_issue"):
        return
    if any(c["id"] == clause["id"] for c in contracts.scope_changes(unit)):
        return
    rules = [c["text"] for c in unit["clauses"] if c["kind"] == "requires"]
    with (db.root / name).open("rb") as f:
        raw = f.read(65537)
    if len(raw) > 65536 or contracts.digest(raw) != saved["sha256"]:
        return
    try:
        from . import array_call, array_sum, conditional, helper_call, linked_return, loop, native_fill, native_frame, sequence, size_branch, two_guards
        if size_branch.matches(raw, lang):
            if clause["kind"] == "ensures":
                size_branch.prepare(raw, symbol, text, rules)
            else:
                names, *_ = size_branch.parse(raw, symbol)
                if size_branch.KINDS.get(size_branch.canonical_text(text, names)) != clause["kind"]:
                    return
        elif two_guards.matches(raw, lang):
            if clause["kind"] == "ensures":
                two_guards.prepare(raw, lang, symbol, text, rules)
            elif native_frame.KINDS.get(text) == clause["kind"]:
                two_guards.parse(raw, lang, symbol)
            else:
                return
        elif array_call.matches(raw, lang) and not array_call.is_helper(raw, symbol):
            if clause["kind"] != "ensures":
                return
            array_call.prepare(raw, lang, symbol, text, rules, array_call.requirements(raw, lang, symbol, saved))
        elif native_fill.matches(raw, lang):
            if clause["kind"] != "ensures":
                return
            try:
                native_fill.prepare(raw, lang, symbol, text, rules)
            except native_fill.UnsafeElementRange:
                # A read-only check can refute the ranges even though no positive proof can be saved.
                pass
            except ValueError:
                from . import array_inference
                parsed = native_fill.inspect_fill(raw, lang, symbol)
                if text != parsed[-1]:
                    return
                array_inference.proposal(parsed, rules)
        elif array_sum.matches(raw, lang):
            if clause["kind"] != array_sum.OUTCOMES.get(text, "ensures"):
                return
            array_sum.prepare(raw, lang, symbol, text, rules)
        elif sequence.matches(raw, lang):
            expected = {"No side effects": "effects", "No exceptions for valid inputs": "raises"}
            if clause["kind"] != expected.get(text, "ensures"):
                return
            from . import fill
            if fill.matches(raw):
                try:
                    fill.prepare(raw, symbol, text, rules)
                except fill.MissingDivisor:
                    # Keep the original rules and offer a read-only counterexample check.
                    pass
            else:
                code, mode, _, _ = sequence.inspect_loop(raw, symbol)
                sequence.validate(code.co_varnames[0], text, rules, mode)
        elif loop.matches(raw, lang):
            if clause["kind"] != loop.OUTCOMES.get(text, "ensures"):
                return
            loop.prepare(raw, lang, symbol, text, rules)
        elif lang == "python" and effects.supported(name, clause) and linked_return.matches(raw, text):
            linked_return.snapshot(db.root, name, raw, symbol, unit)
        elif effects.supported(name, clause):
            if len(raw) > 4096:
                return
            if lang == "python" and not conditional.matches(raw, lang):
                names, *_ = effects.direct_return(raw, symbol, rules)
            else:
                names, *_ = conditional.parse(raw, lang, symbol)
            if lang == "python":
                effects.stream(raw, symbol, names)
        elif helper_call.matches(raw, lang, symbol):
            helper_call.prepare(raw, lang, symbol, text, rules, helper_call.requirements(raw, lang, symbol, saved))
        elif conditional.matches(raw, lang):
            conditional.prepare(raw, lang, symbol, text, rules)
        elif lang == "python" and bound is None and not receipt:
            return
        else:
            equation = text
            if bound is not None:
                _, expr = (affine_certificate.source_expression(raw, symbol) if lang == "python"
                           else verified.native_source(raw, lang, symbol))
                equation = "result == " + ast.unparse(expr)
            names, xs, _, _, actual, *_ = verified.obligation(raw, lang, symbol, equation, rules)
            if bound is not None:
                verified.bound_terms(bound, names, xs, actual)
            if verified.return_bytes(raw, lang, symbol) is None and lang != "python":
                # Native local initializers require a whole-file proof. There is no direct return span.
                if not verified.native_steps(verified.native_source(raw, lang, symbol)[1]):
                    return
            verified.declaration_bytes(raw, lang, symbol)
    except (ValueError, TypeError, SyntaxError, ImportError, RecursionError, OverflowError, z3.Z3Exception):
        return
    request = dict(path=name, symbol=symbol, claim=text, requires=rules)
    ready = kernel.LEAN.is_file()
    note = ("Call certify_contract with certify_args to check this claim. No project code runs."
            if ready else "Lean 4.24.0 is unavailable. Configure the checker before certification.")
    return dict(path=name, sha256=saved["sha256"], symbol=symbol, claim=text,
                origin="source_contract", status="pending" if ready else "unavailable",
                requires_execution=False, assumptions=rules, certify_args=request,
                **({"saved_assurance": receipt} if receipt else {}),
                plan_id=recipes.fingerprint([saved["sha256"], request]),
                order=["lean"] if ready else [], steps=[dict(tool="lean", available=ready, reason=note)],
                notes=[note, "A plan has no proof status. Check the returned certificate and its assumptions."])


@solver_session
def plan(db, path, symbol="", claim="", tool="auto"):
    name = db.relative(path)
    records = list(recipes.catalog(db, name))
    if tool.startswith("recipe:") or (
        records
        and tool == "auto"
        and any(
            (not symbol or r["symbol"] == symbol) and (not claim or r["claim"] == claim)
            for r in records
        )
    ):
        return recipes.plan(db, name, symbol, claim, tool, records)
    if tool == "auto" and symbol:
        inferred = inferred_plan(db, name, symbol, claim) or composition_plan(db, name, symbol, claim)
        if inferred:
            return inferred
        direct = source_plan(db, name, symbol, claim)
        if direct:
            return direct
    # Exception requirements in prose cannot be checked by the integer adapter.
    notes = []
    if tool == "auto" and name.endswith(".py") and symbol.startswith("test_") and not claim:
        notes.append("This looks like a test function. Run it with the reviewed project test command.")
        tool = "agent"
    if tool == "auto" and symbol and claim and len(claim) <= 200 and claim.isprintable():
        try:
            ast.parse(claim, mode="eval")
        except SyntaxError:
            if any(word in claim.lower().split() for word in ("raises", "when", "throws", "returns")):
                notes.append("This requirement is prose. Use a native test for exceptions or non-integer behavior. No verification has run.")
                tool = "agent"
    for adapter in ADAPTERS:
        if tool != "agent" and adapter.supports(name):
            try:
                p = adapter.plan(db, name, symbol, claim, tool)
            except ValueError as exc:
                if str(exc):
                    raise
                raise ValueError("Expected an integer claim such as result >= arg0. For other behavior use --tool agent to plan a native test.") from exc
            p["adapter"] = adapter.__name__
            if not p["order"]:
                p["recipe_template"] = recipes.template(name, p["symbol"], p["claim"])
            return p
    return dict(
        path=name,
        sha256=recipes.hash_file(db.root / name),
        symbol=symbol,
        claim=claim,
        steps=[],
        order=[],
        origin="agent",
        notes=notes + [
            "Generate a native harness and .anyproof/recipes/NAME.json; then replan."
        ],
        recipe_template=recipes.template(name, symbol, claim),
    )


def attempt(db, p, step):
    adapter = next(a for a in ADAPTERS if a.__name__ == p["adapter"])
    return adapter.attempt(db, p, step)


def run(
    db,
    path,
    symbol="",
    claim="",
    tool="auto",
    expected_sha256="",
    expected_plan="",
    allow_project=False,
):
    p = plan(db, path, symbol, claim, tool)
    require(
        not expected_sha256 or p["sha256"] == expected_sha256, "source changed, replan"
    )
    require(
        not expected_plan or p.get("plan_id") == expected_plan,
        "recipe, tool or inputs changed, replan",
    )
    if p.get("origin") == "source_contract":
        from . import contracts
        result = contracts.source_proof(db, **p["certify_args"])
        require(recipes.hash_file(db.root / p["path"]) == p["sha256"], "source changed, discard results")
        for field in ("proof", "bytecode_proof"):
            result.get(field, {}).pop("theorem", None)
        # No project command ran. Keep certificate results out of the recipe ledger.
        return dict(plan=p, attempts=[], status=result["status"], certification=result)
    if p.get("origin") == "inferred" and p.get("inferred_results"):
        require(recipes.hash_file(db.root / p["path"]) == p["sha256"], "source changed, discard results")
        result = p["inferred_results"][0]
        return dict(plan=p, attempts=[dict(tool=result["tool"], status=p["status"],
                    obligation=p["steps"][0]["reason"])], status=p["status"])
    project = "plan_id" in p
    if project and not allow_project and p["order"]:
        return dict(
            plan=p,
            attempts=[],
            status="use_cli",
            cli_args=p["cli_args"],
        )
    attempts = []
    for name in p["order"]:
        step = next(s for s in p["steps"] if s["tool"] == name)
        if project:
            outcome = recipes.execute(db, p, step)
            refreshed = plan(db, path, symbol, claim, tool)
            require(
                refreshed.get("plan_id") == p["plan_id"],
                "inputs changed, discard results",
            )
        else:
            require(
                recipes.hash_file(db.root / p["path"]) == p["sha256"],
                "source changed, replan",
            )
            outcome = attempt(db, p, step)
            require(
                recipes.hash_file(db.root / p["path"]) == p["sha256"],
                "source changed, discard results",
            )
        attempts.append(outcome)
        if outcome["status"] not in (
            "unknown",
            "timeout",
            "error",
            "no_checks_reported",
        ):
            break
    return dict(
        plan=p,
        attempts=attempts,
        status=attempts[-1]["status"] if attempts else "unavailable",
    )


def brief(p):
    return {
        **p,
        "steps": [
            {k: v for k, v in step.items() if k != "harness"} for step in p["steps"]
        ],
    }


def cli(db, argv):
    from .contracts import public_result
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=["plan", "auto"])
    parser.add_argument("path")
    parser.add_argument("symbol", nargs="?", default="")
    parser.add_argument("--claim", default="")
    parser.add_argument("--tool", default="auto")
    parser.add_argument("--expect-plan", default="")
    args = parser.parse_args(argv)
    params = (db, args.path, args.symbol, args.claim, args.tool)
    if args.action == "plan":
        result = plan(*params)
        print(json.dumps(public_result(result), indent=2))
        return 0 if result["order"] else 2
    result = run(*params, expected_plan=args.expect_plan, allow_project=True)
    from . import automatic

    automatic.record(db, result)
    print(json.dumps(public_result(result), indent=2))
    return {
        "kernel_checked": 0,
        "proved": 4,  # A solver verdict never substitutes for explicit source replay.
        "finding": 3,
        "refuted": 3,
        "tests_passed": 4,
        "no_counterexample_reported": 4,
        "review_required": 4,
    }.get(result["status"], 2)
