"""Run from the project root. Use -I for an isolated Python import path."""

import argparse
import json
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
if __name__ == "__main__":
    from ap.release_switch import startup
    startup("anyproof.py")
    from ap import localenv
    localenv.apply(Path(__file__).resolve().parent)     # compilers outside the client's PATH (anyproof.env)

from ap import (
    automatic,
    bindings,
    contract_harness,
    contracts,
    discovery,
    infrastructure,
    native,
    planner,
    recipes,
)
from ap.core import Project, summary
from ap.frontends import adapters


def project(root):
    return Project(root, adapters())


def hook():
    event = json.load(sys.stdin)
    db = project(os.environ.get("CLAUDE_PROJECT_DIR") or event["cwd"])
    if os.environ.get("ANYPROOF_HOOK", "engine") == "contracts":
        result = automatic.handle(db, event)        # the earlier contract-store workflow
    else:
        from ap.engine import agent
        result = agent.handle(db, event)
    if result:
        print(json.dumps(result))


def proof_response(report, full=False):
    """Keep decision, scope and exact follow-up arguments ahead of bulky Lean source."""
    result = {k: report[k] for k in ("status", "claim_origin", "intent", "saved", "end_to_end", "save_args", "scope")
              if k in report}
    eligible = [row["save_args"] for row in report.get("results", [])
                if row.get("status") == "kernel_checked" and row.get("save_args")]
    if eligible and report.get("status") in ("partial", "all_claims_checked"):
        result["next_step"] = ("For this code edit, call save_contract_proof separately with each object "
                               "in pending_saves now, then check verification_work. These results remain "
                               "unsaved until saved=true. Do not save on read-only reviews.")
        result["pending_saves"] = eligible
    if (not eligible and not report.get("save_args") and not report.get("saved")
            and (report.get("status") == "kernel_checked" or
                 (report.get("status") in ("partial", "all_claims_checked") and report.get("checked")))):
        result["next_step"] = ("Read-only verification. No new proof save was offered. Keep existing evidence. "
                               "Do not construct save arguments or retry a save. Report any unchecked clauses separately.")
    if "save_args" in report and report.get("status") == "kernel_checked":
        result["next_step"] = ("For an edit, call save_contract_proof with save_args to retain this proof. "
                               "During read-only reviews leave it unsaved.")
    result.update(report)
    if not full:
        for key in ("proof", "domain_proof", "range_proof", "bytecode_proof", "counterexample_proof", "source_link_proof"):
            if isinstance(result.get(key), dict) and "theorem" in result[key]:
                result[key] = {k: v for k, v in result[key].items() if k != "theorem"}
                result["theorem_omitted"] = True
    return result


def serve(db):
    from mcp.server.fastmcp import FastMCP

    from ap.release_switch import guarded
    server = FastMCP("anyproof")

    def tool(fn):
        return server.tool()(guarded(fn))

    @tool
    def check(path: str = ".", fresh: bool = False, backend: str = "auto") -> dict[str, object]:
        """Verify every function of a Python, C, C++, Java or Rust file, or of a folder, with the general engine and the installed external verifiers. Contracts are comments above a function: '# requires: n > 0', '# ensures: result >= 0', '# raises ValueError: n < 0'. Returns each function's status with counterexamples, assumptions and the tool that decided. Only model_proved and tool_proved are proofs, at the trust level the note states. Read-only apart from stored results under .anyproof/engine."""
        from ap.engine import agent
        db.relative(db.root / path)
        return agent.check(db.root, path, fresh, backend)

    @tool
    def verifier_backends() -> dict[str, object]:
        """List the external verifiers AnyProof can route functions to, whether each is installed and in use, and what each one trusts."""
        from ap.engine import api, backends
        return {"engine": api.ENGINE_VERSION, "languages": sorted(set(api.LANGS.values())),
                "backends": backends.doctor()}

    @tool
    def check_file(path: str) -> str:
        """Check one project-relative C or Python file against pinned claims and infer new facts."""
        return summary(db.check(path))

    @tool
    def verify_claim(path: str, symbol: str, claim: str) -> dict[str, object]:
        """Propose a mathematical integer postcondition, e.g. result == arg0 + 2. Uses zero-based argN, +, -, comparisons, and/or. Read-only."""
        r = db.check(path, {symbol: claim})
        c = r["functions"].get(symbol, {}).get("checks", {}).get("ensure " + claim, {})
        return contracts.public_result(dict(
            status=c.get("status", "unchecked"),
            witness=c.get("witness"),
            model=r.get("model"),
            issues=r["issues"],
            regressions=r["regressions"],
        ))

    @tool
    def certify_contract(path: str, symbol: str | None = None, claim: str | None = None,
                         requires: list[str] | None = None, standalone: bool = False,
                         replay_path: str | None = None, definitions_only: bool = False,
                         full: bool = False, class_file: str | None = None,
                         object_file: str | None = None) -> dict[str, object]:
        """For a read-only macOS ARM64 C, C++ or Rust widening sum or array fill, supply object_file, symbol, claim and requires. For a read-only Java array update, static forwarding call, array sum or index sum class correspondence check, supply class_file, symbol, claim and requires. For an explicitly conditional check of a stored Python caller, definitions_only=true assumes fixed imported helper definitions and leaves module initialization unchecked. Report conditional_kernel_checked with its assumption. For independent replay supply replay_path, expected claim and ordered input rules. To replay compiled evidence also supply the original class_file or object_file. For a fresh Python, Java, Rust, C or C++ integer proof pass standalone=true and a symbol. Supply an equality, a bound or a guarded equation such as result == (0 if n < 0 else n). Omitting claim rechecks stored requirements for this symbol first. Omit requires to retain their scope. With no retained requirement it proposes behavior from code and checks a separate inferred_bound when available. Review intent and retain the original claim across edits. Otherwise pass path alone after contract(path) to check stored output claims together. Report each kernel_checked claim under its listed inputs, review inferred intent and disclose skipped checks. Read-only. For edits call save_contract_proof with each returned save_args. For theorem text supply full=true with the symbol, exact claim and ordered requires."""
        if object_file is not None or class_file is not None:
            if definitions_only:
                return dict(status="proof_withheld", reason="Compiled verification needs the source and binary.")
            from ap import compiled_replay
            return proof_response(compiled_replay.check(
                db, path, symbol, claim, requires, class_file=class_file, object_file=object_file,
                replay_path=replay_path), full)
        if definitions_only and (standalone or replay_path is not None or not symbol or not claim or requires is None):
            return dict(status="proof_withheld", reason="Supply one exact stored caller claim and its input rules.")
        if standalone or replay_path is not None:
            from ap import verified
            if not symbol:
                return dict(status="proof_withheld", reason="Supply the function name.")
            return proof_response(verified.check(db, path, symbol, claim, requires, replay_path), full)
        if symbol is None and claim is None and requires is None:
            return proof_response(contracts.certify_file(db, path))
        if symbol is None or claim is None or requires is None:
            return dict(status="proof_withheld", reason="Supply path alone or all four arguments.")
        return proof_response(contracts.source_proof(db, path, symbol, claim, requires,
                                                      definitions_only=definitions_only), full)

    @tool
    def save_contract_proof(path: str, symbol: str, claim: str, requires: list[str]) -> dict[str, object]:
        """Recheck and save one eligible stored claim for automatic Lean replay. Use only save_args or pending_saves from the current certification response. Never synthesize arguments from a read-only check. Does not change baselines or run recipes. Conditional proofs are excluded."""
        return proof_response(contracts.public_result(contracts.save_proof(db, path, symbol, claim, requires)))

    @tool
    def renew_contract_proofs(path: str) -> dict[str, object]:
        """Explicitly re-prove stale standalone Lean certificates for one unchanged source file. Saves only after all replacements pass. Preserves requirements and baselines. Never runs project recipes."""
        from ap import recheck
        return recheck.renew(db, path)

    @tool
    def check_pinned() -> list[str]:
        """Recheck all project baselines against current sources."""
        return [summary(db.check(p)) for p in db.paths()] + [
            json.dumps(r) for r in bindings.audit(db)
        ]

    @tool
    def installed_tools() -> dict[str, object]:
        """List optional native tools available to the CLI. No program is run."""
        return native.inventory()

    @tool
    def discover_verifiers(path: str) -> dict[str, object]:
        """Inspect project markers, adapters and installed tool candidates. Never runs project commands."""
        return discovery.discover(db, path)

    @tool
    def plan_verification(
        path: str, symbol: str = "", claim: str = "", tool: str = "auto"
    ) -> dict[str, object]:
        """Plan without running project code. For origin=source_contract call certify_contract with certify_args. A pending plan is not a proof. Otherwise when requires_execution is false, report model_proved only as a model result. Use certify_contract for independent source evidence. Do not call run_verification. When cli_args is present, review the harness and command, then pass those exact arguments to ap.sh through normal shell permissions. No run_verification call is needed for that recipe. Project recipes accept any contract text and tool=recipe:NAME. With no matching adapter, use the returned recipe_template to add a harness and replan. For stored contracts use the exact qualified symbol and named parameter text. Call certify_contract(path) directly to check stored claims. Positional arg0..2 are for the legacy integer adapter only."""
        return contracts.public_result(planner.plan(db, path, symbol, claim, tool))

    @tool
    def run_verification(
        path: str, symbol: str, claim: str, expected_sha256: str, tool: str = "auto"
    ) -> dict[str, object]:
        """Pass plan path, symbol, claim and source sha256. Built-in adapters may launch a verifier. For recipes, use_cli returns separate arguments to pass to ap.sh after reviewing the command. No repository-supplied command is executed by MCP."""
        if not expected_sha256 or not claim or not symbol:
            raise ValueError("Use plan_verification first")
        report = planner.run(db, path, symbol, claim, tool, expected_sha256)
        automatic.record(db, report)
        report["plan"] = planner.brief(report["plan"])
        return contracts.public_result(report)

    @tool
    def recipe_template(path: str, symbol: str, claim: str) -> dict[str, object]:
        """Return a project recipe skeleton for any program, symbol and free-form obligation. Fill it using normal Write tools."""
        return recipes.template(db.relative(path), symbol, claim)

    @tool
    def verification_work(limit: int = 30, offset: int = 0) -> dict[str, object]:
        """List recent changes, outstanding tasks, recipe identifiers and evidence. Review the current diff for stale items."""
        return contracts.public_result(automatic.work(db, limit, offset))

    @tool
    def create_check(
        path: str,
        symbol: str,
        claim: str,
        expected_sha256: str,
        name: str,
        extension: str,
        harness: str,
        argv: list[str],
        kind: str = "test",
        pass_marker: str = "",
        dependencies: list[str] | None = None,
        clauses: list[str] | None = None,
    ) -> dict[str, object]:
        """Create a new agent-authored check under .anyproof without running it. Use source sha256 from plan, extension without dot, argv with {harness} and optionally {source}. Test checks require an exact success line. Pass clauses=[ids] to name the contract clauses the harness really asserts; without it the claim becomes a new ensures clause. Never overwrites."""
        result = infrastructure.create(
            db,
            path,
            symbol,
            claim,
            expected_sha256,
            name,
            extension,
            harness,
            argv,
            kind,
            pass_marker,
            dependencies,
            clauses,
        )
        automatic.settle(db, db.relative(path))
        return result

    @tool
    def contract(path: str) -> dict[str, object]:
        """Generate or refresh the proof contract of any program file. Returns every unit with its state, facts observed in the code, intent clauses and evidence, plus what to do next. Runs nothing."""
        c, changes = contracts.refresh(db, path)
        automatic.settle(db, c["path"])
        scoped = automatic.focused_contract(db, c)
        from ap import array_sum, native_fill, sequence
        native_write, mutation = native_fill.review(db, scoped)
        candidate = mutation or sequence.suggestion(db, scoped) or array_sum.suggestion(db, scoped)
        writes = native_write or any(fact.get("kind") == "effects" and fact.get("text", "").startswith(
            ("mutates parameter ", "writes state ", "environment or I/O via "))
            for unit in scoped["units"].values() for fact in unit.get("derived", []))
        return contracts.public_result(dict(
            contracts.view(c, db),
            **({"inferred_traversal": candidate} if candidate else {}),
            intent_examples={
                "effects": [] if writes else ["No side effects"],
                "raises": ["No exceptions for valid inputs"],
                "usage": "Use only when required by the request or callers. Examples provide no evidence. "
                         "Use actual parameter names and result for equations, then follow certify_args.",
            } if Path(path).suffix in (".py", ".java", ".cpp", ".cc", ".cxx", ".rs", ".c") else {},
            edit_scope=list(scoped["units"]),
            file=contracts.file_for_name(c["path"]),
            changes=changes,
            next=contracts.guidance(scoped),
        ))

    @tool
    def specify_contract(
        path: str,
        symbol: str,
        expected_sha256: str,
        ensures: list[str] | None = None,
        requires: list[str] | None = None,
        effects: list[str] | None = None,
        raises: list[str] | None = None,
    ) -> dict[str, object]:
        """Add at least one intent clause to a unit. To declare only input bounds, pass requires and omit ensures. Refresh contract(path) to infer outputs from examples. Take clauses from the request, callers and documentation, not from the implementation. Write clauses so a user of the code in any language can read them: boolean expressions over the parameter names and result, with len(x), x in y, all(... for ...), and plain words only where no expression fits. Use result and the actual parameter names for stored integer claims in every language. When required, prefer the exact effects and raises wording from contract.intent_examples. Clauses are added, never replaced. Follow returned certify_args to check stored claims. Resolve a refuted call boundary first. For remaining annotated Python clauses, review any generated check.run before running it."""
        r = contracts.specify(
            db, path, symbol, expected_sha256, requires, ensures, effects, raises
        )
        failures = [b for b in r["contract"].get("boundaries", []) if b["status"] == "refuted"]
        if failures:
            r["next"] = ["Resolve the incompatible call first. " + b["note"] for b in failures]
            automatic.settle(db, db.relative(path))
            return contracts.public_result(r)
        # Where a check can be generated from the clauses, generate it now so
        # that one command stands between the clauses and their evidence.
        try:
            made = contract_harness.build(db, path, symbol, pending_only=True)
            r["check"] = dict(
                recipe=made["recipe"],
                clauses=made["clauses"],
                not_expressible=made["not_expressible"],
                evidence=made["evidence"],
                run=[
                    "sh",
                    str(Path(__file__).resolve().parent / "ap.sh"),
                    "auto",
                    db.relative(path),
                    "--tool",
                    "recipe:" + Path(made["recipe"]).stem,
                ],
                next="Review the generated harness, then run this command from the project root with Bash.",
            )
        except (OSError, ValueError, KeyError, TypeError, SyntaxError):
            pass
        automatic.settle(db, db.relative(path))
        name = db.relative(path)
        if Path(name).suffix in {".py", ".java", ".rs", ".c", ".cc", ".cpp", ".cxx"} and ensures:
            r = dict(next_step="Call certify_contract now with certify_args to check the stored file. "
                     "Use the stored names, not positional aliases. During edits save each pending_saves entry "
                     "with save_contract_proof, then check verification_work. Report any remaining gaps.",
                     certify_args=dict(path=name), **r)
        return contracts.public_result(r)

    @tool
    def waive_contract(
        path: str, symbols: list[str], reason: str, expected_sha256: str = ""
    ) -> dict[str, object]:
        """Record that units need no contract, with a specific reason. Only for units without clauses. An edit to the unit cancels the waiver."""
        r = contracts.waive(db, path, symbols, reason, expected_sha256)
        automatic.settle(db, db.relative(path))
        return contracts.public_result(r)

    @tool
    def contract_check(
        path: str, symbol: str, expected_sha256: str = ""
    ) -> dict[str, object]:
        """Generate a CrossHair check from the Python expression clauses of a top-level annotated function. Writes .anyproof/harnesses and recipes, runs nothing. Review the returned plan, then use its cli_args under ordinary shell permissions."""
        r = contract_harness.build(db, path, symbol, expected_sha256)
        automatic.settle(db, db.relative(path))
        return contracts.public_result(r)

    @tool
    def use_contract(symbol: str) -> dict[str, object]:
        """Before calling or composing existing code, look up its proof contract by NAME, Class.method or path:NAME. Returns the language-neutral interface, what the caller must establish, and each guarantee with the strength of its evidence. Runs nothing."""
        return contracts.public_result(contracts.lookup(db, symbol))

    @tool
    def contract_status() -> dict[str, object]:
        """Count contract unit states across the project: checked, waived, unspecified, unchecked, stale, review, refuted."""
        return contracts.coverage(db)

    server.run(transport="stdio")


def main():
    if sys.argv[1:2] == ["backends"]:
        from ap.engine.project import doctor as backend_doctor
        return backend_doctor(sys.argv[2:])
    if sys.argv[1:2] == ["methods"]:
        # what an agent reads to decide how to check a file: every method per language, its level
        # of evidence and whether it is available here
        from ap.engine import methods
        rest = sys.argv[2:]
        rows = methods.catalogue(rest[rest.index("--lang") + 1] if "--lang" in rest[:-1] else None)
        print(json.dumps(rows, indent=2) if "--json" in rest else
              methods.render(rows) if "--all" in rest or "--lang" in rest else methods.short(rows))
        return 0
    if sys.argv[1:2] == ["check"]:
        from ap.engine.project import main as check_main
        return check_main(sys.argv[2:])
    if sys.argv[1:2] == ["general"]:
        # General engine: typed CFG, VC generation and invariant inference for all five languages.
        from ap.engine.__main__ import main as engine_main
        return engine_main(sys.argv[2:])
    from ap.commands import COMMANDS, cli
    if len(sys.argv)>1 and sys.argv[1] in COMMANDS:
        return cli(sys.argv[1:])
    if sys.argv[1:2] in (["demo"], ["status"], ["confirm"]):
        from ap import daily
        return daily.cli(sys.argv[1:])
    if len(sys.argv) == 1:
        print("AnyProof  |  Check the behavior your code promises.\n"
              "  anyproof release status  Show the selected verifier and rollback path\n"
              "  anyproof review        Inspect changed code before committing\n"
              "  anyproof demo          Catch and fix a checkout bug\n"
              "  anyproof status        Review stored contracts\n"
              "  anyproof status FILE   Inspect one source file\n"
              "  anyproof recheck       Recheck all saved contracts with the current verifier\n"
              "  anyproof recheck --renew FILE  Re-prove and save stale standalone Lean certificates\n"
              "  anyproof vc FILE NAME  Check an output bound or infer an integer equality\n"
              "  anyproof certify FILE  Check stored output claims and show gaps\n"
              "  anyproof dashboard     Open your project report\n"
              "  anyproof rules         Browse reusable checks\n"
              "  anyproof --help        See all commands")
        return 0
    if sys.argv[1:2] == ["recheck"]:
        from ap import recheck
        return recheck.cli(project("."), sys.argv[2:])
    if sys.argv[1:2] == ["vc"]:
        from ap import verified
        parser = argparse.ArgumentParser(prog="anyproof vc", description="Check integer equations and ranges for Python, Java, Rust, C or C++. Without a claim, recheck saved requirements first and infer only when none are retained.")
        parser.add_argument("path")
        parser.add_argument("symbol")
        parser.add_argument("claim", nargs="?")
        parser.add_argument("--requires", type=json.loads, default=None)
        verification = parser.add_mutually_exclusive_group()
        parser.add_argument("--replay", help="Reconstruct a local vc JSON certificate. For compiled evidence also supply the class or object file.")
        verification.add_argument("--object-file", help="Check a macOS ARM64 sum or array fill object without executing it")
        verification.add_argument("--class-file", help="Check a matching Java array update, static forwarding call, array sum or index sum class file without executing it")
        parser.add_argument("--full", action="store_true", help="Include complete replayable Lean modules")
        args = parser.parse_args(sys.argv[2:])
        if args.object_file is not None or args.class_file is not None:
            from ap import compiled_replay
            result = compiled_replay.check(project("."), args.path, args.symbol, args.claim, args.requires,
                                           class_file=args.class_file, object_file=args.object_file,
                                           replay_path=args.replay)
        else:
            result = verified.check(project("."), args.path, args.symbol, args.claim, args.requires, args.replay)
        if not args.full:
            for report in (result, result.get("inferred_bound", {})):
                for key in ("proof", "domain_proof", "range_proof", "bytecode_proof", "counterexample_proof"):
                    report.get(key, {}).pop("theorem", None)
        print(json.dumps(result, indent=2))
        if result.get("claim_origin"):
            # A restatement of the code is not a verified intent: never exit as success.
            print("Not a verification of intent: the claim was inferred from the implementation.", file=sys.stderr)
            return 4
        return 0 if result["status"] in ("kernel_checked", "all_claims_checked") else 2
    if sys.argv[1:2] == ["work"]:
        print(json.dumps(contracts.public_result(automatic.work(project("."))), indent=2))
        return 0
    if sys.argv[1:2] == ["discover"] and len(sys.argv) == 3:
        print(json.dumps(discovery.discover(project("."), sys.argv[2]), indent=2))
        return 0
    if sys.argv[1:2] in (["plan"], ["auto"]):
        return planner.cli(project("."), sys.argv[1:])
    if sys.argv[1:2] in (["contract"], ["contracts"], ["use"], ["catalogue"], ["certify"]):
        return contracts.cli(project("."), sys.argv[1:])
    if sys.argv[1:2] == ["native"]:
        return native.cli(project("."), sys.argv[2:])
    if sys.argv[1:2] == ["tools"]:
        print(json.dumps(native.inventory(), indent=2))
        return 0
    parser = argparse.ArgumentParser(
        epilog="New commands: review, dashboard, rules, integrations, prove, protect, verify, ci init, setup, doctor. Start with demo or status [FILE ...] [--json]. Use confirm FILE SYMBOL RULE after review. Also available: contract FILE [--render], contracts [--all], use NAME, catalogue, discover FILE, plan FILE [SYMBOL], auto FILE [SYMBOL], tools, native auto FILE, native custom FILE -- COMMAND {file}"
    )
    parser.add_argument("action", choices=["check", "pin", "audit", "hook", "mcp"])
    parser.add_argument("path", nargs="?")
    parser.add_argument("--ensure", nargs=2, metavar=("FUNCTION", "CLAIM"))
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--tool", help="pin a project recipe by recipe:NAME")
    parser.add_argument(
        "--run-recipes",
        action="store_true",
        help="explicitly replay trusted project bindings during audit",
    )
    args = parser.parse_args()
    if args.action == "hook":
        return hook()
    db = project(
        os.environ.get("CLAUDE_PROJECT_DIR", ".") if args.action == "mcp" else "."
    )
    if args.action == "mcp":
        return serve(db)
    if args.tool:
        if args.action != "pin" or not args.path or args.ensure:
            parser.error("use pin FILE --tool recipe:NAME")
        r = bindings.pin(db, args.path, args.tool)
        print(json.dumps(r, indent=2))
        return 4
    if args.run_recipes and args.action != "audit":
        parser.error("--run-recipes requires audit")
    external = []
    if args.action == "audit":
        if args.path or args.ensure:
            parser.error("audit accepts no path or claim")
        paths = db.paths()
        external = bindings.audit(db, args.run_recipes)
        if not paths and not external:
            parser.error("no pinned baselines")
        reports = [db.check(p) for p in paths]
    else:
        if not args.path:
            parser.error("provide a project-relative path")
        extra = dict([args.ensure]) if args.ensure else {}
        reports = [getattr(db, args.action)(args.path, extra)]
    if args.json:
        print(json.dumps(contracts.public_result(reports + external), indent=2))
    else:
        for r in reports:
            print(summary(r))
        for r in external:
            print(json.dumps(r))
    statuses = {r["status"] for r in reports + external}
    if "regression" in statuses:
        return 3
    if statuses - {"checked", "tests_passed", "review_required", "inputs_unchanged"}:
        return 2
    return 4 if external else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print("AnyProof error:", str(exc)[:200], file=sys.stderr)
        sys.exit(2)
