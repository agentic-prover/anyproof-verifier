# The contract store (earlier workflow)

[Install and try AnyProof](CONTRACT-STORE-GUIDE.md) · [Contribution guide](../CONTRIBUTING.md)

AnyProof records what a function promises, checks those promises where it can, and shows which claims still need review. Use it from a terminal or connect it to Codex and Claude Code.

## Try a contract

After [installing with Lean 4.24.0](CONTRACT-STORE-GUIDE.md), open a project with a small integer function. For example, if `range_size.c` contains a function named `size` that counts both endpoints, run

    anyproof vc range_size.c size 'result == last - first + 1' --requires '["0 <= first <= last","last <= 1000000"]'

The pair (4, 9) should give 6. A function returning only the difference gives 5. Supply the intended result independently whenever possible. An inferred formula can describe the same mistake as the implementation.

| Result | What to do |
| --- | --- |
| `kernel_checked` | Inspect the assumptions, selected source and theorem scope. Add `--full` to read the Lean module. |
| `proof_withheld` with a model witness | Reproduce the input in a safe test and check the requirement. |
| `proof_withheld` without a witness | Read the reason. An unsupported feature or unavailable checker leaves the claim open. |
| Test passed | Record which cases ran. Other inputs remain unchecked by that test. |

The direct arithmetic checker supports a restricted fragment of Python, Rust, Java, C++ and C. For a supported direct return, Lean checks the parameter order and reads the expression, input rules and output claim from their bytes. It checks that the conditions describe exactly the domain used in the proof and admit at least one input. For Java, Rust, C++ and C, Lean also evaluates the parsed expression using 32-bit words. It proves the signed result meets the contract and every intermediate fits in range. The C and C++ checks assume a 32-bit int. For supported Python functions, Lean finds the requested definition in the module bytes and checks its return, including up to eleven straight-line local assignments. Python arithmetic assumes exact built-in integers. [See the trust boundary and limits](CONTRACT-STORE-GUIDE.md#what-the-expression-proof-covers) before relying on a result. A checked helper does not establish the correctness of its callers.

## How many bytes can this return?

Try `anyproof vc range_size.c size --requires '["0 <= first <= last","last <= 1000000"]'`. Look for a separate `inferred_bound` result. For this function the possible lengths run from 1 to 1,000,001. To check a specific requirement, supply a comparison such as `result > 0`. [Read how the checker validates output ranges](CONTRACT-STORE-GUIDE.md#checking-output-bounds).

## Refreshing evidence after an upgrade

Keep old reports for comparison. If replay rejects a previous theorem, review the current source and intended contract, then rerun the same `vc` command without `--replay` and save the result to a new file. Check the new status and assumptions. For a project with saved contracts, follow the [project recheck instructions](CONTRACT-STORE-GUIDE.md#rechecking-a-project-after-a-verifier-change). Existing reports never upgrade themselves.

## Using contracts

Three things serve someone who wants to use or compose existing code.

- **`.anyproof/CONTRACTS.md`** is regenerated on every contract change. One entry per unit with clauses: the neutral interface, each `requires` (the caller's obligation), each `ensures`, `effects` and `raises` clause with its evidence tag, the facts observed in the code, and the contracted units it relies on. Commit it with the code.
- **`use_contract(symbol)`** (MCP) and **`ap.sh use NAME`** (CLI) look up a contract by `NAME`, `Class.method` or `path:NAME` before calling the code.
- **Use-site links.** A caller sees the linked helper's input requirements. Checked results appear under `model_proved`, `tests_passed` or `no_counterexample_reported`. These replace the old `may_rely_on` field. Only the first denotes a proof under model assumptions.

**Neutral interface.** Parameter and return types are mapped to a small shared vocabulary: `int`, `number`, `bool`, `text`, `bytes`, `none`, `any`, `list<T>`, `set<T>`, `map<K, V>`, `optional<T>`. Go `func Clamp(v, lo, hi int) int`, Python `def clamp(v: int, lo: int, hi: int) -> int` and a C or Java equivalent all read `Clamp(v: int, lo: int, hi: int) -> int`. Other type names are kept as written. Clauses are boolean expressions over the parameter names and `result`, with plain words where no expression fits.

**Composition rule.** AnyProof checks the claim text, assumptions, module context and tracked dependencies before reusing evidence. A changed or missing dependency can invalidate callers several modules away. Dynamic runtime bindings and untracked dependencies remain outside this check. Older evidence without a matching claim fingerprint needs a fresh check.

**Limits.** Links are found by name. A link is made only when the caller's file also mentions the callee's module or class, or both files sit in one directory of a language whose files share a namespace (Go, C, Java and similar); ambiguous names are not linked, so some real uses are missed. AnyProof does not prove that a call site establishes a precondition: it reports the obligation and leaves the evidence to a check. Pointer and reference types lose their indirection in the neutral form.

## Proof contracts

After an edit the hook writes `.anyproof/contracts/NAME.HASH.json` for the changed file. Nothing is run and no model is called by the hook. Each unit carries

- **observed facts** read from the code. For Python these come from the syntax tree: parameter and return types, guarded raises, asserts, parameter mutation, state writes, I/O, loops and recursion. For other languages they are keyword matches marked `(lexical)`. Facts describe the code and are refreshed on every edit.
- **clauses** of kind requires, ensures, effects or raises. These state intent. Claude writes them with `specify_contract` from the request and callers. Clauses are only ever added. An edit to the code keeps them.
- **evidence** per clause, bound to a fingerprint of the unit and of the same-file units it mentions. Editing the unit or one of those units makes its evidence stale.

A unit is in one state.

| State | Meaning |
|---|---|
| unspecified | No ensures clause yet. Stop asks Claude for one follow-up pass. |
| unchecked | Clauses exist and at least one has no evidence. |
| stale | The code changed after the evidence was recorded. Rerun the check. |
| failing | A bound check exited nonzero. Read the log: a violated clause or a broken harness. |
| refuted | A check reported a counterexample for a clause. |
| review | A verifier ran and its report needs a human reading. |
| checked | Every ensures, effects and raises clause has current passing evidence. |
| waived | Recorded as needing no contract, with a reason. An edit cancels the waiver. |

`checked` means the recorded evidence passed. Read the evidence label on each clause: `proved` is a Z3 result in the built-in integer model, `tests_passed` covers executed cases or a bounded CrossHair search, and neither says the clauses capture what the user wanted.

### What Claude does with a contract

1. `contract(path)` returns the units, facts, clauses and next steps.
2. `specify_contract(path, symbol, expected_sha256, ensures, requires, effects, raises)` adds clauses. An integer clause over `result` and `arg0..2` on a supported C or Python function is checked by the built-in adapter at once.
3. `contract_check(path, symbol)` writes a CrossHair check for a top-level annotated Python function. It covers requires and ensures clauses that are Python expressions over the parameter names and `result`, effects clauses of the form `does not modify NAME`, and raises clauses of the form `Error when EXPRESSION`. In ensures clauses a parameter name means its value at the call, so sorting an argument in place cannot hide a broken ordering clause. Clauses it cannot express are listed as `not_expressible` and stay unchecked.
4. `create_check(..., clauses=[ids])` binds a hand-written native harness in any language to the clauses it asserts. Without `clauses` the check's claim becomes a new ensures clause. A harness can print `AP-CLAUSE c3 fail NOTE` or `AP-CLAUSE c3 pass NOTE` lines to report per clause.
5. `waive_contract(path, symbols, reason)` is for units with no behaviour worth stating.
6. `contract_status()` counts unit states across the project.
7. `use_contract(symbol)` returns the contract of code about to be called or composed.

Generated and hand-written checks still run only through the CLI under normal shell permissions, as in 0.5.

### CLI

    sh "$AP/ap.sh" contract FILE                 # refresh and print one contract
    sh "$AP/ap.sh" contract FILE --render        # reviewer comment block
    sh "$AP/ap.sh" contract FILE --drop UNIT ID  # remove a clause (CLI only, never over MCP)
    sh "$AP/ap.sh" contracts                     # coverage of stored contracts
    sh "$AP/ap.sh" contracts --all               # also draft contracts for every program file
    sh "$AP/ap.sh" use NAME                      # contract of code you are about to call
    sh "$AP/ap.sh" catalogue                     # refresh and print .anyproof/CONTRACTS.md

`contract` and `contracts` exit 0 when every unit is checked or waived, 3 when a clause is refuted, otherwise 2. Use `contracts` in CI. Run `sh contract-demo.sh` for a scripted walk through draft, clauses, generated check, a breaking edit and the resulting counterexample. It needs CrossHair.

### Limits

- The hook cannot write intent. Without Claude's follow-up a contract stays a draft of observed facts with unspecified units. Stop asks for one follow-up and then stays silent.
- Unit detection outside Python is a lexical scan for function headers and braces or `def ... end` blocks. It can miss or mislabel units in macro-heavy or unusual syntax. A file with no recognized unit gets a single `<file>` unit. Nested functions belong to their enclosing unit.
- Staleness follows same-file dependencies by name. A change in another file that a unit calls does not mark its evidence stale.
- Documentation and data files (Markdown, JSON, YAML, CSV and similar) get no contract and no longer trigger the Stop follow-up. Test files get no contract; bind them to clauses with `create_check`.
- A CrossHair pass is a bounded search. `Confirmed over all paths` and `Not confirmed` both record as `tests_passed` with the note kept on the clause.
- Contract files hold signatures, clause text and counterexample notes. Commit them for review, and protect them like the recipes. Set `ANYPROOF_CONTRACTS=off` to disable contract files.
- Tested with simulated hook events, real MCP round trips, Z3 and CrossHair on macOS. Private development trials have also exercised live Claude Code and Codex sessions. Verify local permissions and hook activation after setup.

## Automatic mode on macOS and Linux

Install either supported client and sign in. Extract the ZIP into a permanent folder. Use Python 3.12 and a trusted Lean 4.24.0 distribution for kernel checking. From the extracted folder run

    sh setup.sh --lean-home /absolute/path/to/lean-4.24.0

[Setup and recovery](CONTRACT-STORE-GUIDE.md) explains how to use the command-line tool alone, configure detected clients and switch installations. Restart clients and review hook permissions before relying on automatic checks.

For a first trial, start in an empty project and ask Claude to write a Python maximum(a, b) function. Then ask it to implement an order-preserving string deduplicator in a different language. Do not mention verification. Inspect automatic results from that project in another terminal using

    sh "$HOME/anyproof/ap.sh" work

The manual /anyproof:verify command is still available for a targeted review or files that have not just changed. For a one-session trial skip enable.sh and run claude --plugin-dir "$HOME/anyproof" from the project. To remove the user installation run

    claude plugin uninstall anyproof@anyproof-local --scope user
    claude plugin marketplace remove anyproof-local

### What runs automatically

- SessionStart snapshots project metadata. UserPromptSubmit resets the single follow-up allowance. Write, Edit, MultiEdit and NotebookEdit trigger direct file checks. Shell, agent and MCP tool events, including reported failures, compare the project with the prior snapshot. Stop makes another pass. SessionEnd discards the temporary session index.
- Built-in C and Python adapters infer facts and recheck baselines. For recognized integer functions the hook can check a name-based hypothesis, including using CrossHair on a restricted generated Python wrapper. A name is a hypothesis, never an authoritative specification. Unknown implementations, command failures and gaps are queued for Claude. The agent uses the task, callers and tests to choose checks, invoke MCP and create missing contracts or harnesses. Model decisions and permission prompts remain under Claude Code's control.
- The create_check tool stores new agent-authored files under .anyproof/harnesses and .anyproof/recipes. It does not replace an existing check or run commands. The agent runs reviewed project recipes through normal shell permissions. When work remains, Stop requests one extra pass and then stays silent, even if failures remain. This is feedback rather than a merge gate.
- The local task cache keeps per-file summaries, paths, hashes, diagnostics and initial successful test-input fingerprints under ~/.cache/anyproof-v1, indexed by project root. Use ANYPROOF_HOME for an alternative location outside your repository. The work command shows the latest 30 prioritized records. verification_work supports paging. Summaries may include sensitive diagnostics. A new edit supersedes the previous file record. Inspect the current diff before acting on older records. Changing an observed harness or dependency can leave the task open for review. The cache does not provide tamper resistance. Commit useful project recipes and harnesses for reuse. Promote reviewed guarantees explicitly with pin.
- Files are compared at tool boundaries. Intermediate saves inside one command may be coalesced. Background changes that finish after the last scan and changes outside the project are not guaranteed to be seen. Symlinks, binary files, .anyproof, .git, common dependency/cache trees and selected generated files are skipped. The recursive scan is disabled at the filesystem and home roots. Scans may notice other writers. Large projects can hit the internal time budget or the hook timeout. Run from a project directory. Automatic coverage is best effort.
- The CLI was tested on Linux with scripted responses from a local model fixture. The test exercised actual plugin installation, two Write calls, verifier feedback and one Stop continuation. It did not validate a live Claude model or macOS. Other tests use real solver, CrossHair and MCP requests plus simulated hook inputs. Frama-C and OpenJML still require separate installations and end-to-end validation.

## Other demos

Run sh polyglot-demo.sh for SMT-LIB and JavaScript checks (Node optional). Run sh planner-demo.sh for automatic backend selection or sh demo.sh for the original baseline checks. If already installed persistently, use plain claude in the temporary projects.

## Language-independent workflow

1. From the project root set AP to the absolute extracted plugin folder. Run sh "$AP/ap.sh" discover FILE to inspect matching recipes, project hints and a template. Detection hints are optional. No suffix allowlist controls recipe support.
2. Use sh "$AP/ap.sh" plan FILE --tool agent for a template, even if a built-in adapter exists. The command returns 2 when there is no runnable plan yet. Claude can use recipe_template over MCP and its normal Write tool to fill the template and write the native harness.
3. Save the JSON in .anyproof/recipes/NAME.json at the project root. A recipe targets one project-relative source path, one symbol and one claim. Project recipes take priority when they match. Use --tool recipe:NAME for a particular recipe. Multiple different obligations require explicit selection. Commands run from the project root.
4. Plan again, review the executable and every file it can run, then execute on a trusted project. Project commands use the normal CLI shell permission flow. Hooks and MCP never run commands supplied by project recipes. The MCP runner returns use_cli and an argument array for Claude. When calling the CLI, quote each argument separately. The --expect-plan option rejects changes in the planned recipe, resolved tool path, source, harness and declared dependencies.

From examples/polyglot the included JavaScript recipe is

```json
{
  "version": 1,
  "source": "unique.cjs",
  "symbol": "unique",
  "claim": "Remove duplicate strings in first-occurrence order without changing the input array.",
  "kind": "test",
  "harness": "unique-check.cjs",
  "argv": ["node", "{harness}", "{source}"],
  "pass_marker": "PASS 5 stable uniqueness cases"
}
```

    sh "$AP/ap.sh" plan unique.cjs --tool recipe:unique
    sh "$AP/ap.sh" auto unique.cjs --tool recipe:unique
    sh "$AP/ap.sh" pin unique.cjs --tool recipe:unique
    sh "$AP/ap.sh" audit --json
    sh "$AP/ap.sh" audit --run-recipes --json

Use literal {source} or {harness} as standalone array elements. No shell substitution occurs. Choose an executable on PATH, python-plugin for the plugin interpreter, or z3 for the bundled solver. A verifier consuming the source directly can omit harness. Add an optional dependencies array of project-relative files. Canonical paths inside the root, without symlinks, are required. Recipes must be valid JSON up to 64 KiB with simple alphanumeric filenames allowing dot, dash and underscore.

**What results mean**

- test requires a pass_marker line from a successful run. No marker yields review_required. Check the test actually invokes the target. Tests are evidence for executed cases only.
- verification captures the external verifier report as review_required on exit 0. A process exit alone cannot establish a theorem. The SMT-LIB example checks a handwritten formula only. An unsat result does not establish a correspondence with another implementation.
- Nonzero external exits are command_failed and can indicate a failed assertion, compilation failure or setup issue. Inspect logs before attributing a cause. The time limit is 60 seconds and only the tail of each output stream is returned.
- Generic CLI exit 4 signals non-proof evidence or review, including tests_passed, a stored binding and metadata-only audits. Exit 2 signals incomplete work or command failure. The built-in checks also use exits 0 and 3 as described below.

**Persistence and trust**

Recipe pinning stores a versioned binding in .anyproof/bindings and does not overwrite it. A binding fixes the command recipe, claim, harness and declared dependencies. The source may evolve. A metadata audit or check_pinned flags a changed source as pending_recheck. Replay explicitly with audit --run-recipes. Changes to fixed inputs block replay until reviewed. A changed source remains different from the original baseline even after a successful run. Commit the recipe, harness and binding. No general verifier output is promoted into the proved ledger. Protect the ledger and recipes in review. This is not a sandbox. Running auto, pin or audit --run-recipes with a project recipe can execute arbitrary project code with your account permissions. Trust the project and its toolchain before running them. The binding does not hash the installed executable, undeclared imports or environment. Hooks inspect ordinary text edits and skip binary, ledger and environment files. Shell changes are detected by snapshot comparison.

## Built-in integer adapter demo

Use Python 3.10+ (tested with 3.12), a network connection for pip, and a recent Claude Code CLI for the interactive part. Extract the archive once. In Terminal, from the extracted anyproof-0.3 folder run

    sh install.sh --crosshair
    sh planner-demo.sh

CrossHair is installed by default. The older --crosshair option remains accepted. If your default Python is old, use PYTHON=python3.12 sh install.sh --crosshair. The setup creates .venv inside this folder. Keep the folder in place. There is no global install or shell activation. The first test run includes local MCP round trips and simulated hooks. The planner demo compares a simple maximum with a branch implementation and a repair. It writes the three full JSON reports to a temporary demo project. Follow the last two commands printed to start Claude Code there. For just the original C/Python baseline regression test use sh demo.sh instead. That demo also works without CrossHair.

## Built-in automatic planning

In the planner demo project, try this prompt in Claude Code.

> /anyproof:verify Compare maximum.py and branch.py. Both should return the larger input. Choose suitable installed verifiers, derive the contract and generate any necessary harness. Report the actual evidence for each result. Repair only branch.py if you find a counterexample, then rerun the original property.

The automatic hooks suggest planning after Edit/Write. Claude chooses whether to call MCP tools. The slash command explicitly requests that workflow. The CLI also runs without a model. From the plugin folder try

    sh ap.sh discover examples/branch.py
    sh ap.sh plan examples/Max.java maximum
    sh ap.sh plan examples/maximum.c maximum
    sh ap.sh auto examples/maximum.py maximum
    sh ap.sh auto examples/branch.py maximum
    sh ap.sh auto examples/maximum.py maximum --tool crosshair --claim 'result >= arg0 and result >= arg1'

The last example checks only an upper bound. The stronger built-in maximum hypothesis also requires the result to be one of the inputs. A plan can include unavailable tools for inspection. The generated JML preview still prints without OpenJML and returns exit 2 when no runnable option exists.

| Stage | Behaviour |
|---|---|
| discover_verifiers | Inspects file extension, common project markers and installed commands. Tool discovery is heuristic. |
| plan_verification | Accepts path, optional symbol, claim and tool. Detects simple names like maximum, increment and add. For other names Claude supplies an explicit postcondition based on requirements. Checks that the formula constrains the result for at least one input. |
| run_verification | Send path, symbol, claim, expected_sha256 from the plan and optional tool. Regenerates the plan, checks the source hash and runs the selected adapter. Rejects a changed file. Native attempts use disposable files. |
| check_pinned | Rechecks prior guarantees separately. Planning and execution never overwrite the ledger. |

**Selection policy.** Prefer Z3 for functions accepted by the pure expression translator. Check C signed overflow before evaluating postconditions. For standalone Python integer functions with assignments or branching, generate a PEP 316 wrapper and run CrossHair if available. It checks an AST-normalized copy of the function in isolation, without module initialization, imports, calls, loops, decorators or mutable state. For simple standalone C and Java declarations, insert the requested postcondition as ACSL or JML in a temporary copy. Use plain int parameters and a declaration on its own line. The native matcher rejects comments, preprocessor directives, existing annotations and complex declarations. For existing annotated code use native mode. Generated inputs assume valid code and the indicated integer model. Check the preview for semantic fidelity. There is no automatic inference of missing loop invariants, external dependency models or arbitrary input preconditions.

**What Claude adds.** The plugin workflow asks Claude to inspect existing project verification conventions, choose meaningful requirements, review generated inputs, correct harness errors and use the same claim across retries. For languages and projects beyond the adapters, Claude can write and run project-specific harnesses with its normal tools under project permissions. That path depends on the agent. Discovery includes Go, Rust, TypeScript and other common ecosystems. It does not certify those languages automatically.

**Results.** The CLI auto command returns 3 for a refutation or finding, 4 for model evidence, passing tests or a run requiring review, and 2 for unavailable, unknown or errors. Solver success is labeled model_proved. Use anyproof certify with the exact claim and reviewed input rules for independent replay and Lean checking. Only kernel_checked passes that gate. See START.md for supported contracts and trusted assumptions. Inspect the obligation field. A refuted safety obligation leaves the requested functional claim unchecked. An individual proof does not supersede other pinned regressions. In auto mode, an inconclusive or failed tool can fall back to another eligible backend for the same claim. A refutation ends the run. Use --tool to request a single tool. A timeout, unavailable backend or absence of a counterexample is never promoted to proof.

**Execution boundary.** Hooks perform local analysis and provide guidance. The MCP run_verification tool can launch allowlisted native verifiers on generated temporary inputs. Run these only with trusted source, dependencies and tool installations. Temporary directories are not a sandbox. The planner does not install missing tools. It returns harness previews and diagnostics to Claude. CLI auto JSON includes the harness and may contain source code. Keep reports private. No arbitrary shell command is exposed via MCP.

## Original regression demo

Run sh demo.sh if you want to try pinned baselines. From the project, launch Claude with the absolute plugin path as printed. The plugin is loaded for this invocation only. Verify that the contracts server appears in /mcp. Try these three prompts separately.

1. Use Edit to change the comparison in maximum.py from >= to <. Leave the mistake in place. Summarize AnyProof's actual hook output and one counterexample.
2. Use the AnyProof verify_claim tool to check maximum.py, symbol maximum, claim result >= arg0 and result >= arg1. Do not change the baseline.
3. Repair the function with Edit. Call check_pinned to confirm both files again. Report anything unchecked.

You can also invoke /anyproof:verify with a file and requirement. If Claude cannot see the plugin, confirm that .claude-plugin/plugin.json, hooks/hooks.json, .mcp.json and .venv/bin/python exist together. Try claude --debug-file /tmp/anyproof-debug.log --plugin-dir "$AP" with AP set to the extracted directory. Inspect the log locally. Stop also reconciles indirect writes. Hooks are advisory, time limited and may truncate feedback. Use audit in CI or manually for a definitive check of the ledger. Live model behavior on macOS remains untested.

## Built-in CLI

Set AP to the absolute extracted folder, then run from the project root. Paths and .anyproof/ are relative to this root. From the demo directory try

    sh "$AP/ap.sh" check maximum.c
    sh "$AP/ap.sh" check maximum.py --ensure maximum 'result <= arg0'
    sh "$AP/ap.sh" audit --json > report.json

The second query is deliberately false. To create the first baseline for another file use

    sh "$AP/ap.sh" pin path/to/file.py --ensure increment 'result == arg0 + 1'

Review the claims before pinning. Pin records all proved template claims and the optional explicit claim for the whole file. It refuses missing evidence, failed requested claims and overwriting. Commit the generated .anyproof/*.json files to version control. Pinned records contain the path, source SHA-256, model, signature, solver version, proved claims and replayable violation queries. Audit reads all available records and regenerates checks against current sources. A failed previously proved claim is a regression. A missing file, changed signature, unsupported expression or unknown result is incomplete. Review legitimate contract changes separately, then replace the affected baseline through a reviewed version-control change. Protect baseline files with code review. Deletion or tampering is possible for anyone with repository write access. This prototype provides no tamper-resistant enforcement or inventory of deleted records.

Core exit codes are 0 for completed checks, 2 for incomplete or error and 3 for regression. A completed check can include rejected candidate templates. Solver claims apply to the model and do not establish source correspondence. A function with no proved facts cannot be pinned. New files require explicit pinning. Custom claims use zero-based arg0, arg1, arg2 and result with integer constants, parentheses, addition, subtraction, comparisons, and/or. No eval or execution of analyzed files occurs in the built-in checker. Refuted claims include example inputs. Use --json to see solver queries. A query returning unsat rules out a violation in the model. Replay via Z3 is tested, but the queries are not independent proof certificates.

## Existing verification tools

Run from the extracted directory for these examples. Native mode runs local tools and may execute project code, including Python imports. Use it explicitly on trusted code. The raw native command is CLI-only. The separate MCP planner runs generated inputs as described above. The examples use existing PEP 316, ACSL and JML contracts. Built-in checks do not interpret those annotations.

    sh ap.sh tools
    sh ap.sh native auto examples/native/bad_max.py
    sh ap.sh native auto examples/native/good_max.py
    sh ap.sh native auto examples/native/max.c
    sh ap.sh native auto examples/native/Max.java

| File | Native command | Interpretation |
|---|---|---|
| .py | CrossHair check --report_all | A finding or no counterexample reported. Install with --crosshair. |
| .c | frama-c -wp -wp-rte | Review WP obligations, assumptions and prover configuration. Requires a separately installed frama-c. |
| .java | openjml --esc --progress | Review JML verification diagnostics. Requires openjml on PATH. |

The CrossHair bad example should report a finding, the good one no counterexample. The C and Java command wiring is tested with mocks only. Output is JSON with command, source hash, exit status and bounded output excerpts. Exit 0 means CrossHair reported no counterexample with output, 3 a CrossHair finding, 4 a completed command needing review, 2 error, timeout, changed input or no CrossHair output. Native checks are not imported into the proved ledger. For any other language invoke an existing CLI with an explicit argument list, e.g. for a trusted standalone Rust file

    sh ap.sh native custom example.rs -- verus '{file}'

The command runs directly with the absolute filename substituted. The external tool must already be installed. This is a CLI bridge, not a sandbox or a semantic adapter. It times out after 60 seconds. Use the underlying tool directly for large builds.

## Built-in adapter assumptions and extension points

- Valid standalone functions, one to three plain integer parameters, a single return expression, at most 16 functions per file, 64 KiB per file, 80 nodes per expression. No calls, loops, mutation, division, heap, imports or object reasoning. Unsupported syntax is incomplete.
- C uses signed 32-bit int, ASCII source with no comments or preprocessor directives. Comparisons, ternaries, binary + and - and decimal nonnegative int literals are supported. Signed overflow is checked first and blocks result claims on failure. No compiler or ABI validation.
- Python assumes exact built-in int inputs with mathematical integers and no resource failures. Optional int annotations, docstrings, comparisons, conditional expressions, unary minus and binary + and - are supported. No subclasses or runtime type enforcement.
- Template checks are automatic. Claude can propose extra predicates over MCP. Neither process establishes that inferred contracts fully capture user intent. No separate model key is needed.
- ap/core.py defines Backend and Project. A new adapter supplies a versioned model identifier and analyze(source, proposals), returning symbol to signature and named checks. Each check carries status proved, refuted or unknown plus evidence. Explicit keys use the prefix "ensure ". Register by suffix in ap/frontends.py. Bump the model identifier when semantics change. tests/test_workflow.py includes an independent one-bit example without Z3. ap/native.py hosts CLI bridges. The trusted base includes the adapter, translation, solver, runtime and ledger.
- Integrations are local. Hook summaries and MCP responses go to the Claude session. Standard Claude Code data handling applies. There is no background service or automatic submission of source to a separate model.

## References

[Claude Code plugin manifest](https://code.claude.com/docs/en/plugins-reference) · [Hooks](https://code.claude.com/docs/en/hooks) · [CrossHair](https://crosshair.readthedocs.io/en/latest/contracts.html) · [Frama-C WP](https://www.frama-c.com/fc-plugins/wp.html) · [OpenJML](https://www.openjml.org/tutorial/Execution)

## License

AnyProof is licensed under the [Apache License, Version 2.0](LICENSE). See section 3 for the patent grant. Third-party tools and libraries retain their own licenses.
