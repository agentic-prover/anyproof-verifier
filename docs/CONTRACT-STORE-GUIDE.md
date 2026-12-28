# Guide to the contract store (earlier workflow)

Ask a coding agent to implement a feature. AnyProof records what the code promises and shows the evidence for each claim. The first demo finds a wrong shipping charge at exactly $50 and proves the one-character fix.

## Start here

Unzip the package in a permanent folder. For kernel checking on macOS or Linux, use a trusted Lean 4.24.0 installation. Run the following command from the extracted folder.

    sh setup.sh --lean-home /absolute/path/to/lean-4.24.0

Setup checks dependencies, proves a small C arithmetic contract and checks that a wrong claim is rejected before connecting clients. The proof applies to the supported model. This quick check does not run the full test suite. For a CLI-only quick install, use `sh install.sh --quick --lean-home /absolute/path/to/lean-4.24.0` followed by `sh link-cli.sh`. Omit `--quick` from the install command for the full regression suite.

For a trial without a new Lean installation, run `sh setup.sh` or open **Install AnyProof.command** on macOS. If Lean is unavailable, setup warns that kernel proofs are withheld. Repeat setup with the trusted Lean directory when available.

You need Python 3.10 or newer with venv and internet access for installation. Python 3.12 is preferred. Setup installs the Python dependencies and CrossHair locally, runs the checkout demo, links the CLI under ~/.local/bin, and configures detected Codex and Claude Code clients. It leaves existing settings in place and reports conflicts. Hooks run local commands. Review and approve new Codex hooks in /hooks, then start fresh sessions. CLI sign-in and tool permissions belong to each agent. The interactive clients can prompt for approvals that headless runs cannot grant.

Keep this folder in place. If anyproof isn't on PATH, add the following to your shell profile or use sh ap.sh in the installation folder.

    export PATH="$HOME/.local/bin:$PATH"

Run `anyproof doctor` to locate tools. Run `anyproof doctor --proof` to check the installation on an isolated example. Add `--json` for automation. The strict command exits with 2 if the checker is unavailable or either example fails. It does not verify your project. Run anyproof setup again if you add another client. The program works without either agent. For a CLI-only installation with proof checking, use `sh install.sh --lean-home /absolute/path/to/lean-4.24.0` with a trusted Lean distribution, followed by `sh link-cli.sh`. CrossHair is included in the default installer. Without Lean, kernel certification is unavailable.

## Upgrade the CLI, MCP servers and hooks together

Run `anyproof release status` from the installation already connected to both agents. The reported base is the folder you must keep, including its Python environment. Older installations without this command need a separate setup. This feature does not migrate existing connections that already point to different folders.

Unzip a trusted release to a new permanent directory. Install its dependencies using `sh install.sh --quick --lean-home /absolute/path/to/lean-4.24.0` in that folder. Leave the existing launcher and agent settings in place. Close active client sessions. Use the current command to switch, check the reported paths and start fresh sessions.

    anyproof release switch /absolute/path/to/new/AnyProof
    anyproof release status

To restore the previous selection, close your clients, run `anyproof release rollback` and reopen them. Each switch runs the destination's proof self-test, including rejection of a wrong claim. Both versions must have matching client declarations and skill files. This operation runs the selected installation with your privileges. Use only trusted, owner-controlled directories. File fingerprints detect changes to the selected verifier and do not authenticate its publisher or dependencies.

Only a private selection record under the base Python environment changes. A running check or hook can temporarily block a switch. Wait for it to finish and close older clients before retrying. Reopen idle MCP sessions after every switch, including rollback. A protected session refuses requests if the selection or verifier files change. Sessions started with older launchers may lack this safeguard. Project evidence, agent permissions and hook approval settings are left in place. Recheck stale evidence after changing versions. If a selected verifier changes or disappears, restore the previous selection from the original `sh ap.sh release rollback` command. Retain the original installation until you disconnect both clients.

## Switch or roll back the command-line tool only

Install and test the new version in a separate trusted directory. Keep the previous installation intact. From the new directory, run the first command. To roll back, run the second command from the previous directory.

    sh link-cli.sh --switch-from /absolute/path/to/previous
    sh link-cli.sh --switch-from /absolute/path/to/new

Run `sh link-cli.sh --remove` from the active installation to disconnect the command. These operations affect only `~/.local/bin/anyproof`. The launcher must match the expected installation exactly. A customized command, symlink, hard link or unexpected version stops the change. Keep the launcher directory private to your account. Agent settings and hooks still reference their own installation paths. Leave both directories in place until you have checked those connections. Project evidence is preserved and may require replay when the checker changes.

## Your first project

From the project root, ask your agent for a Python function named increment in counter.py that adds one to its integer argument.

    anyproof status
    anyproof dashboard

The dashboard opens a local HTML snapshot. Search by filename or rule and expand a row to see assumptions, evidence and next steps. Rerun the command to refresh. For headless use, run anyproof dashboard --no-open. The default location is .anyproof/dashboard.html. Treat reports and verification data as sensitive project files.

A name-based guess can be mathematically true and still describe the wrong product behavior. Compare inferred clauses to the requirement before using the suggested confirm command. A waiver means a reviewer decided a unit needs no contract. A stale check needs a rerun. Status covers stored contracts and pending team rules. It does not establish coverage of the whole repository.

When a requested formula is proved but a supported literal example disagrees with the modeled output, the static example and composition planners report `review_required`. The formula verdict remains in `inferred_results`. Compare the reported call, expected value and modeled result with the intended behavior before changing code or tests. The example is read statically and could itself be wrong. The planner also flags an unparsed input condition or a truncated set of literal examples for review. It considers at most 80 collected examples per function and skips fitting a formula from a truncated set.

The static integer example checker reports a counterexample only when it satisfies the declared input requirements. If it cannot establish an in-scope witness, it asks for review. A formula proved for every exact integer remains valid on a narrower domain.

### Inferring a rule with a cutoff

For a function that counts adjacent pairs, try literal tests with lengths 0, 1, 2, 5 and 9 and results 0, 0, 1, 4 and 8. Run "anyproof contract" with the source path. AnyProof can suggest zero through length 1 and one less than the length thereafter. The inferred cutoff can differ from the one in the code when the two answers coincide at the boundary.

The candidate comes from at least five distinct inputs, including two observations on each side and consecutive inputs across the proposed cutoff. Both pieces must have integer slopes and offsets. AnyProof checks the candidate for all exact integers using the solver and the independent checker. A disagreement with the code outside the examples prevents publication of that rule. Check that the result captures the intended behavior before confirming it.

For two parameters, vary the limit as well as the amount. For example, test the pairs (0, 5), (4, 5), (5, 5), (2, 2), (3, 2) and (10, 5) with results 0, 4, 5, 2, 2 and 5. AnyProof can infer that the result is the smaller input. It needs five distinct differences between the inputs, including consecutive differences across the cutoff, plus a repeated difference at two different limits. This lets it distinguish a changing limit from a fixed one. The checker supports a conditional return and direct two-argument min or max on integer parameters in an isolated function with standard built-ins.

### When a confirmed rule changes

Confirmation records the rule, function signature (including defaults) and declared input requirements. A change to the implementation alone triggers a fresh check. A changed signature, requirement or rule also needs an intent review, even when the formula still holds. For example, changing the default fee from 8 to 9 changes what a caller pays when it omits the fee. The equality `result == price + fee` can still be true.

Run `anyproof status FILE` to compare the old and new scope. Restore the previous behavior if the change was accidental. For an intended change, check the callers and use the displayed `confirm` command with its `--scope` value. It applies to the displayed change and current source. A later edit requires another review. Older confirmations without a recorded scope also need review. The scope value detects stale commands within a trusted workspace. It does not authenticate who reviewed a change.

Renaming or removing a function leaves its original clauses open for review. A checked replacement has its own evidence. Run `anyproof status FILE` to see the old requirements, then check callers. Restore the original function if the change was accidental. For intentional removal, the owner can use `anyproof contract FILE --drop SYMBOL CLAUSE_ID` for each retired clause while the file exists. For a deleted file, restore it first to review and explicitly retire its clauses. A fresh session can recover removal warnings from the project contract records as long as those records remain intact.

When switching branches or editors, ask the agent to check `verification_work`. Even with an empty session cache, AnyProof compares tracked source files and their linked dependencies with saved contracts, replays supported certificates and surfaces stored failures. A stale caller can list several affected inputs in one task. Refresh those inputs before rechecking the caller. An empty queue says nothing about files without contracts. Run `anyproof status` for a full review of stored contracts. If a file changes during analysis, retry after saving.

When inferred arithmetic rules disagree, AnyProof can show one input and both results. For example, with page 2 and no header, an earlier rule gives offset 32 and the current rule gives 64. Check callers and requirements before deciding which behavior to keep. An inferred rule can be wrong even when it accurately describes the code. The comparison requires an independently replayed affine integer certificate for the current rule and no declared input restrictions. It never approves, replaces or retires a rule.

## Review inferred limits and reproduce failures

Run `anyproof review` after editing a TypeScript file. For simple guarded helpers ending in `PositiveLimit` or `ActionLimit`, AnyProof can infer a minimum of one after rounding down. A counterexample such as `x=0.5 expected 1, got 0` means the code disagrees with that guess. Check the intended minimum with the caller before changing the code.

The proof covers finite numeric input in a small set of extracted functions using standard built-ins. Invalid inputs, fallback values, callers and the rest of the module need separate checks. Unsupported forms receive no new proof. Use `anyproof status FILE` for individual claims and confirmation instructions.

JavaScript and TypeScript team cases can include an optional `"random": 0` alongside `args` and `expect`. The runner substitutes that draw for every call to `Math.random()` during the case and restores the original afterward. Values must be at least zero and less than one. This does not control other random sources or draws captured during module loading. Only run native cases after reviewing the project code.

## Check range and fallback behavior

For a Python function named `clamp`, `clip` or `clamp_value`, try `anyproof plan FILE clamp` with the actual function name. The planner can infer a range rule from parameters such as `value, lower, upper`. It recognizes a reversed-bound guard and nested calls to standard `min` and `max`. It checks every explicit triple of built-in integers against the nearest in-range value and the branch taken for reversed bounds. Equal bounds are valid. Omitted bounds, floats and exception message evaluation still need tests.

For supported TypeScript limit functions, a second rule checks that non-numbers, NaN and infinities return the fallback unchanged. This requires a recognized type and finiteness guard and a fallback parameter whose name includes `default` or `fallback`. The finite-input proof is separate. A wrong constant in the fallback branch can fail even when ordinary inputs look correct.

The planner checks supported expressions locally without executing your project. A guessed requirement can disagree with your product. Check the caller before confirming it. An explicit claim only receives proof evidence for that exact claim.

## Verify that two pieces of code fit together

A proved call condition establishes that the arguments meet the helper's requirements. Check the caller's return claim separately. The contract report groups helper claims by evidence. Only `model_proved` indicates a proof under the stated model. Passing tests and unsuccessful searches for a counterexample have their own fields.

After an upgrade, an old result may appear stale if it lacks a fingerprint for the claim and its assumptions. Refresh the contract and rerun the relevant reviewed check. The same applies when a tracked dependency changes, even several calls away. Fingerprints detect changes within a trusted workspace. They do not authenticate a project supplied by someone else.

Use `anyproof status FILE` for contract evidence, including calls between modules. The narrower `anyproof check FILE` command checks standalone integer functions against their baselines. Imports can prevent that check even when individual contract properties have proofs. An incomplete pinned baseline still needs attention. The work queue lists inferred rules awaiting intent review separately from outstanding checks.

Run `anyproof status FILE` or `anyproof review` on the caller. When the next function needs an ordered range, a caller that computes an upper bound of `count - 1` and a lower bound of zero needs to handle the empty case before making that call. AnyProof shows the caller input and the actual arguments when a requirement fails.

The checker handles direct Python return calls in the same module or through an explicit named import, including a local alias. It supports annotated integer caller parameters, positional and keyword arguments, integer defaults, single-assignment local values, addition, subtraction, comparisons, Boolean conditions and simple early exits. For example, `last = count - 1` followed by `return clip(index, upper=last, lower=0)` still checks the original function’s ordered-bound requirement. Reassigned variables, argument unpacking and dynamic dispatch require manual review. It checks the caller's requirements and path conditions against the callee's declared input requirements. It assumes static name bindings and built-in integers. Unsupported control flow, ambiguous imports and stale dependencies cannot establish compatibility.

In MCP, `plan_verification` can check a stored caller contract or a formula over positional arguments such as `result == 60 * arg0 + arg1`. Inspect the returned assumptions and call boundaries. A failing call leaves the requested output unchecked. Resolve the conflicting input before generating a new test harness. Existing project recipes retain their priority.

A caller can forward a result directly or use it in a calculation. AnyProof follows named calls across modules, rechecks each supported helper body, and checks requirements in execution order. When a helper returns early, the checker includes that result and keeps the branch condition local to the helper. A nested failure identifies the intermediate function and the file and line of the failing call.

This model assumes exact built-in integers and static bindings. It supports single assignments, constant multiplication, simple early returns and conditional claims. It considers up to eight linked calls in the caller, eight active function frames and 24 expanded calls. Recursion, loops and unsupported helper bodies can leave the output unchecked. An input compatibility result may still be available. Some composed results also have an independent finite-domain output check. That check leaves translation equivalence unestablished.

For example, converting 23:59 to a minute index gives 1439. Passing the next index, 1440, to a helper restricted to the same day violates its contract even when the numeric output is correct. A caller can return 86400 directly at the end of the day. AnyProof checks that branch against the output requirement and checks the remaining inputs against the helper’s range.

For simple integer wrappers, AnyProof recognizes short clauses such as `No side effects.` and `No exceptions for integer inputs.` The proof checks that the wrapper and range helper use only supported operations and that no integer input reaches the raising branch, including inputs outside caller assumptions. It assumes exact built-in integers and static standard bindings. Imports, resource exhaustion and external interrupts are outside this model. Other wording and unsupported operations can remain unchecked.

For recognized range helpers the checker can also reprove the nearest-value guarantee and use it to check the caller's integer return clauses. An input compatibility proof alone says nothing about other return values, exceptions, external state or the whole application. Review results only cover identified calls.

## Check string boundaries

The Python checker recognizes simple `removeprefix` and `removesuffix` helpers with a single `startswith` or `endswith` guard and a matching slice. It checks slice boundaries for built-in strings. In particular, removing an empty suffix must leave the text unchanged. The rule excludes custom string methods and subclasses.

A CrossHair message of `Not confirmed.` requires review. AnyProof reports each clause separately. Another solver may prove a different, narrower claim about the same function. Review the assumptions listed beside each result.

## Rechecking a project after a verifier change

Run `anyproof recheck` at the project root to re-certify every saved contract with the installed engine. This explicit command runs local proof checking only and leaves saved contracts, specifications and baselines untouched. It does not execute project code, tests, or recipes. It checks all stored clauses without the interactive four-claim cap. A large project can take some time.

Project audits match each checked file and its contract to the initial inventory, even if a temporary edit is reverted during the run. For Python proofs that cross module boundaries, file and project reports recheck the source hashes and declared requirements used by the proofs before counting them. This includes newly checked effects and normal returns without a saved receipt. If either input changes, retry on a stable checkout. The checks do not lock the project against concurrent edits.

    anyproof recheck --json > before.json
    anyproof recheck --previous before.json --json > after.json

After editing a function, refresh its contract and check the exact claim. If only the implementation changed, the old proof stays stale. The agent can use `save_contract_proof` with the returned `save_args` after a successful check. Saving checks the new implementation again. A changed signature, claim or input requirement needs separate review. The bulk renewal command below is for unchanged source.

If a stored Lean proof stops replaying on unchanged source, inspect the saved requirements first. A replay failure alone cannot distinguish an engine upgrade from a damaged certificate. To replace stale proof evidence for one file, run the following command with your source path.

    anyproof recheck --renew total.rs

The MCP equivalent is `renew_contract_proofs(path)`. This explicit operation rebuilds standalone proofs from the source and the original ordered requirements. It saves the replacements together only after all affected claims pass fresh checking and replay. It leaves other claims, examples and baselines in place. A changed source, changed obligations, unsupported certificate layout, linked proof or interrupted check requires separate review. The JSON report includes old and new theorem hashes. A successful renewal covers only the listed claims under their stated assumptions.

When reviewing Lean source, AnyProof lists ordinary definitions and theorem declarations by their namespace-qualified names. This is a lexical inventory. It does not elaborate Lean, execute commands or check proofs. Changes anywhere in the module reopen the affected review, including changes to imports or options in the file. Ambiguous names, unsupported syntax such as quotations, and files above the declaration limit can produce a whole-file review. When upgrading from the generic scanner, check `removed_contracts` before assigning earlier requirements to the newly identified declarations.

A renamed function can satisfy its new contract while leaving the old name without an implementation. File certification and project rechecks list those requirements under `removed_contracts` and return a nonzero exit code, even without an earlier report. Review the old callers and requirements before deciding whether to restore or retire the old function. An individual function proof covers only that function.

Use different paths for the input and output reports. The comparison checks return values, side effects and exceptions by file, function, clause kind, exact text and ordered input rules. Missing claims remain visible across consecutive comparisons until restored. Review the `missing_claims` entries in JSON. Keep a trusted earlier report to detect omissions. It can never certify a claim. The verifier fingerprint covers installed AnyProof Python and Lean modules, the interpreter version, selected package versions and the Lean executable. It is a change detector, not an attestation of all runtime dependencies. The checker compares snapshots before and after certification and discards the run if it detects drift. Keep the project stable during a run.

Exit code zero requires at least one checked claim, complete certification of the saved records, and no missing prior claims when comparing reports. Missing files, corrupt records, unsupported behavior and unproved clauses require review. The scope is limited to saved contracts. Unrecorded code, actual deployment and the correctness of the supplied requirements are outside this result. A historical report cannot invalidate itself. Recheck after upgrading the engine or correcting the language model.

## Checking an existing claim without a harness

For a saved native arithmetic claim or an eligible Python output bound, run `anyproof plan FILE SYMBOL --claim 'EXACT CLAIM'`. When the plan reports `source_contract`, review the listed conditions. A pending plan means no proof has run. The agent can pass `certify_args` directly to the MCP tool `certify_contract`. The CLI equivalent is `anyproof auto FILE SYMBOL --claim 'EXACT CLAIM' --expect-plan PLAN_ID` with the returned identifier. If the assumptions changed, replan.

This path only checks the requested claim. It does not run project commands or write the result to a test ledger. Other open items can still appear in the work list. Explicitly configured recipes keep their existing priority. Review those commands separately before running them.

## Checking output bounds

For a supported direct return, guarded return or straight-line local assignment in Python, Rust, Java, C++ or C, omit the claim on a new function to ask for a formula and a possible output range. AnyProof tries numeric endpoints and can use an input parameter as a bound. Inferred claims need a human review of intent. Only a separate `kernel_checked` result under `inferred_bound` certifies the proposed range. The interval describes limits and does not guarantee every value between them is reachable.

For the inclusive range example in the demo, run

    anyproof vc range_size.c size --requires '["0 <= first <= last","last <= 1000000"]' > inferred.json
    anyproof vc range_size.c size '1 <= result <= 1000001' --requires '["0 <= first <= last","last <= 1000000"]' --replay inferred.json

The second command selects the matching range certificate and checks it against the supplied claim and current source. A replay of the equality alone covers only the equality. You can also supply a single comparison such as `result > 0` or a two-sided comparison such as `0 <= result <= total`. Write `result` by itself, in the middle for a chained comparison. The endpoints can be supported affine expressions. Input conditions remain explicit assumptions.

Lean independently parses the output comparison bytes in `comparisonAgreement`. The `parsedBound` theorem connects the checked source expression to that bound. For Python, the separate bytecode check covers the equation shown in `bytecode_claim`. Native checks still require safe signed 32-bit intermediates. A model witness is a test candidate. Check it against the actual code. Unsupported claims remain open.

## Checking integer contracts in five languages

Use `anyproof vc FILE SYMBOL` to recheck a saved output requirement under its original input conditions. When several requirements exist, check the individual results. A partial result means at least one obligation remains open. Leave out `--requires` to reuse the stored conditions. Supplying different conditions without an explicit claim withholds the check.

For a function without retained output requirements, the same command proposes a formula without writing a contract. Supply an independent equality when you know the intended behavior. The installed MCP equivalent is `certify_contract` with `standalone=true`. For saved contracts, use `anyproof certify FILE` or its exact-claim form. These commands read source without running project code.

For a standalone function named `size` returning `n*4 + 8`, try

    anyproof vc units.c size 'result == 8 + 4*n' --requires '["0 <= n <= 100"]'
    anyproof vc units.cpp size --requires '["0 <= n <= 100"]'
    anyproof vc units.rs size --requires '["0 <= n <= 100"]'
    anyproof vc Units.java Units.size --requires '["0 <= n <= 100"]'
    anyproof vc units.py size

Save and replay a certificate from the project root with the same independently supplied equality and ordered input rules.

    anyproof vc units.c size 'result == 8 + 4*n' --requires '["0 <= n <= 100"]' > size.json
    anyproof vc units.c size 'result == 8 + 4*n' --requires '["0 <= n <= 100"]' --replay size.json

Replay rebuilds the Lean module from current source and integer data. It never runs supplied Lean text. The checker requires the original source digest, exact requested claim, parameter order, conditions and reconstructed theorem hash. It does not call the SMT solver to search for a certificate. The installed Z3 library is still used to construct expressions. Python also rechecks bytecode.

You can also replay a checked source counterexample for a signed array update, a narrow array accumulator, an index sum or a Python list loop that divides by zero. Save the JSON returned by `anyproof vc` and pass it back with `--replay`, using the same source, symbol, claim and ordered input rules. Both the compact report and the full report work. For example, with a Rust loop that multiplies the selected elements by `factor`, try

    rules='["start <= stop <= len(points)","-46341 <= each(points, start, stop) <= 0","-46341 <= factor <= 0"]'
    claim='points == mul_range(old(points), start, stop, factor)'
    anyproof vc scale.rs scale "$claim" --requires "$rules" > overflow.json
    anyproof vc scale.rs scale "$claim" --requires "$rules" --replay overflow.json

Both commands return exit code 2 because the positive contract remains unproved. A successful counterexample replay has a `replay` message and `counterexample_check` set to `kernel_checked`. The checker reconstructs the failing case without a new solver search. A changed witness, mismatched certificate or unavailable checker leaves the replay unconfirmed. The result covers the source model only. It cannot be saved as a successful contract.

Use `--full` for the complete Lean source. Review any inferred claim against intended behavior. The solver may propose an input that overflows or violates a claim. Such an input is model evidence until independently checked. The checker refuses empty domains and unsupported constructs. It never silently narrows the requested range.

The native readers conservatively reject reserved names, including some contextual keywords, and treat Rust prelude variants such as `None` as possible patterns. Choose a fresh variable name if a binding is refused. The standalone arithmetic rules exclude C, C++ and Rust entry points named `main`. A restricted source proof still assumes a well-formed program in the stated language environment. Run the project compiler and its tests as well.

The common language includes one to three parameters, integer literals, addition, subtraction, negation and multiplication by a literal. Python requires exact annotated integers. C and C++ use one standalone signed 32-bit int function, Rust one i32 function, and Java one static int method in a standalone class. Use simple ASCII sources without macros, imports, attributes or comments for the fixed-width path. Every evaluated intermediate result must fit the signed 32-bit range. Java wrap, Rust overflow and C or C++ undefined overflow all withhold this mathematical-integer guarantee. Input conditions use mathematical integer comparisons. For straight-line arithmetic the equality must have a common affine form even outside those conditions.

### Calls to a local helper

The standalone checker can follow a direct call in a file with two functions. The helper comes first and returns an arithmetic expression. The caller passes one to three positional arithmetic arguments and returns the helper result directly. For example, save this as `count.c`.

```c
static int twice(int x) { return 2 * x; }
static int count(int n, int used) { return twice(n - used); }
```

Run `anyproof vc count.c count 'result == 2 * n - 2 * used' --requires '["0 <= used <= n <= 100000"]'`. If the helper has a stored requirement such as `0 <= x`, AnyProof also checks that every call meets it. Strengthening this to `0 < x` invalidates the saved caller proof. When `n == used`, the caller passes zero. Without a stored helper contract the checker uses the helper body directly with no additional declared requirements.

The same form works for typed Python functions, C++, two static Java methods in a single class, and Rust functions returning an i32 expression. The file must fit within 4,096 ASCII bytes. The checker assumes fixed function bindings. It checks all arguments, including unused ones, before checking the helper body. It does not support recursive calls, overloads, nested calls or cross-file dispatch in this standalone path.

### Minimum and maximum contracts

For a guarded return that clips a difference at zero, use `result == max(0, width - shift)`. For an upper limit, use `result == min(value, limit)`. These operators compare two mathematical integer expressions in the contract. Lean reads the operator and both operands from the original claim. The supported program body still uses a comparison and two returns.

If a file check reaches its time or claim limit, each deferred output includes `certify_args`. Pass those arguments to `certify_contract` to check that claim against the current file and stored requirements. This read-only operation leaves prior tests and saved evidence intact.

### Integer lists in Python

The CPython 3.12 checker recognizes three simple ways to sum a stable list. Iterate over its elements, index it with `range(len(prices))`, or advance an index from zero with `while i < len(prices)`. Start the total at zero, add one element per iteration and return the total. The accepted source layout is restricted. The checker compares the original declaration and the compiled instruction stream against the same formal traversal. No project module is imported.

The invariant says that the total equals the sum of elements already visited. The remaining length must decrease. The result applies to exact built-in lists of exact built-in integers without concurrent mutation. An integer subclass can redefine addition. A Python annotation alone does not enforce that input scope. Check whether the proposed scope matches actual callers before relying on it. The checker does not prove that external input was validated.

For a direct Python call such as `return total([10, True])`, AnyProof can flag index 1 because the helper requires exact integers. Lean checks the literal input against a supported sum helper's current requirement. This assumes static local imports and covers two small top-level files, a single named import and one parameterless caller with a direct return or equality assertion. Use ordinary decimal literals separated by a comma and space, up to 32 elements. The caller may also build a list with up to 16 local assignments, `append` calls and writes at literal integer indexes. Lean reconstructs the source and computes which names share a list. For example, after `other = prices`, `other.append(-300)` changes both views. A subsequent `other = []` leaves the refund in `prices`. A write such as `other[-1] = -300` replaces the last item. If the list is empty, AnyProof reports the failing line, index and current length and withholds the total. Branches, external values, dynamic indexes, slices and other methods still need review. For valid inputs, Lean applies the loop theorem to the decoded list and checks the exact helper result. For example, `assert total([120, 1, -10]) == 110` reports the expected 110 and the modeled result 111. This checks the equality under the model. It does not establish that the caller runs or that assertions are enabled. When an edited test is also a source of examples for the helper, refresh the helper contract first and then refresh the test.

For supported Python sums, Lean checks the conversion from modeled type tags to an integer list and connects it to the execution proof. The conversion excludes booleans, integer subclasses, list subclasses and other objects. Correctly classifying actual Python objects remains an assumption. The full proof shows the input condition in `input_domain`. A name such as `type` or `all` can shadow the built-in used in that condition, so rename it before requesting a proof. Existing traversal receipts are rechecked with the current type-domain theorem.

### Checking an in-place list update

For this CPython 3.12 function, `contract` proposes a postcondition covering the entire list. Review it against the caller before saving it. The function changes its input, so a no-side-effects claim would be wrong.

```python
def fill(values: list[int], start: int, stop: int, value: int) -> None:
    for index in range(start, stop):
        values[index] = value
```

The domain requires an exact built-in list of exact integers, exact integer arguments, exclusive access and `0 <= start <= stop <= len(values)`. Lean checks the store instruction, the loop bounds and the contents of every position after return. The function returns `None`. Positions from `start` through `stop - 1` contain `value`. The length and every other position match the snapshot called `old(values)`. An empty interval writes nothing. All aliases see the new contents.

The loop may start with an empty-range check followed by an indented bare `return` on the next line. For this interval use `if start >= stop:`, `if stop <= start:` or equality in either order. For a prefix use `if not stop:`, `if stop == 0:` or `if stop <= 0:`. For the whole list use `if not values:`. The input bounds still apply. Lean checks the branch and the remaining loop under a CPython 3.12 bytecode model that treats the loop entry as a fresh stack with relative jumps. This assumes the interpreter follows the modeled instructions.

A caller in a second top-level Python file can check the resulting list. Save the exact proposed input conditions and postcondition for the function above in `cart.py`. Refresh the contract for this caller.

```python
from cart import fill as adjust

def order():
    xs = [1, 4, -3]
    adjust(xs, 1, 3, 7)
    assert xs == [1, 7, 7]
```

AnyProof checks the call bounds and recomputes each position from the helper proof. Changing the first expected element to 7 refutes the assertion. Omitting the assertion still reports the modeled list. A zero divisor is allowed on an empty interval under the standard conditional divisor rule. A range outside the contract refutes the input requirement even if a particular interpreter would accept it. The check covers one local list with up to 32 signed integer literals, one positional update and an optional equality assertion. Lean matches the caller source to its CPython 3.12 import and function instructions, including the local list, arguments, call target and assertion branch. With assertions enabled and valid inputs, `caller_outcome` distinguishes a normal return of None from an assertion error. Invalid inputs leave execution beyond the call unchecked. This assumes static local imports, ordinary built-ins, no outside interference and the modeled CPython instruction semantics. It excludes interpreter faults, resource exhaustion and optimized execution with assertions removed.

When you reopen the project, AnyProof reconstructs the call from both files and the helper contract. It checks those inputs again after replay. Missing evidence or a changed outcome sends the call back for review. Refresh the helper first and then the caller. When moving a Python project, leave generated `__pycache__` directories behind. Cached bytecode compiled at a different path can prevent replay.

To update existing integers, replace the assignment with `values[index] += value`, `values[index] -= value` or `values[index] *= value`. You can also use the explicit form, such as `values[index] = values[index] - value`. Both sides must use the same list and index. The suggested contract describes each result using its original value, for example `old(values)[j] - value`. CPython uses different instructions for these two forms. Lean checks the actual instruction sequence, including the indexed read, arithmetic, stack operations and store. The integer model is unbounded and excludes resource exhaustion.

For time buckets and cyclic offsets, Python list loops also support `//=`, `%=` and the corresponding explicit assignments. The inferred rule for an interval is `value != 0 or start == stop`. A zero divisor is safe for an empty range because the arithmetic instruction is never reached. Every nonempty range needs a nonzero divisor.

If a caller already guarantees `value > 0`, `value != 0` or `-100 <= value < 0`, use that comparison in place of the inferred final rule. Keep the preceding list, type and index clauses unchanged. Use the actual divisor name, one space around each comparator and integer literals of up to ten digits. Lean checks the rule text, a satisfying value and the implication for every permitted divisor. A condition like `value >= 0` still permits a failing call. The checker can show that failure without altering the stored rule. Contradictory conditions receive no proof.

You can keep up to 12 divisor comparisons across several requirements or join them with `and`. For example, `value >= 0` and `value <= 60` still allow a failure. Adding `value != 0` excludes it. Lean checks all clauses together and requires a common witness. The checker reports contradictory conditions such as `value > 0` together with `value <= 0` for review. This diagnostic comes from the integer comparison analysis. It does not certify the function. Arbitrary Boolean expressions and references to other parameters remain outside this comparison rule.

Floor division rounds toward negative infinity. For example, `7 // -3` gives `-3` and `7 % -3` gives `-2`. Lean checks the quotient and remainder identity, the remainder bounds for both divisor signs, and agreement with the modeled CPython 3.12 bytecode. True division and custom numeric types are outside this rule.

When the contract includes the exact list, integer and index requirements but omits the divisor guard, AnyProof can check a one-element example with a zero divisor. A `kernel_checked` counterexample traces the modeled CPython instructions from function entry to the failed arithmetic operation and rules out a normal return on that input. The original contract stays open. Check whether callers can pass that input before changing code or accepting the proposed requirement. If other requirements are missing, AnyProof proposes the full domain for review without claiming a fault.

The same checker covers `range(stop)` without a start argument and `range(len(values))` without either bound. It does not cover resizing, concurrent writes, negative indices or a second mutable list.

### Checking native array fills

A Java whole-array loop may cache the array length alongside the index initializer and use a single unbraced store. The checker proves that stores preserve the length and that both loop guards yield the same result. The source reader still requires a standalone class with one method.

For C, C++, Java and Rust, a standalone integer fill can use a forward `for` or `while` loop with a strict upper bound and a single indexed assignment. The postcondition `values == fill_range(old(values), start, stop, value)` describes the entire buffer. Exactly the positions from `start` up to but excluding `stop` receive `value`. Other positions and the length match the original snapshot. An empty interval performs no writes.

| Input | Required access and bounds |
|---|---|
| C or C++ `int *values` | `0 <= start <= stop` and `writable(values, stop)`. This assumes live, initialized, aligned storage for the first `stop` integers with valid pointer arithmetic. A zero count needs no access. |
| Java `int[] values` | `values != null` and `0 <= start <= stop <= len(values)` |
| Rust `&mut [i32]` | `start <= stop <= len(values)`, with 64-bit `usize` bounds |

### Updating existing elements

In the same C, C++, Java and Rust loops, AnyProof can propose a contract for `values[i] += value`, `values[i] -= value` or `values[i] *= value`. It also accepts the corresponding explicit assignments that read the same index. The usual access and bounds rules above still apply.

For addition, the proposed result is `values == add_range(old(values), start, stop, value)`. The extra requirement `fits_add32(values, start, stop, value)` means that each original element in the half-open interval plus the operand must fit in a signed 32-bit integer. Subtraction uses `sub_range` and `fits_sub32`. Multiplication uses `mul_range` and `fits_mul32`. Each original element in the interval times the multiplier must fit in a signed 32-bit integer. For example, multiplying −2147483648 by −1 falls outside this domain. For example, adding one to 2147483647 violates the addition requirement. A caller must establish this condition before relying on the guarantee.

For these signed array updates, Lean also checks a second loop model that converts both operands to 32-bit words before performing the arithmetic. It checks operand order, termination, the updated values and preservation of other cells under the stated access and overflow requirements. This source certificate excludes overflowing inputs. Checking a particular compiler output requires separate evidence.

You can also supply ranges you already know about the inputs. Keep the access and index requirements, then replace the final `fits_…` rule with two clauses. For a Rust scaling loop, try

    anyproof vc scale.rs scale 'points == mul_range(old(points), start, stop, factor)' --requires '["start <= stop <= len(points)","0 <= each(points, start, stop) <= 255","-2 <= factor <= 2"]'

If you know only one range, supply it after the access and index conditions. For example, to find which scaling factors are safe for byte values, run

    anyproof vc scale.rs scale 'points == mul_range(old(points), start, stop, factor)' --requires '["start <= stop <= len(points)","0 <= each(points, start, stop) < 256"]'

The proposed requirement is `-8421504 <= factor <= 8421504`. Lean checks that these are exactly the signed factors that work for **every** value in the given interval. You can also start with the factor and infer the element range. Either range can come first. For a nonempty slice, this assumes independent inputs. Relationships between the two inputs may allow other safe pairs.

One-sided conditions such as `factor >= 0` or `0 <= each(points, start, stop)` use the signed 32-bit type for the missing endpoint. You can combine up to eight comparisons of the same input in a clause with `and`. For example, `factor >= 0 and factor < 2` permits exactly 0 and 1. Lean checks the intersection against the original text. Keep the element and factor comparisons in separate clauses. You may supply up to eight clauses for each input in any order after the access rules. For example, `["start <= stop <= len(points)", "factor >= 0", "factor < 2"]` allows scaling every signed 32-bit element by zero or one. AnyProof intersects all clauses on each input. Adding a requirement preserves the existing clauses. Saved evidence binds their exact order, so recheck it after edits. Contradictory requirements receive no proof, even if an empty slice could satisfy them.

When every possible signed 32-bit value of the other input is safe, AnyProof checks the original claim directly. For instance, `0 <= factor <= 1` permits all signed elements, including −2147483648. With `factor == -1`, that minimum element would overflow and the caller still needs a restriction. The direct proof assumes the declared 32-bit source types, preserves the supplied rule and can be saved like other source proofs.

A checked `range_proof` covers the proposal and the update under the proposed conditions. The original claim stays `proof_withheld` with exit code 2. Check the callers before adding a condition. If callers can exceed the proposed range, handle those cases in the code. No contract changes automatically. To replay a saved proposal, supply the same source, claim and original partial requirements with `--replay proposal.json`. A successful replay still exits with code 2 because the caller obligation remains open.

For signed addition and subtraction in supported C, C++, Java and Rust loops, you can also relate each selected element to the same operand. For example, if `bias >= 0` and `each(samples, start, stop) >= bias`, subtracting the bias is safe. Keep the access rules first, then supply up to eight clauses. Use one comparison per related clause with `<`, `<=`, `==`, `>=` or `>`. Each side may contain one addition or subtraction. These are mathematical integer comparisons on original inputs. Avoid evaluating them with overflowing machine arithmetic in a runtime guard. Lean checks that a pair exists and either proves safety for every permitted pair or checks a specific failing pair. You still need to establish the conditions at the caller.

When a checked example shows overflow, look for `safe_subset.append_requires` in the result. For instance, adding a nonnegative `bias` can require `each(samples, start, stop) <= 2147483647 - bias`. Lean checks that appending the suggested conditions keeps exactly the safe pairs allowed by your original rules. The example still refutes the original claim. AnyProof leaves the contract unchanged. Check that callers guarantee the conditions before adding them. If they cannot, handle overflow in the code. A suggestion is omitted when no safe pair exists, the clause or checker limits are exceeded, or the operation is unsupported. Replay checks the suggestion along with the failure.

Java array forwarding also works inside a single class with a package declaration, including a public class. Use the short class and method names, such as `Axis.move`, and the path to that source file. The source checker validates the package prefix and both methods together. This check covers the source call under direct local binding. It does not check class loading or compiled dispatch.

Check the helper and its caller separately in a two-function file. For C, C++, Rust and Java, select the first function to prove its array update under its own input requirements. Select the second to check the direct forwarding call. A caller may guarantee enough to prevent overflow even when the helper's broader contract permits it. In that case the helper stays open. A change to either definition requires rechecking the file. These checks cover source semantics only.

For a longer chain, put the signed array update first, followed by wrappers in call order from the innermost to the outermost. Each wrapper must pass every argument unchanged, in position, to one earlier definition. Multiple wrappers may call the same helper. For example, `calibrate` can call `adjust`, which calls `subtract`. Parameter names may differ. Select `calibrate` to check its conditions against both downstream functions. A checked counterexample identifies the violated requirement, including a scalar requirement on an empty slice. Saving a different requirement on either downstream function invalidates the entry proof. Check each function separately if it is also called directly. A sibling wrapper can have stricter requirements without restricting a different entry that never calls it. Changing a sibling’s contract leaves that entry’s proof valid. Editing the source file requires rechecking. Recursion, external calls and arbitrary call graphs are outside this rule. File and proof size limits still apply.

A wrapper may call the next function only for a nonempty slice. Use a braced `if (lo < hi)` or `if (hi > lo)` around the call. Rust uses `if lo < hi`. For a prefix use zero as the lower bound. For a whole array use its length. The checker requires the exact bounds passed to the update and no other work in the wrapper. Empty slices leave the array unchanged. A scalar condition still applies to every function entered before the guard. A call inside the guard can violate its callee’s condition only on a nonempty slice. Input suggestions can be conservative. Review them against the requirements of your callers.

You can also return before the call on an empty slice. For example, use `if (lo == hi) return;` in C, C++ or Java, or `if lo == hi { return; }` in Rust. Braces around the return are optional outside Rust. Under the required ordered bounds, Lean checks that `lo == hi`, `hi == lo`, `lo >= hi` and `hi <= lo` all skip exactly the empty slice. The wrapper must then make one unchanged positional call. Reversed input bounds remain outside the contract, even if an early return would handle them.

For a direct array call, put the signed addition, subtraction or multiplication helper first and the forwarding function second in the same file (in the same class for Java). Keep the parameter types and forward each argument once, unchanged and in order. Names may differ. For example, when a caller passes `data, lo, hi, offset` to a helper declared with `samples, start, stop, bias`, the helper condition `each(samples, start, stop) >= bias` becomes `each(data, lo, hi) >= offset`. Lean checks the names and their positions against both definitions. When the helper has recorded signed input comparisons, refresh the file contract to see a proposed caller contract. Review inherited requirements and any additional overflow conditions before accepting them. You can also select the forwarding function and supply the access rules and signed comparisons. For example, a caller with `bias >= 0` and `each(samples, start, stop) >= bias` can satisfy a helper requiring `each(samples, start, stop) >= 0`. Lean checks the helper body, the call, and the implication for stored input requirements. A scalar condition must hold even on an empty slice. Changing helper requirements invalidates saved caller evidence. This rule assumes direct local binding and leaves other helper claims and external callers unchecked.

For multiplication, give independent signed bounds on the selected elements and the multiplier. If the helper requires `-2 <= factor <= 3` and the caller forwards `rate`, AnyProof can propose `-2 <= rate <= 3` and `-715827882 <= each(data, lo, hi) <= 715827882`. Lean checks all four endpoint products and proves that every product between them fits a signed 32-bit integer. Check any proposed restriction against the intended input domain. This rule also covers renamed arguments, chains and empty-range guards. Comparisons relating a cell directly to the multiplier remain unsupported.

When the caller permits an input that violates a recorded helper condition, look for `array_call_mismatch`. The checked example shows both sets of parameter names and the unmet requirement. For example, `offset >= 0` permits zero while the helper may require `bias > 0`. An empty slice can expose this mismatch because the helper still receives the scalar. This establishes a contract incompatibility. The function might still produce the expected result. Review the caller guard and the helper requirement before changing either. Replay requires the same helper contract.

If the report includes `compatible_subset.append_requires`, AnyProof has checked a possible repair using the caller’s parameter names. For example, the helper condition `bias > 0` can translate to `offset > 0`. Under the same access rules, Lean checks that appending these conditions retains exactly the inputs satisfying both original contracts and proves the forwarded update for those inputs. The caller’s existing contract stays open. Review the excluded inputs at upstream call sites before narrowing the contract. If those inputs must remain valid, handle them in the implementation or revisit the helper’s requirement. A report can still contain a checked failure when no repair with a nonempty slice can be established.

Both clauses accept strict or inclusive integer bounds and fixed values. For example, use `0 <= each(points, start, stop) < 256` together with `factor == 2` for doubling unsigned byte values stored in signed 32-bit slots. Lean checks that the exact comparisons are equivalent to the inclusive limits used for the arithmetic proof or overflow example. A strict endpoint may sit one past the signed range, as in `-2147483649 < factor < 2147483648`. Empty ranges of permitted values and values outside signed 32-bit storage are rejected.

Here `each` covers the original elements from `start` up to, but excluding, `stop`. Use `0` for a prefix and `len(points)` for the end of a whole slice. The caller must establish both ranges. Lean checks that every possible pair produces a signed 32-bit result and proves the update under those bounds. This works for addition, subtraction and multiplication in the supported C, C++, Rust and Java loops. For matching objects and classes, `--full` includes the range proof and the machine proof.

If the input ranges allow overflow, AnyProof shows a one-element array and the operand that triggers it. For example, allowing −46341 for both inputs permits the product 2147488281. That exceeds the signed 32-bit maximum by 4634.

The contract stays `proof_withheld`. A separate `counterexample_check` of `kernel_checked` means Lean verified the source binding, input ranges and failed arithmetic step in the restricted model. With `unchecked`, treat the pair as a diagnostic only. For this result, a request with a class or object file stops at the source check. No binary behavior is certified.

The example may be unreachable if the caller always supplies an empty slice or the inputs depend on each other. Use the original per-element rule when it describes the caller more precisely.

Lean checks termination, the signed result of each write, and preservation of length and every element outside the range in the restricted source model. An empty interval performs no arithmetic. The guarantee excludes overflowing inputs. For Java, supply a matching class file to check compiled instructions too. The ARM64 object check covers supported C and C++ prefix and interval updates and Rust whole-slice, prefix and interval updates. For these arithmetic loops, the JVM model uses 32-bit stack operands. The ARM64 model checks the instruction’s source and destination registers, recognizes unshifted 32-bit ADD, SUB and MUL, and evaluates the two words directly. Both checks assume the specified instruction semantics and exclude runtime and hardware faults. For supported Rust subranges, Lean also proves that the bounds panic block is unreachable on the stated domain.

The prefix form omits the start argument and begins at zero. Java and Rust can also use the array or slice length directly. All models assume exclusive access during the call. Aliases observe the new contents. Check the proposed domain against callers before saving it. The Lean theorem covers restricted source semantics and machine-width arithmetic. It does not certify compiled instructions for native fills.

### Checking a backward Python sum

For a standalone CPython 3.12 function, AnyProof proposes the exact sum and the empty-list result. Check that callers provide a stable built-in list of exact integers. Subclasses can override arithmetic or indexing. A type annotation alone cannot guarantee this.

```python
def sum_cart(prices: list[int]) -> int:
    total = 0
    i = len(prices)
    while i > 0:
        i -= 1
        total += prices[i]
    return total
```

A backward sum may name its returned accumulator `result`. The exact-list rule can also be written as the following two clauses in order, with the parameter name substituted. Here “built-in list” means the exact type and excludes subclasses. Other prose remains unchecked.

- `prices is a built-in list whose elements are all exact built-in integers`
- `prices is not modified by anything else during the call`

The checker also accepts `while i:`, `i = i - 1` and `total = total + prices[i]` in any combination. Lean checks the entire declaration, instruction words and cache positions. It proves that every read is in bounds, the counter reaches zero and the result equals the mathematical sum under the stated model. Runtime tracing, resource failures and concurrent mutation are outside the proof.

### Checking a widening array sum

Save this standalone class as `Totals.java`.

```java
class Totals {
    public static long total(int[] values) {
        long sum = 0;
        for (int value : values) {
            sum += value;
        }
        return sum;
    }
}
```

Run the following command from the file's directory.

    anyproof vc Totals.java Totals.total 'result == sum(values)' --requires '["values != null"]'

The checker requires the non-null condition explicitly. Confirm it against actual callers. A successful result means the sum is exact, each access stays in bounds and every intermediate total fits in a signed 64-bit integer under this model. The checker also supports separate claims for normal return, no external writes or I/O, and the empty Java array result. A proof of this method alone leaves validation of its callers open.

The same fold theorem covers these restricted standalone forms. Parameter names in the rules must match the declaration.

| Language | Loop and types | Required input conditions | Result clause |
|---|---|---|---|
| Java | Enhanced or indexed `for`, or indexed `while`, over `int[]` with a `long` accumulator | `values != null` | `result == sum(values)` |
| Rust | Iteration over `&[i32]` by reference, by index in `0..values.len()`, or by indexed `while`, widening each element to `i64` | `len(values) <= 4294967295` | `result == sum(values)` |
| C and C++ | Indexed `for` or `while` over `const int *values` with a `long long` accumulator | `0 <= n` followed by `readable(values, n)` | `result == sum(values, n)` |

Backward scans have source proofs for C, C++, Java and Rust. Start the index at the input length. While it is positive, decrement it in a separate statement before adding the indexed element to a wide accumulator. Use `--i;` or `i--;` in C, C++ and Java, and `i -= 1;` in Rust. Lean checks termination, each read, signed 64-bit suffix sums and preservation of the input. For supported Java class files, Lean also checks that the zero test skips the decrement and that each source iteration agrees with the JVM load, widening, addition and backward branch. For supported single-function macOS ARM64 objects, Lean checks the C and C++ post-indexed load or the Rust scaled-index load against the source predecessor, including the branch that skips empty inputs. The proof assumes a stable readable array, valid ABI arguments and nonwrapping address calculations.

A forward indexed traversal starts at zero, tests a strict upper bound, reads `values[i]` once and advances by one. It can use `acc += values[i]` or `acc = acc + values[i]`. Rust requires `values[i] as i64` before addition. In Java, for example, the enhanced loop above can be replaced by this loop with the same contract.

```java
int i = 0;
while (i < values.length) {
    sum += values[i];
    i++;
}
```

For C and C++, the sum covers the first `n` elements. The caller must establish that these elements belong to a live, initialized, aligned array and remain readable. Zero elements require no read. The model assumes 32-bit signed `int`, 64-bit signed `long long` and no preprocessing changes. All four forms require a stable input, a zero initializer, a braced loop with a single addition and a final return. The proof relies on the restricted language model and trusted compiler and runtime. It excludes resource exhaustion and asynchronous interruptions.

### Checking macOS ARM64 objects against source

For a signed array update followed by one positional wrapper, you can check either exported function in the same object. Supply the selected function's parameter names and input bounds. AnyProof checks both copies of the loop, their entry offsets, symbols and unwind records. The caller also has to satisfy the helper's recorded input conditions. The helper must be safe independently of the wrapper.

For example, suppose a C function `scale(int *prices, int count, int factor)` multiplies a prefix in place and `apply(int *data, int n, int rate)` calls it with those arguments in order.

    clang -arch arm64 -O1 -fno-vectorize -fno-unroll-loops -c prices.c -o prices.o
    anyproof vc prices.c apply 'data == mul_range(old(data), 0, n, rate)' --requires '["0 <= n","writable(data, n)","-2 <= rate <= 3","-100000 <= each(data, 0, n) <= 100000"]' --object-file prices.o

Supported pairs include C and C++ prefix and interval loops and Rust whole-slice `while` and `for i in 0..values.len()` loops. For the Rust range loop, the helper and its inlined copy can use different index registers and instruction counts. Even when two source revisions compile to identical bytes, check the new source before relying on its contract. The compiler must emit both recognized leaf routines. The checker handles an interval layout where the inlined copy swaps the pointer and count registers. Calls left as branches, other register layouts, extra exports and vectorized code can all lead to withheld proof. The result covers the supplied object under the stated ABI and memory assumptions. Linking and deployment remain outside the check.

For a standalone exported C or C++ integer fill, the checker supports prefixes and half-open intervals. For Rust it supports whole mutable i32 slices, prefixes and half-open intervals using a range or while loop. Use a trusted compiler and check the resulting object directly. For example, a C function named `fill` taking `int *values, int start, int stop, int value` can be checked with these commands.

    clang -O1 -fno-vectorize -fno-unroll-loops -c fill.c -o fill.o
    anyproof vc fill.c fill 'values == fill_range(old(values), start, stop, value)' --requires '["0 <= start <= stop","writable(values, stop)"]' --object-file fill.o

Lean checks the complete single-function object, including its exported name, store width, offset, counter and branch instructions. The proof assumes exclusive access to live aligned storage and nonwrapping addresses. Rust slice byte lengths must fit isize. For the four supported rustc 1.85 partial-slice layouts, Lean checks the bounds branches and relocation sites. It proves every reachable instruction precedes the panic handler under the stated input bounds. It makes no claim about invalid calls. Unrecognized objects withhold the proof. Checking an object leaves saved source evidence unchanged.

For supported Python, Rust, Java, C and C++ fills, Lean checks a loop rule that specifies the effect of one write by comparing every index before and after it. The rule requires a valid access. A separate theorem proves that translating this rule to an executable array update preserves exactly the terminating results. The fill proof also establishes termination on its stated input domain. This covers the restricted source forms recognized by the reader. It does not establish the full language specification or runtime behavior.

For a C helper `void translate(int *points, int count, int delta)` that adds `delta` to the first `count` entries, check the compiled update with the same compiler settings.

    clang -O1 -fno-vectorize -fno-unroll-loops -c translate.c -o translate.o
    anyproof vc translate.c translate 'points == add_range(old(points), 0, count, delta)' --requires '["0 <= count","writable(points, count)","fits_add32(points, 0, count, delta)"]' --object-file translate.o

Lean checks the exact Mach-O image and models each recognized load, signed arithmetic instruction and store as one straight-line block. The proof compares final contents with the source contract under exclusive access, valid storage and the stated signed arithmetic bounds. It excludes concurrent observation, linking and hardware faults. Supplying a different object requires a fresh check.

For a Rust helper `pub fn translate(points: &mut [i32], start: usize, stop: usize, delta: i32)` that adds `delta` to the selected interval, use the following commands. The proof checks the actual branch destinations and the relocations associated with the bounds panic handler. Keep the image and theorem private if the panic metadata contains sensitive file paths.

    rustc --crate-type lib -C opt-level=1 -C no-vectorize-loops -C no-vectorize-slp --emit obj translate.rs -o translate.o
    anyproof vc translate.rs translate 'points == add_range(old(points), start, stop, delta)' --requires '["start <= stop <= len(points)","fits_add32(points, start, stop, delta)"]' --object-file translate.o

The prefix form starts at zero and omits `start`. Both `for` and `while` loops can qualify. The proof excludes overflow and out-of-bounds inputs. Compiler versions and optimization flags can change the instruction sequence. An unrecognized image receives no object proof.

For a Rust range fill, run the following from the directory containing fill.rs. The object can embed the source path in panic metadata. Keep it and its proof private.

    rustc --crate-type lib -C opt-level=1 -C no-vectorize-loops -C no-vectorize-slp --emit obj fill.rs -o fill.o
    anyproof vc fill.rs fill 'values == fill_range(old(values), start, stop, value)' --requires '["start <= stop <= len(values)"]' --object-file fill.o

For the standalone sums above, use a trusted compiler on Apple silicon. These examples assume the function is named `total`, with external linkage in C and C++ or `pub` in Rust. Review source before compiling. AnyProof reads the files without loading or running the object.

    clang -O1 -fno-vectorize -fno-unroll-loops -c total.c -o c.o
    anyproof vc total.c total 'result == sum(values, n)' --requires '["0 <= n","readable(values, n)"]' --object-file c.o
    clang++ -O1 -fno-vectorize -fno-unroll-loops -c total.cpp -o cpp.o
    anyproof vc total.cpp total 'result == sum(values, n)' --requires '["0 <= n","readable(values, n)"]' --object-file cpp.o
    rustc --crate-type lib -C opt-level=1 -C no-vectorize-loops -C no-vectorize-slp --emit obj=rs.o total.rs
    anyproof vc total.rs total 'result == sum(values)' --requires '["len(values) <= 4294967295"]' --object-file rs.o

Lean checks the whole single-function Mach-O image against a supported layout, including the symbol, section offsets, relocation and instruction words. The Rust checker distinguishes an iterator that counts remaining bytes from an indexed traversal that counts remaining elements. It checks the exact instructions and section padding of each recognized layout. The machine model sign-extends each 32-bit load and uses 64-bit wrapping operations for the sum, relative byte offsets and remaining count. Lean proves that these calculations agree with the mathematical values throughout the valid input range. The proof covers termination and agreement of the modeled array sum and modeled machine result for every valid input, including empty arrays. It assumes the restricted source and instruction definitions, a stable array with nonwrapping addresses, the input pointer in x0, count in w1 (Rust length in x1), and return value in x0. It does not establish compiler provenance or cover linking, hardware, runtime or the deployed executable.

Other compiler layouts, Rust mangling schemes, debug sections and additional functions can yield `proof_withheld` even for correct code. Check the actual pair again after edits. MCP `certify_contract` accepts `object_file` alongside `path`, `symbol`, `claim` and `requires`. This read-only check returns both hashes and never upgrades a stored source receipt.

### Checking a Java class against its source

For a standalone Java integer fill, use a trusted JDK. The supported layouts accept ordinary javac output, stripped classes (`-g:none`), and debug builds (`-g`) with optional `-parameters`. For example, with a static method named `Fills.fill(int[] a, int val)` that assigns `val` to every element, run these commands in a clean directory.

    javac --release 17 -proc:none Fills.java
    anyproof vc Fills.java Fills.fill 'a == fill_range(old(a), 0, len(a), val)' --requires '["a != null"]' --class-file Fills.class

For supported array fills and arithmetic updates, the class can start with a package declaration such as `package org.cart;`. Lean checks the declared package and class against the internal JVM name, including the constructor’s local receiver type when present. Keep the short method name in the command. For the same method in a public class, use

    javac --release 17 -proc:none -g -parameters -d build src/org/cart/Fills.java
    anyproof vc src/org/cart/Fills.java Fills.fill 'a == fill_range(old(a), 0, len(a), val)' --requires '["a != null"]' --class-file build/org/cart/Fills.class

This grammar accepts one class with no imports. It does not establish which class a running application loads.

The standalone class may also be public and final with an empty private constructor and one ASCII Javadoc comment without backslashes. The fill checker covers whole arrays with a live or cached length, prefixes and half-open intervals. Lean checks the actual class bytes against the recognized instruction sequence and proves equal final array contents under the source bounds and exclusive access. Unsupported layouts withhold the class proof. The result assumes JVM loading, verification and runtime behavior. Rerun after rebuilding the class. This read-only operation leaves saved source evidence unchanged.

For an indexed update, consider a helper `Axis.translate(int[] points, int count, int delta)` that adds `delta` to the first `count` coordinates. To include local variable and parameter names, check the exact class and source together.

    javac --release 17 -proc:none -g -parameters Axis.java
    anyproof vc Axis.java Axis.translate 'points == add_range(old(points), 0, count, delta)' --requires '["points != null","0 <= count <= len(points)","fits_add32(points, 0, count, delta)"]' --class-file Axis.class

A Java class can also contain an array update helper followed by one static wrapper. The wrapper may call the helper directly, guard the call with a nonempty range test or return early on an empty range. Keep the arguments in order. For example, suppose `Prices.apply(int[] data, int n, int rate)` calls `Prices.scale` to multiply the first `n` prices by `rate`.

    javac --release 17 -proc:none -g -parameters Prices.java
    anyproof vc Prices.java Prices.apply 'data == mul_range(old(data), 0, n, rate)' --requires '["data != null","0 <= n <= len(data)","-2 <= rate <= 3","-100000 <= each(data, 0, n) <= 100000"]' --class-file Prices.class

To check the helper as an independent entry point in the same class, use its own parameter names and bounds. A direct call to the helper bypasses any guard in the wrapper.

    anyproof vc Prices.java Prices.scale 'prices == mul_range(old(prices), 0, count, factor)' --requires '["prices != null","0 <= count <= len(prices)","-2 <= factor <= 3","-100000 <= each(prices, 0, count) <= 100000"]' --class-file Prices.class

For the wrapper, the source proof checks the caller requirements, the helper requirements and signed arithmetic safety. The class proof checks the branch, local slots, target class, method name, descriptor, argument order and loop instructions. Both must pass. A class with additional methods or a longer call chain stays outside this compiled check. The proof assumes normal class loading and resolution. It does not establish which bytes are deployed.

For these array writes, Lean validates any supplied source filename, parameter names, local variable types, slots and lifetimes. Line entries must start on instruction boundaries. Their line numbers are diagnostic metadata. The checker reads the executable instructions and the stack map separately. Changing build flags can change the class hash even if the instructions stay the same. Check the new class before relying on it.

The checker follows the two ways javac can keep the write target on the stack. A compound update duplicates the array reference and index. An explicit assignment loads them again. Lean checks the load, signed arithmetic, store, branch targets and exit against the same source contract. The proof assumes valid class loading and verification. The class check is read-only, and a saved source proof alone does not cover a rebuilt class.

For the reviewed `Totals.java` example above, compile into an empty directory with a trusted JDK that supports Java 17. Disable annotation processing. Default line information, full debugging tables and parameter names are supported for this method.

    javac --release 17 -proc:none Totals.java
    anyproof vc Totals.java Totals.total 'result == sum(values)' --requires '["values != null"]' --class-file Totals.class

The second command reads the class file without loading or executing it. For an indexed Java array loop the checker follows the counter in local slot 3, the array read and widening conversion, the addition, and both branch targets. The enhanced loop uses a separate instruction layout. Lean decodes the class file, follows constant pool references and checks the method name, descriptor, instructions, branch offsets, exception tables and stack maps. The reader accepts class versions 52 through 67 (Java 8 through 23) for this restricted layout. Unknown attributes, extra methods and trailing data prevent certification. Debug metadata is bounded and checked structurally. It does not establish a source line mapping. For a stable non-null array, the modeled source and JVM executions both terminate with the mathematical sum. The theorem assumes the restricted source and instruction semantics, class loading and runtime behavior. It does not establish which bytes a deployed service loads.

Both file hashes appear in the result. A changed class or another compiler layout can cause `proof_withheld` even for a correct program. A source-only receipt cannot establish class correspondence. Rerun the command on the actual pair after changes. This read-only check is also available through `certify_contract` with `path`, `class_file`, `symbol`, `claim` and `requires`. It never saves a class claim to the source ledger.

### Rechecking a compiled report after a rebuild

Save the JSON output in the project and repeat the original command with `--replay`. Keep the compiled file argument, claim and ordered requirements explicit.

    anyproof vc Totals.java Totals.total 'result == sum(values)' --requires '["values != null"]' --class-file Totals.class > totals.json
    anyproof vc Totals.java Totals.total 'result == sum(values)' --requires '["values != null"]' --class-file Totals.class --replay totals.json

For an ARM64 object, keep `--object-file` instead. MCP accepts the same report through `certify_contract` with `replay_path` and either `class_file` or `object_file`. Both compact and full reports work. AnyProof reconstructs the proof from current project files without running the compiled code or loading proof text from the report into Lean.

When you check a stored claim or file, AnyProof matches each nested source check to the same saved contract file, including helper requirements. The same safeguard applies to compiled checks, saving proofs and renewing certificates. If the source checker reads a different contract or the file appears, disappears or differs at the final check, AnyProof withholds the result. Let edits finish, review the current requirements, then retry. A saved report is always checked against the current project.

A hash mismatch identifies which input differs. Run a fresh check on the current pair before relying on it. A different checker version can also change the reconstructed proof. Replaying a compiled report leaves stored source contracts untouched and says nothing about which binary a deployed service uses.

### Counted loops with constant, parameter or index updates

For a buffer with two bytes per remaining item, save this as `count.py`.

```python
def count(n: int, used: int):
    total = 0
    for i in range(n - used):
        total += 2
    return total
```

Run `anyproof vc count.py count --requires '["0 <= used <= n <= 100000"]'` to infer the result. Supply `'result == 2 * n - 2 * used'` after the function name to check that requirement independently. Omitting the input condition permits `used > n`. In that case the loop runs zero times, so the unconditional equation can fail.

Lean checks the initial value, exclusive limit, fixed addition or subtraction, and final return. It proves the result by induction over all iterations. Native signed 32-bit loops require safe arithmetic throughout. Python assumes exact integers and the built-in `range`. Lean also decodes the supported CPython 3.11 or 3.12 instruction pattern. Compiler optimizations that change this pattern can prevent certification.

The supported native forms use `for (int i = 0; i < n - used; i++) total += 2;` in C, C++ or a static Java method, or `for _ in 0..(n - used) { total += 2; }` in Rust. Use one function per file, a separate local accumulator, and either a nonnegative literal to add or subtract or an immutable argument to add. Early exits, additional updates and nested loops remain outside this proof rule. Source and bytecode checks use restricted semantics and assume fixed bindings, compiler and runtime behavior.

The counter begins at zero and advances by one. The accumulator can start at a different value. Its result is the initial value plus the fixed addition times the number of iterations, with zero iterations for a nonpositive limit. The four supported literal update spellings are `total += 2`, `total -= 2`, `total = total + 2` and `total = total - 2`. For subtraction the fixed addition is negative. Lean checks that subtracting a literal agrees with adding its negation at every safe step. Reading an array element, counting down, using an inclusive upper bound or using a while loop goes beyond this rule.

For an invoice, the price per item can be an input, including a negative credit. Save this as `billing.py`.

```python
def line_total(quantity: int, price: int) -> int:
    total = 0
    for _ in range(quantity):
        total += price
    return total
```

    anyproof vc billing.py line_total 'result == quantity * price' --requires '["quantity >= 0"]'

Omit the claim and the input rule to infer `result == max((quantity), 0) * price`. A negative quantity runs zero iterations. The same `+=` rule works for immutable signed 32-bit arguments in C, C++, Java and Rust. For example, try `["0 <= quantity <= 1000", "-1000 <= price <= 1000"]` with a corresponding native function. Lean checks the amount bounds and every prefix of the loop. If the bounds are too wide, the checker can withhold a proof even for a safe implementation. Input-dependent subtraction, multiplication inside the update and arbitrary equivalent rewrites of the formula remain outside this rule.

For these closed counted loops, check the following claims separately from the result.

    anyproof vc billing.py line_total 'No side effects' --requires '["quantity >= 0"]'
    anyproof vc billing.py line_total 'No exceptions for valid inputs' --requires '["quantity >= 0"]'

Store the first under `effects` and the second under `raises`. The checker requires a feasible domain, normal termination, unchanged external state and no observable events in the loop model. Local stores to the counter and accumulator are permitted. The model assumes primitive integer operations and, in Python, the built-in range iterator. It excludes resource exhaustion, asynchronous interruption, runtime initialization and instrumentation. An overflow or an unrecognized call prevents certification. A checked behavior claim alone leaves the return value unspecified.

### Counting pairs and checking overflow

In the supported integer loops across Python, Rust, Java, C and C++, the update can use either `total += i` or `total = total + i`. Both spellings also work with an immutable integer argument in place of the index. Lean reads the assignment from the original source, checks that it reads and writes the same local accumulator, and checks the operand against the index or parameter binding. For CPython 3.11 and 3.12 it also checks the addition opcode and load slot. This rule does not cover overloaded addition or arbitrary expressions in the loop body.

For each new item at position `i`, there are `i` earlier items. AnyProof checks the update `total += i` by induction over the running total. Save this as `Pairs.java`.

```java
class Pairs {
    public static int pairCount(int n) {
        int count = 0;
        for (int i = 0; i < n; i++) {
            count += i;
        }
        return count;
    }
}
```

    anyproof vc Pairs.java Pairs.pairCount '2 * result == n * (n - 1)' --requires '["0 <= n <= 65536"]'
    anyproof vc Pairs.java Pairs.pairCount --requires '["0 <= n <= 65537"]'

To check the compiled method as well, run these commands on the same file.

    javac -proc:none --release 17 Pairs.java
    anyproof vc Pairs.java Pairs.pairCount '2 * result == n * (n - 1)' --requires '["0 <= n <= 65536"]' --class-file Pairs.class

Lean follows the JVM branch targets, signed 32-bit addition, increment and return for this single-argument loop. The compiled theorem binds the exact claim and ordered input rules. For each valid input it proves termination and that a result is reachable in the source model if and only if the JVM model returns it. The checker reads the class without executing it. It assumes successful loading and verification, a conforming runtime and no instrumentation or external interruption. The check is read-only. A different instruction layout may be unsupported even for equivalent source.

The first check uses mathematical integers in the contract. It proves that the loop finishes with exactly half the product and checks every signed 32-bit addition. The second finds an overflowing input. At 65,537 items the sum is 2,147,516,416. Lean checks the witness against the source and rules and rules out a successful execution under checked signed arithmetic. Java itself wraps to −2,147,450,880. A counterexample does not become a saved success.

The same index rule applies to the counted loops above in Python, Rust, C++ and C. Python also checks the CPython load of the actual loop index. A negative limit means zero iterations. Omit the claim to infer the formula including this case and any initial offset. A zero start and a nonnegative parameter limit support the doubled equality above. Native contracts also accept `result == n * (n - 1) / 2` as exact mathematical division. In Python use `//` to avoid float semantics. An independent limit bound can be conservative when the starting value and limit are correlated.

A recognized unsupported shape returns `proof_withheld` with category `unsupported_loop` on a direct check. This leaves the claim unresolved. A wrong result or unsafe arithmetic in a supported loop can instead produce a model witness. Check such an input against actual execution. Keep tests, model findings and proofs separate. A proof of arithmetic bounds alone says nothing about array capacity, authorization or confidentiality.

### Guarded returns

A standalone function can make one comparison and return one of two arithmetic expressions. For example, save this in `delay.py`.

```python
def delay(n: int):
    if n < 0:
        return 0
    return n
```

Run `anyproof vc delay.py delay`. The proposed equation is `result == (0 if n < 0 else n)`. AnyProof also checks `0 <= result` separately. A function that always returned zero would satisfy the bound and violate the equation for every positive input.

All five languages use the same contract notation. Put the conditional inside parentheses and use one comparison. For example, the remaining time for a reminder can be specified as `result == (0 if now >= deadline else deadline - now)`. The checker reads this text independently of the source. The comparison in the code can use a different order or split at a different point if both formulas agree for every admitted input.

Review a proposed equation against the intended behavior before saving it. When the implementation changes, recheck that same equation. Inferring a fresh equation from a broken implementation can accurately describe the bug.

Use exactly this four-line layout in Python. In C, C++ and Java use `if (condition) return a; return b;` inside the supported declaration. Braces around the first return are optional. In Rust use `if condition { a } else { b }`. Keep the function within 4,096 ASCII bytes. Nested conditions, calls and local declarations within this form are unsupported.

Lean reads the comparison and both returns from the source. It checks each return under the condition that selects it. In fixed-width code both operands of the comparison must be safe. Only the selected return needs to fit for a given input. Python also requires a separate bytecode check. These proofs assume the documented integer semantics, bindings, compiler and runtime.

### Local variables in native functions

The standalone checker accepts up to eight fresh integer declarations followed by a return. Use `int` in C, C++ and Java. Rust accepts immutable `let` bindings with an optional `i32` annotation and either a final expression or an explicit return. For example, save this function in `count.c`.

```c
int count(int n, int used) {
    int remaining = n - used;
    int bytes = 2 * remaining;
    return bytes;
}
```

    anyproof vc count.c count '0 <= result <= 2 * n' --requires '["0 <= used <= n <= 100000"]'

Lean reads the declarations in order from the original source. The theorem `nativeLocalBound` checks the bound and `nativeLocalContract` checks an equality. Both require every initializer to stay in range, even if the returned value does not use it. An unused `int extra = n + 1;` can overflow at the maximum signed integer. Reassignment, shadowing, calls, branches and loops remain outside this native fragment.

Lean defines the expression semantics in `ap/Affine.lean`. The theorem `translationCorrect` proves that lowering any such expression to coefficients preserves its value. Z3 proposes a coefficient vector. The generated Lean module independently checks both expressions against that vector by reduction, proves the domain inhabited, and checks intermediate ranges for native inputs. `boundContract` binds the conclusion to separately rendered arithmetic. The certificate is a common affine form with a Lean proof, not a Z3 proof trace. Native source extraction uses Tree-sitter and a second restricted parse. Python also requires the existing instruction checks. The original language parsers, extraction and correspondence of formal semantics with compilation and execution remain trusted. Only the modeled contract is kernel checked. No end-to-end verification is claimed.

## Learning from Python examples

A test such as `assert elapsed_seconds(1, 30) == 90` gives AnyProof an example of intended behavior. It reads direct integer assertions in matching `test_*.py` modules and examples in function docstrings. No project code runs in this step.

AnyProof also reads direct `self.assertEqual(byte_count(7), 3584)` examples in simple `unittest.TestCase` classes. It recognizes aliases for `unittest` and `TestCase`, a single initial assignment, and either argument order. Keep the method undecorated and use two arguments. Methods with setup hooks, customized assertions or unsupported control flow remain unchecked. Static matches do not mean a test ran. A conflicting example blocks certification until the discrepancy is resolved.

For a typed function of one to three integers, AnyProof looks for a unique rule of the form `result == minutes * 60 + seconds`. It needs at least two more distinct input combinations than parameters. It checks the suggested rule for every modeled integer input allowed by the declared requirements before presenting it for review. This supports simple arithmetic returns, conditional expressions and literal constants under static bindings.

The caller can also pass values to a helper in the same module or through a named import. For example, a function that converts signed minutes and then adds seconds can learn its return rule from examples even when the conversion lives in another file. AnyProof rechecks the helper body and its declared input requirements. Examples never add a restriction on the caller to make the proof work. If a sample disagrees with the model, review the reported input, expected value and modeled result.

Run `anyproof status tests/test_metrics.py` to compare individual Python assertions against the current integer model. The report identifies the assertion line and table row, expected integer and modeled value. It supports direct calls, a single local result binding and simple pytest parameter tables in matching test modules. The report is rebuilt on demand and does not run test code. A mismatch needs investigation. Matching values leave separate claims about side effects, exceptions and test execution open. Tests with setup statements or unsupported expressions can remain unchecked.

Exact type checks such as `type(actual) is int` and `type(actual) is bool` are separate from value equality. Python considers `True == 1` true even though their types differ. For concrete integer arguments, AnyProof reads a supported scalar return expression or replays an unrestricted composed integer certificate. It never infers a result type from the return annotation alone. Shadowed built-ins, invalid argument bindings, unsupported operations and unsupported input restrictions can leave an exact type check open. A requirement written as `type(count) is int` is supported for literal integer inputs when `count` is a declared parameter. Results apply to those inputs under static bindings. A later assertion may match independently even if an earlier failure would stop a real test run.

AnyProof records the paths and content hashes of eligible Python example files alongside the source contract. Adding, editing or removing one flags the source for review even after switching sessions. A concurrent change detected during analysis discards that result. Refresh the source contract and compare the new examples against the intended behavior. A proof of an arithmetic formula alone cannot establish that it still matches changed expectations.

For supported Python functions, the static docstring comparison reports how many examples match the integer model, disagree or remain unchecked. It never runs the transcript or imports the project. A match is evidence about a value under model assumptions. Only a native doctest run can establish whether the transcript passes in Python. AnyProof considers up to 40 examples per function. It skips noncanonical output such as +8 or 2 ** 3, directives, invalid calls and examples outside known input requirements. Setup statements can change later bindings, so subsequent examples remain unchecked.

An inferred rule still needs an intent review. Removing its examples makes an unconfirmed rule stale. A confirmed rule stays in force and later changes can refute it. For supported arithmetic calls, independent replay can check a formula over all exact integers or check every input of a finite domain. Other compositions can still receive model proofs.

Examples may use positional-only parameters, reordered keyword arguments and keyword-only parameters. AnyProof fills omitted integer defaults before matching inputs. For example, if the signature is `adjust(value: int, /, *, delta: int = -2)`, then `adjust(3)` and `adjust(3, delta=-2)` supply the same input. Vary each parameter to distinguish possible formulas. Unpacking, repeated keywords and invalid calls do not supply examples. The independent checker reconstructs the signature from source without importing the function.

For pytest, a single `@pytest.mark.parametrize` table can supply up to 80 literal integer rows. The checker matches columns by name, so the order of the test function arguments can differ from the table. It accepts simple row IDs and reports the row number and file line for a conflicting value. It skips tables that rely on indirect fixtures, computed values, stacked decorators or per-row marks.

A test can also assign the call to a fresh local variable and compare that variable with the expected value. Either order of equality works. The checker skips reassignment, transformed results and conditional paths. A separate type assertion still needs its own evidence.

AnyProof also checks literal pytest inputs against an imported function’s declared integer requirements. For example, a clock function may return 600 for both 9:60 and 10:00. The first case can pass its arithmetic assertion and still violate `0 <= minute < 60`. Review identifies the row and bound arguments. A successful input check covers only the table rows under static bindings. It leaves the assertions and actual runtime behavior to separate checks.

For a single integer return expression, AnyProof can also verify narrowly worded claims such as `No mutation or I/O` and `No exceptions for integer inputs`. These checks require total integer operations and static bindings. They exclude resource exhaustion, imports and interrupts.

A disagreement points to the example and shows what the model returns. Check both the expectation and the implementation. A test edit can trigger a new review even when the source file did not change. Run the native tests separately to check runtime behavior. Dynamic fixtures, complex control flow and imports that rebind the tested function are outside this check.

### Recording a reviewed pytest run

Activate the project's Python environment and review the tests, imports, plugins and configuration first. This command executes project code with your permissions.

    anyproof native pytest tests/test_example.py
    anyproof status tests/test_example.py

Status and verification_work read the last local run without executing tests. Passing cases never discharge a prose requirement. Skipped cases, missing reports and timeouts cannot earn a pass. AnyProof checks local Python files and common configuration before and after the run and marks changed inputs stale. Large or linked trees can prevent recording. The cache is local history, not a signed attestation. It assumes a trusted runner and does not track installed dependencies, ignored directories, external data, environment changes or temporary edits reverted during execution. Rerun after any such changes.


## Batch counts and pagination

For small, typed Python helpers such as `chunk_count(total, size)` and `page_count(total, page_size)`, AnyProof checks two inferred rules. A partial last batch counts, and invalid inputs must reach a ValueError branch. For valid inputs it checks that the returned number of batches has enough capacity and one fewer batch would be too small. Zero items require zero batches.

Use `anyproof status FILE` to inspect the rules. Confirm the invalid-input policy only if it matches your application. When the contract requires `total >= 0` and `size > 0`, the checker excludes invalid inputs. It retires only an unconfirmed, automatically generated guard suggestion. Explicit and previously confirmed rules remain for review. A single return of `(total + size - 1) // size` with these two bounds also supports independent arithmetic replay. The checker supports integer guards and exact integer arithmetic. It excludes exception message evaluation, floating point arithmetic, allocation costs and iterable behavior. Test those independently.

## Unattended MCP sessions

When `plan_verification` returns `requires_execution=false`, the static check is complete. Read the status and the evidence in `inferred_results`. A refutation includes an example of the mismatch. The result covers the stated claim under the reported assumptions. It leaves the contract and the developer’s intent unchanged.

For example, a three-argument time conversion can be checked with `result == arg0 * 1440 + arg1 * 60 + arg2`. You can also use the parameter names throughout the formula. Keep positional and named arguments separate. No additional execution permission is needed for this static path.

For headless sessions, you can opt in to ten local MCP tools after installing AnyProof. From the installation directory, run the following command.

    sh ap.sh setup --allow-local-checks

This grants the tools listed below access in configured clients across projects, including permission to write local contracts and check files. Use it only with a trusted local installation. It saves a backup beside each changed settings file. It leaves existing conflicting per-tool choices intact and reports the conflict. Codex approval setup requires Python 3.11 or newer. Restart your clients after setup. To revoke access, remove the AnyProof tool entries in client settings. Backups may contain private configuration, so keep them local.

For a typed Python `clamp_index` or `clip_index` that directly calls a local clamp helper, AnyProof can infer four properties for nonempty sequences. For explicit imports from a local module, the checker can derive the condition for a normal return from the helper’s range guard without importing the module or writing a helper contract. Existing explicit requirements take priority. It checks that the index stays in range, valid indices stay unchanged, and each end clips to the nearest valid index. Review the inferred intent. Specify the empty sequence policy separately. A rule that accepts any return value under the stated assumptions needs review.

When two Python modules define the same function, AnyProof gives their generated checks separate names. It preserves pinned checks and local edits. If generation history is unavailable and the existing files differ, review both files and move them aside before regenerating. Keep pinned baselines intact.

The work queue can mark a generated search as covered by current proofs. This means the proof covers its clauses and the search did not run. Independent tests, changed checks and previous failures still need review. If a failed check disappears, restore the recipe and review it before rerunning.

A check linked to clause IDs records the function signature, input requirements, declared exceptions and the exact clauses selected. A code edit can be retested. If the contract changes or an older check lacks this record, AnyProof stops before execution. Review the contract and regenerate the Python check with `contract_check` or create a new reviewed native check under a new name. Keep existing pinned checks intact.

If a client blocks an MCP call, review the individual tool and local server path in that client. The tools `use_contract`, `contract_status`, `verification_work` and `plan_verification` inspect evidence or propose checks. The read-only tools `installed_tools` and `discover_verifiers` report local tool availability, file locations and project verification metadata. The tools `contract`, `specify_contract`, `contract_check` and `create_check` can write local verification artifacts. Generating a test does not run it. Keep separate approval for command execution, project recipes and changes to baselines. Restart the client after editing its settings.

## Protect behavior across a team

    anyproof rules
    anyproof rules show increment
    anyproof protect counter.py increment increment
    anyproof verify
    anyproof verify --run
    anyproof ci init

The arguments to protect are the relative file, exported function and rule ID. It copies all test cases into .anyproof/team.json. Commit that file and both generated .github files. Review changes to them like code. Other developers can run anyproof verify --run from a checkout with the required runtimes. Store .anyproof/contracts and .anyproof/CONTRACTS.md in Git when the team wants shared claim history. The team manifest contains expected behavior, not executable commands.

The default verify command lists checks. Only use --run for trusted source. Tests execute the actual module with local user permissions. They are not sandboxed. Use small, self-contained functions with JSON inputs and outputs, no incidental printing, no external services, and no project-specific build step.

- Python uses the installation interpreter. Ruby expects top-level methods.
- JavaScript and TypeScript use named exports and Node.js. Use Node 24 or newer for erasable TypeScript. This executes cases without type checking. Run your project type checker separately.
- The included cases cover increment, shipping, clamp and unique. Tests sample behavior. They do not establish universal correctness.

## Pull requests

The generated GitHub Actions workflow runs portable team cases from the base commit against the proposed merge. It writes a job summary and fails on mismatches, missing sources and runtime errors. The first installation needs to land on the base branch before the check can pass. The workflow does not run the entire local proof engine or all project tests. New rules become the baseline after merge. Use the CLI to exercise them before merging.

Use GitHub-hosted disposable runners only. The workflow uses pull_request, read-only contents and checkouts without saved credentials. It executes proposed code. Do not add deployment secrets, use pull_request_target or treat this as a security boundary. Require review of changes to tests, workflows and the checker. Configure required checks in your repository if desired.

## Require independent source evidence

Use `anyproof certify` for a decision about one exact stored output clause. Supply the requirement you reviewed and all input assumptions in contract order. Use `[]` for an unrestricted claim.

    anyproof certify boltons/chunk_count.py chunk_count 'result >= 0' --requires '["total >= 0", "size > 0"]'

The MCP equivalent is `certify_contract`. Only `kernel_checked` gives exit code 0 for an exact claim. After independent source replay the checker also requires Lean to check a theorem generated directly from the supported Python return expression and exact claim. The output includes the theorem, axioms and trusted boundary. Missing evidence, unsupported languages, stale source, changed assumptions, failed replay and solver-only results withhold success. The check reads local evidence without executing project code or regenerating a certificate. It covers this property under the reported assumptions. Review inferred intent separately. It does not establish that the checker, parser, runtime or entire application is correct.

### Save a checked contract

Ordinary certification is read-only. To keep evidence for one explicit, standalone integer equality or bound, add `--save` to the exact stored claim. For example, after recording the input rules and output claim for this scheduling function, run

    anyproof certify boltons/next_tick.cpp next_tick 'result == 3600 * hour + 60 * minute + 60' --requires '["0 <= hour < 24","0 <= minute < 60"]' --save

An MCP client can call `save_contract_proof(path, symbol, claim, requires)`. Look for both `kernel_checked` and `saved: true`. This works for supported standalone functions in Python, Rust, Java, C++ and C. Confirm inferred intent first. Existing checks from other tools are retained and conditional proofs are ineligible.

AnyProof stores the certificate inputs and theorem checksum in the contract. A new process reconstructs the theorem from current code and checks it with Lean. The first lookup can take several seconds per proof. Identical successful checks are cached within that process. Changed sources or rules, a damaged certificate or an unavailable checker leave the evidence stale. Refresh the contract and recheck it before relying on the result. No baseline changes. The proof covers the stated inputs and formal language fragment, with compiler and runtime assumptions still in effect.

### Check a whole file

Run `anyproof certify FILE` or call `certify_contract(path)` after refreshing a Python contract to check stored claims together. This read-only summary lists input assumptions, inferred intent, theorem hashes and gaps. It starts at most four claim checks and stops starting new checks after 24 seconds. Use the exact form above for remaining claims or full theorems. Missing output claims, effects, exceptions and skipped checks prevent a zero exit code. Even `all_claims_checked` covers only the listed properties. Inferred rules still require human review against intended behavior.

When a stored equality fails, look for `counterexample` in the certification result. It lists the inputs, expected value and actual value. The claim stays `proof_withheld` and the CLI exits with code 2. A separate `counterexample_check` of `source_replayed` means the checker reconstructed that failure from the current source. For eligible local integer functions, `kernel_checked` in this field means Lean checked this one violation in both instruction models. It checks the preconditions at the given input, the actual return, rejection of that return by the claim and acceptance of the expected value. The full theorem is in `counterexample_proof` on an exact claim request. File summaries omit theorem text. If the rule was inferred, compare it with the intended behavior before editing the implementation. One failing input cannot identify whether the rule or the code needs changing.

A test can disagree with the implementation even when the stored contract is correct. AnyProof reports a counterexample from a conflicting test only if the input satisfies the stored requirements and the exact stored equality independently predicts the same expected value as the test. Check `example_origin` for the supporting test or doctest. If only the test disagrees, the conflict still blocks certification but does not refute the contract.

A failing literal example can prevent inference before a general rule exists. In that case, file certification tries to reconstruct an in-scope failure from the current doctest or test assertion. The reported equality concerns only that input. The example stays separate from any general contract. Changed example files require a fresh contract review before certification.

The Python instruction checker currently accepts functions with one to three exact integer parameters, simple local assignments, supported early returns and a final return. For supported local and imported calls, Lean checks each compiled helper invocation against its recorded input requirements. This assumes fixed module bindings and exact built-in integers. A successful caller proof covers the stated caller property and those input checks. Separate helper postconditions need their own evidence. It handles eligible integer equalities, conditional expressions, restricted input comparisons with a feasibility witness and selected ceiling-division claims. General loops, side effects, recursion, dynamic dispatch and dynamic imports remain outside this gate. A standalone certificate may still be replayed for narrower evidence. Before Lean runs, a separate check recompiles the original source and predicates and compares the ordered instruction streams, integer constants, argument positions, predicate name lookups, helper slots, parameter declarations and final theorem arguments against the generated theorem. This detects consistent substitutions in the emitted model. A standalone Lean file alone cannot authenticate its source or contracts. Lean checks the mathematical statement. The strict checker also compiles the source and contract expressions without running them. It reads the CPython instructions and builds a stack program in Lean. Lean checks the return expression, input predicates and output claim separately against those programs. Its final theorem relates the stack programs directly. Missing obligations, unsupported instructions or disagreements with the expression translator prevent certification. The CPython compiler and disassembler, instruction mapping, stack semantics, Lean kernel, standard library and local runtime remain trusted. No guarantee extends to application intent or the deployed executable.

For cross-file Python proofs, AnyProof checks each parent package of the caller and imported helpers without importing project code. Namespace packages and small UTF-8 initializers containing only a docstring, comments, `pass` and literal metadata such as `__version__` or `__all__` are supported. Executable setup, linked initializers, competing native or bytecode packages and conflicting active caches withhold certification. Inspect the named initializer before relying on a contract. These checks still assume a stable filesystem, ordinary CPython import resolution and fixed bindings at runtime.

Direct imports such as `from units import offset as start` can participate in caller proofs. Use one named import per statement. Package-relative imports such as `from .units import offset` or `from ..units import offset` use the calling file’s directory and the compiled import level. The project root is the assumed import root. A competing local package, extension module or shadowed parent can prevent certification. Each called helper needs a current contract. Integer helpers may call local functions and named imports in turn. For example, a reminder can call a scheduling function that calls a time conversion in a third file. AnyProof checks the requirements at each reached call. Keep intermediate modules limited to static imports and definitions. Use distinct aliases when different modules use the same name for different targets. AnyProof reads each original file separately and compares the compiled import, alias and function stores with the declarations. It checks the file hashes and helper requirements again after Lean returns. The result lists `source_files` and `import_bindings`. For linked Python modules, AnyProof also checks the local unoptimized `__pycache__` entry for the checker’s CPython version. Under the default source loader policy, a cache Python could use must match fresh compilation byte for byte. The checker never deserializes cached code. A different build path or serialization can require a clean rebuild even for equivalent code. Use a trusted Python environment to regenerate the affected cache, then retry. Alternate cache prefixes, optimized interpreters, custom loaders and previously imported modules remain outside this check.

The proof assumes these exact static bindings. It does not execute or verify package initialization, runtime search paths, module replacement or monkey patching. Imports above the package root, wildcard imports, imports without a module name cyclic imports and unused imports in intermediate modules are outside this check. The checker accepts up to eight source files and 24 linked names. A chain of three or more files gets up to 60 seconds in Lean. The instruction proof alone leaves source correspondence and end-to-end verification unestablished.

For a chain of small root-level Python modules, look for `source_link=kernel_checked` and `anyproof-lean-forward-route-v1` in the source proof. Lean reads each original file. A wrapper such as `def quote(n: int): return order(n)` may use a named import or alias. Each wrapper must pass the same one to three integer parameters in order, with matching names down to the final caller. That caller can transform arguments before calling an arithmetic helper. Lean checks that every wrapper's declared inputs follow from the initial requirements. Inspect `forwarding` for the intermediate contracts. A different argument order or additional operations in a wrapper fall outside this source rule. The compiled instruction check may still apply. The source proof assumes fixed imports and exact integer operations, and excludes module initialization and runtime replacement.

If a self-contained leaf helper lives in a module with unrelated setup code, add `--definitions-only` to a single stored Python claim with `anyproof certify`, or set `definitions_only=true` in MCP `certify_contract`. This checks the selected definitions without importing the module. It assumes the exact functions are bound at runtime. Setup might fail or replace those functions. The caller still needs static imports, and all helper input requirements still apply. A successful conditional proof returns `conditional_kernel_checked` and CLI exit code 4. It leaves the saved contract unchanged. Keep exit code 0 as the success requirement for ordinary certification.

The Lean theorem `decodedReturn` states the contract over programs decoded directly from freshly compiled instructions. It includes a second construction of helper guards from the replayed requirements. Lean checks whether the return proof also applies to these programs. For restricted inputs, `decodedDomain` checks that the decoded conditions admit an input. An altered translator that keeps a predicate in the proof but bypasses it at the call can therefore fail certification. Both models share the CPython compiler, Lean instruction semantics and recorded requirements. This check does not establish their fidelity to the deployed runtime.

For a certified call with a helper requirement such as `0 <= index < 128`, inspect `helper_guard_proofs`. Each entry names the helper, its ordered parameters, the original requirement and a theorem such as `guardAgreement0`. Lean reads the comparison bytes separately and proves that execution of the guard instructions returns 1 exactly when the comparison holds. This checks the entire guard domain, including values the caller never supplies. For example, silently accepting index 128 instead of stopping at 127 invalidates that theorem.

Use separate input rules for separate comparisons. The reader supports integer comparisons and chains of up to four comparison operators, up to three helper arguments, and the supported arithmetic grammar. Unsupported guard forms withhold this proof. The selection of the helper contract and its parameter names, as well as the interpreter assumptions, still need review.

Source replay accepts UTF-8 files with or without a byte order mark and ASCII files with an ASCII declaration. For supported encodings, the checker compares the syntax parsed from the original bytes with the syntax parsed from decoded text. It then compares serialized code objects from direct compilation and recompilation of the checked tree, including nested functions, constants and location tables. No project module is imported or executed. Any difference withholds certification. The `compilation_check` field describes this check. Both compilations use the same interpreter, so they can share a compiler defect. The comparison does not prove the compiler correct.

The final theorem `physicalReturn` states the claim using a second Lean evaluator that reads code units by program counter. It uses its own operand order, jump logic and call stack checks. For each concrete function, Lean checks that this evaluation agrees with the decoded stack program for every integer argument, including inputs outside the preconditions. It checks the predicates separately for every argument and candidate result. When there are preconditions, `physicalDomain` also requires a satisfying input. Agreement concerns the two mathematical evaluations. Both receive the same extracted words, operand tables and helper bindings. A common error in these inputs or in the interpretation of CPython can still go undetected. The result remains conditional on the reported assumptions.

Instruction checking currently requires CPython 3.11 or 3.12. The checker compares the disassembly with the physical two-byte instruction stream, excluding cache slots. For integer addition, subtraction, multiplication and floor division with a positive divisor, Lean checks that the chosen operation has the stack effect specified by the numeric BINARY_OP argument for every stack and continuation. The specification uses the [CPython opcode table](https://github.com/python/cpython/blob/v3.12.2/Include/opcode.h) and [operand order](https://docs.python.org/3.12/library/dis.html#opcode-BINARY_OP). For direct comparison and forward conditional jump pairs, Lean checks the comparison tag and jump direction for all stacks and both possible continuations. Each pair also carries a proof of its local fall-through and jump offsets in bytes. Lean also decodes direct blocks from physical two-byte code units and follows the jumps itself. It requires structural equality of the full decoded program with the translated program, including both branch bodies. Fresh integer locals can precede conditional returns. A local can also hold an integer conditional expression and be returned directly or through a fresh alias. The checker validates both arms, including those in unused assignments. It can infer a threshold rule when examples cover both sides of the transition. The solver evaluates assignments in order, the standalone checker expands affine expressions, and Lean decodes each store and load by its slot number. Reassignment and reading a local before it is assigned are unsupported. Lean tracks the numeric helper slot and argument count for direct calls with one to three positional arguments, including nested calls. It checks stack order and propagates missing results. A caller can assign a helper result to a local and branch on that value. Give examples on both sides of the threshold and declare the real input conditions. AnyProof can replay a complete bounded range of up to 4,096 combinations. For eligible direct calls with declared input requirements, it can also infer conditional outputs without an upper bound. For example, a quota function can require only nonnegative capacity and usage. The inferred output remains a model result until certification. Lean checks the return value and helper requirements for every permitted integer input. These results report the domain and helper conditions without an invented execution count. Direct helper calls can appear in either arm of an integer conditional expression or in a guarded early return. The condition must be a supported comparison without a call. Only input values that reach a call must meet the helper requirements. For example, in `offset(n - 1) if n > 0 else 0`, the helper never receives −1 at n = 0. The independent checker counts calls along the selected paths. For a helper recorded with zero calls, Lean must establish that the caller still returns its specified value with that helper forced to fail. The specifications’ fidelity to the running interpreter, extraction of the instruction stream, binding of names to helper definitions, operand tables and selection of helper requirements remain trusted. Extended operands and other Python versions withhold certification.

Install a trusted Lean 4.24.0 distribution for your platform under the installation interpreter’s virtual environment as anyproof-lean, with bin/lean inside it. The compiler is separate from the ZIP. The strict check refuses to run if missing. It ignores project Lean files and PATH overrides.

Client migration. Public solver verdicts now use `model_proved`. The `auto` and `prove` commands return 4 for a successful model result. Use `certify` for a source certificate decision. A clean status, green regression check or successful command execution alone cannot serve as a formal source claim. Internal solver records and existing baselines retain their original format.

## How to read a proof

A proof applies to the stated property in the model that AnyProof built. A translation error can invalidate a claim about the original program, even when the solver is correct. For standalone Python integer expressions the checker constructs a second encoding from the parsed expression and asks Z3 whether the two can differ for any input. A mismatch or inconclusive comparison prevents a proof. Unsupported Python source encodings are declined. Save source as UTF-8 and recheck it.

The two encodings share the Python parser, model assumptions and solver. A narrower subset also supports a separate proof that can be checked without the solver. Contract and status results distinguish four facts.

| Field | What it means |
| --- | --- |
| Model proved | The checker established the formula under its model assumptions. |
| Translation validated | For a supported integer equality, the modeled expression agrees with a separate normalization of the source. |
| Certificate checked | A separate checker confirmed the exact claim by arithmetic normalization or exhaustive source evaluation without Z3. |
| End-to-end not established | No evidence here establishes the correctness of the entire program, its dependencies or its deployment. |

### Understanding a failed call

If `send(n)` calls `accept(n - 1)` and `accept` requires a positive argument, the diagnostic can show that this call needs `n >= 2`. Check whether smaller inputs should return early, use another branch or be reported as invalid. The original failure stays open. AnyProof never adds the proposed condition to the caller's contract.

The `guard_hint` field uses the outer caller's parameter names. It applies only to the reported call path. The solver checks that the rendered condition matches the helper requirements in that integer model and that some input on the path satisfies it. A null condition means no such input exists. An absent hint means no suggestion is available. A hint is advice and carries no Lean proof.

### Replaying an arithmetic formula across files

For a straight-line chain of typed integer functions, AnyProof can check an equality for all exact integer inputs. It records the two operands of the solver equality with parameters identified by position. A separate checker follows assignments and named calls in the source and reduces each expression to coefficients and a constant. Both recorded operands, the source output and the expected formula must agree. A mismatch withdraws the proof.

For example, if a helper multiplies minutes by 60 and the caller adds seconds, the expected coefficients are 60 and 1 with a constant of 0. Supply the expected claim yourself and use an independently trusted copy of the checker. The empty list means the caller has no input restrictions.

    anyproof contract boltons/adjustments.py > adjustments.json
    python3 -I -S /trusted/AnyProof/ap/finite_certificate.py . boltons/adjustments.py adjusted_seconds '[]' 'result == minutes * 60 + seconds' adjustments.json

The checker reads current source files and helper declarations from the project. This mode supports positional and keyword calls, signed integer defaults, local assignments, signed constants, addition, subtraction and multiplication by a constant. It declines branches and declared input restrictions. The certificate covers the recorded equality under static bindings and exact built-in integer arithmetic. It cannot authenticate the original solver session, establish business intent, or verify Python module initialization, side effects or deployment behavior.

### Checking whether two helpers preserve a total

A caller that returns the sum of the first chunk size and the remaining item count can recover the original count. AnyProof can infer this identity even without caller examples. Review the suggested rule against your intent before confirming it.

This check covers a single addition of two directly imported Python helpers from separate files. Both helpers take the same two named integer parameters in the same order as the caller. Forward the inputs unchanged, including any keyword-only arguments. You can save the inputs, helper results and final sum in local variables. Each variable must be assigned once before use. The checker traces aliases and accepts either order of addition. A previously established rule that fails because one result was counted twice identifies the repeated and omitted helpers. Declare the helper requirements on the caller using the same expressions. The checker verifies each binding and reconstructs both conditional returns, including supported min and max calls. It compares their sum across all differences between the inputs and all common shifts. The result assumes static bindings, standard built-ins and successful imports.

For independent replay use trusted copies of finite_certificate.py and affine_certificate.py in the same directory. Supply your own reviewed requirements in contract order.

    anyproof contract boltons/total.py > total.json
    python3 -I -S /trusted/AnyProof/ap/finite_certificate.py . boltons/total.py total '["count >= 0", "size > 0"]' 'result == count' total.json

A changed source file or helper requirement invalidates the saved replay. A confirmed rule remains available to check against the new implementation.

### Checking a failed helper call

A boundary marked `source_checked` records one input for which the source checker reached the reported helper with the reported arguments and found a violated input requirement. This replay uses the supported integer subset and fixed bindings. It neither executes project code nor proves anything about other inputs. The suggested guard remains model advice. A result marked `model_only` could not be independently replayed.

For a single failed call, use the saved contract file or save the boundary's `call_witness` object alone. With the two trusted checker files installed together, run the following from the project root.

    python3 -I -S /trusted/AnyProof/ap/finite_certificate.py --call . boltons/page_offset.py page_start '["page >= 0"]' witness.json

Replay checks the caller's requirements, the actual branch, helper argument binding and the first failing requirement. Changes to the source files, the recorded arguments or reached helper requirements invalidate the old witness. A mismatch with the model withholds the counterexample for review.

### Replaying a cross-file failure

When a supported Python integer caller violates its output rule, AnyProof rechecks the reported input from the current source. It follows assignments, aliases, early returns and reached helper calls without importing the project. The witness records each reached helper’s arguments, output and input requirements. If the checker cannot reproduce the failure, the result requires review. Call-boundary diagnostics are separate from these output witnesses.

For a total that counts one helper twice, save the plan and use the witness mode of the trusted checker. Supply the exact reviewed requirements and named output rule.

    anyproof plan boltons/total.py total --claim 'result == count' > failure.json
    python3 -I -S /trusted/AnyProof/ap/finite_certificate.py --witness . boltons/total.py total '["count >= 0", "size > 0"]' 'result == count' failure.json

This establishes a disagreement at one input under the static integer assumptions. It does not decide whether the code or the requirement should change.

### Checking every input of a composed function

For a Python caller with one explicit integer interval per parameter, AnyProof tries a separate check of each supported output claim. For example, `0 <= hour < 24` and `0 <= minute < 60` give 1,440 inputs. The checker reads the source of each named function, follows its local assignments and early returns, and checks the output on every allowed input. It does not import project modules. A disagreement withdraws the composed proof. Unsupported code can still have a solver result without this additional evidence.

The `source_cases` field counts inputs checked for that output. For each reachable helper call the checker independently reads the callee's declared requirements from the project contracts and checks them on the actual arguments. The `source_calls` field counts invocations with at least one requirement. A branch that skips a call contributes zero to that count. The certificate records each helper's exact requirements and invocation count. A changed requirement invalidates replay even if the output is unchanged.

Keep the reviewed helper contracts in the project's `.anyproof/contracts` directory for standalone replay. An older output-only certificate has no `source_calls` field and establishes only the output. Both formats assume static bindings and exact built-in integer arithmetic. Neither establishes translation equivalence, effects or the intended business rule. The trusted components include this checker, the Python parser, integer arithmetic, standard library and runtime.

To replay from the project root, supply the expected inputs and claim from a trusted specification. For example, a countdown that starts at the next minute can be checked with the following commands.

    anyproof contract boltons/countdown.py > countdown.json
    python3 -I -S /trusted/AnyProof/ap/finite_certificate.py . boltons/countdown.py seconds_left '["0 <= hour < 24","0 <= minute < 60"]' 'result == 86340 - 3600 * hour - 60 * minute' countdown.json

This subset supports one to four parameters, up to 4,096 combinations, up to eight Python files and eight active function frames. It supports positional and keyword calls with explicit named bindings and signed integer defaults. It also limits expression work and integer sizes. The checker rejects partial coverage, changed source bytes and mismatched requirements.

### Learning a rule from examples inside the allowed range

For a function that computes free slots, record the input rules `0 <= used <= size` and `size > 0`. Suppose the tests expect 3, 5, 0 and 3 free slots at `(0, 3)`, `(0, 5)`, `(2, 2)` and `(3, 6)`. AnyProof can infer that the result equals size minus used even if an overfilled chunk returns zero. Use `anyproof plan boltons/chunk_space.py chunk_space` without supplying the answer.

The formula must fit the allowed examples and pass independent proof replay across the full declared range for this restricted inference. AnyProof never invents restrictions to make an example fit. A wrong answer with one slot left can contradict a previously learned rule even though all four tests pass. Review that example and decide whether the code or the inferred rule needs correction. Unconfirmed guesses lose their support when the examples disappear. Confirmed rules remain available for future checks.

### When a rule holds only under input requirements

Suppose a Python function returns the larger of zero and the number of unused slots. The rule `result == size - used` holds whenever `0 <= used <= size`. Save that input requirement in the contract first. A scoped result lists its assumptions and checks that at least one input satisfies them.

    anyproof plan boltons/chunk_space.py chunk_space --claim 'result == size - used' > plan.json
    python3 -I -S /trusted/AnyProof/ap/affine_certificate.py --requires boltons/chunk_space.py chunk_space 'result == size - used' '["0 <= used <= size"]' plan.json

Supply every reviewed input rule in contract order. The checker accepts the plan, saved contract or certificate. It reconstructs the source, required conditions and output claim, then eliminates variables from linear inequalities to rule out a different result on every branch. It never imports the project or uses the solver. It supports up to three exact integer parameters, static bindings, a single return expression and a bounded amount of proof work. Unsupported comparisons, contradictory requirements and inconclusive elimination leave the scoped claim open. Each caller must still establish the input requirements.

### Checking a reported counterexample

For a single Python integer return expression, the example checker evaluates the proposed input against the source, requested equality and input requirements without executing the project. A checked counterexample demonstrates one disagreement. Check whether the code or the requirement needs correction. Unsupported expressions and mismatches between the model and source withhold the refutation.

For example, suppose seconds returns 60 times m plus s. With no input requirements, save the plan for a mistaken multiplier and replay its witness using a trusted copy of the checker.

    anyproof plan duration.py seconds --claim 'result == 61*m + s' > plan.json
    python3 -I -S /trusted/AnyProof/ap/affine_certificate.py --witness duration.py seconds 'result == 61*m + s' '[]' plan.json

Supply the exact reviewed input requirements as a JSON list in contract order. Use an empty list only for an unrestricted function. The checker accepts the plan or its witness object and checks the source bytes, parameter order, input values and both outputs. It assumes exact built-in integers and static bindings. This is a check of one input, with no claim about other inputs or the deployed program.

### Replaying a Python arithmetic certificate

For example, a function returning total seconds can have the claim `result == m * 60 + s`. AnyProof reduces the source and the claim to two coefficients and a constant. The values are 60, 1 and 0. Candidate coefficients come from the encoded model, then Z3 checks equivalence for every modeled input. A separate standard-library checker reconstructs both expressions using exact integer arithmetic. It rejects changed file bytes, different claim text, wrong parameter order and incorrect coefficients. Its proof does not rely on the solver or the inference code.

For a function returning `1 if count > 0 else 0`, ask separately for `result == (1 if count > 0 else 0)` and `type(result) is int`. Python treats `True == 1` as true, so the value alone cannot establish the type. The checker reconstructs each comparison and both arms of nested conditional expressions from the source. It accepts single integer comparisons and affine integer leaves. For one integer parameter the checker also handles different cutoffs. It splits the integer line at each comparison boundary, then compares the selected arithmetic on every interval, including both unbounded ends. A single-point interval needs only the value at that point. For two inputs, the same interval check works when each guard depends only on their difference. The checker also compares how the output changes when both inputs shift together, including at ties. Other multi-parameter cases require matching normalized trees.

These checks assume a successfully defined function, static bindings and exact built-in integer inputs. They trust the checker, Python parser and integer semantics. They do not establish that an inferred requirement captures your intent, that callers meet the assumptions or that a deployed binary matches the source.

When AnyProof loads a stored contract it replays each arithmetic certificate against the current source and the recorded claim. A failed replay makes that result stale. A fresh analysis can generate a replacement from the source. A missing certificate leaves translation unconfirmed. A saved “checked” label alone cannot establish that replay succeeded.

For an independent check of the intended requirement, use a trusted copy of the checker. Supply the source file, symbol and expected equality from your own reviewed inputs. Run this example from the project root with AnyProof on your PATH. Replace the sample paths and claim with your own.

    anyproof contract duration.py > duration-contract.json
    python3 -I -S /trusted/AnyProof/ap/affine_certificate.py duration.py seconds 'result == m * 60 + s' duration-contract.json

The checker accepts a contract export or a standalone certificate. The expected equality must match the certified text exactly. A certificate for a different requirement cannot answer the question you asked.

The checker covers a single return expression in an undecorated top-level function with one to three annotated integer parameters. It handles signed integer constants, addition, subtraction and multiplication by constants. It assumes exact built-in integers, static bindings and the indicated function body. It trusts the small checker, CPython’s parser and integer arithmetic, the standard library and the runtime environment. It never runs the project. It does not certify intent, callers, module initialization, effects, resource bounds, compiled artifacts or external services. Other proof paths can still produce model results without certificates. Runtime comparisons on a fixed corpus are additional tests.

## Formal checks

The CLI distinguishes Z3 proofs, finite tests, inconclusive results and unchecked behavior. Examples for a supported Python integer function and a TypeScript checkout follow.

    anyproof check counter.py --ensure increment 'result == arg0 + 1'
    anyproof prove checkout.ts shipping '(arg0 < 5000 and result == 499) or (arg0 >= 5000 and result == 0)'

The JS/TS proof adapter accepts one exported function in an otherwise empty module, one to three primitive safe-integer inputs, and a single return expression. It handles simple comparisons with a ternary or a tree of standard Math.min and Math.max calls. It assumes valid JS/TS source, ordinary numeric equality and unmodified Math intrinsics. It does not model coercion, floating point, signed-zero distinctions, NaN, arbitrary side effects or other program context. Check syntax and types in the native toolchain. A counterexample shows input and result. Unsupported expressions are rejected. Ruby checks currently use tests. See README.md for the C and Python subsets.

## Community extensions

Use anyproof rules show shipping > my-rule.json, change the ID and cases, and share the JSON. Rules accept a printable description, a version of 1 and 1–100 cases containing args and expect. They cannot contain commands.

    anyproof rules validate my-rule.json
    anyproof rules install my-rule.json
    anyproof integrations list

Installed rules live in .anyproof/rules. Commit them to share them. Existing protected cases remain pinned to the contents of team.json. Edit that manifest through normal code review when requirements change.

For an external verifier, use a recipe like the JSON examples under examples/polyglot/.anyproof/recipes. Place its source, harness and dependencies in the project first. Run anyproof integrations validate FILE, then anyproof integrations install FILE after review. Neither command executes the recipe. Use anyproof plan FILE --tool recipe:NAME and inspect every command and input before using anyproof auto FILE --tool recipe:NAME. A test pass exits 4 in this older auto interface. The team verify command exits 0 for passing cases, 2 for errors and 3 for mismatches.

## Remove the integration

Remove only the AnyProof handlers from the user hooks.json, then run codex mcp remove anyproof. For Claude Code, use claude plugin uninstall anyproof@anyproof-local --scope user and claude plugin marketplace remove anyproof-local. After disconnecting both clients, run `sh link-cli.sh --remove` from the active CLI installation before deleting that installation directory. Keep the project's contracts and rules if they are needed for review.

## Before committing

Run `anyproof review` from anywhere inside a trusted Git checkout. It reads the current working tree relative to HEAD, including untracked and staged paths, and prioritizes counterexamples, failures and missing evidence. Review is read-only. It does not execute test recipes. If a file has both staged and unstaged edits, the report describes the working copy. Resolve those differences before relying on the report for a commit.

For localized Python function edits, branch review, hook prompts and the work queue omit unrelated, unchanged functions with no specifications. The MCP contract response includes the full inventory and lists the affected units in `edit_scope`. It keeps affected callers, existing findings and unresolved claims. Changes to module context trigger a wider review, with a narrow exception for tests that add fresh names to an existing import. Uncertain history keeps the full file in scope. Use `anyproof status FILE` to inspect the entire file.

Use `anyproof review --base main` for your branch since its merge base with main. Add `--verbose` for each clause or `--json` for automation. Exit 0 means no changes in scope or no outstanding checks, 2 means review needed, and 3 means a known failure. Documentation, generated verification metadata and excluded directories are outside the ordinary program-file scope. Changed Python tests can surface contract violations even without a saved test contract. Run your normal tests too.

## What the contract text proves

In the five-language affine checker, `requirementsParsed` confirms that Lean read every supplied condition. The theorem `requirementAgreement` checks that those comparisons and any native integer limits describe the same inputs as the generated proof. The theorem `textInhabited` establishes that at least one input satisfies them. If a translator silently changes `0 <= x` to `0 < x`, it loses the case x = 0 and the agreement check fails.

Use one ASCII comparison chain per input rule, with up to four comparisons drawn from `<`, `<=`, `>`, `>=`, `==` and `!=`. Use decimal integers and supported arithmetic on each side. Write output equalities as `result == expression`. The theorem `equationAgreement` ties these bytes to the encoded expression. For bounds, `comparisonAgreement` checks the requested inequality separately from the source equation. Unsupported syntax can withhold a proof even if the host language accepts it.

These checks cover how a written contract is interpreted. Review whether its requirements actually hold at every call and whether the requested behavior is right for the application.

## What the expression proof covers

For a direct affine return, the Lean theorem `sourceAgreement` checks a contiguous slice of up to 256 ASCII bytes against the expression used in the proof. The grammar accepts parameter names, decimal integers, parentheses, unary minus, addition, subtraction and multiplication by a literal. The theorem `parsedContract` connects that parse to the checked result. Native checks require signed 32-bit inputs and safe intermediate values. Python assumes exact built-in integers. Expanded Python locals have no single return-expression byte theorem.

For these direct returns, `parameterAgreement` checks that Lean recovers the ordered parameter names from declaration bytes. For C, C++, Rust and Java, the reader matches the entire standalone definition against its restricted token grammar, including the function name, integer argument types and return expression. For supported direct Python returns, `pythonSelection` checks that the physical lines reconstruct the module bytes and that the requested top-level definition supplies the return expression. The reader tracks comments, indented bodies and simple standalone triple-quoted documentation. A borrowed return, a duplicate target or a missing body prevents this proof. The declaration limit is 1024 bytes. The Python reader supports plain typed integer parameters, positional and keyword separators and simple decimal defaults. More complex signatures can cause the proof to be withheld.

For C, C++, Java and Rust, `nativeSelection` additionally reads the complete file in Lean without using the return span selected by the host. It recovers the parameters and expression, checks the closing delimiters and rejects adjacent update operators. For example, C++ `--x` changes the input variable while `- -x` negates twice. The theorem `nativeContract` or `nativeBound` connects the recovered expression to the signed 32-bit result under the stated input conditions. Replay of an older matching certificate checks the current theorem again. This covers a restricted grammar and assumes a valid program with the stated integer types. Compiler behavior and the deployed executable remain outside the proof.

The Python module reader accepts up to 4096 ASCII bytes, with one-line signatures and one-line return expressions in static modules. It supports LF and CRLF line endings. It does not tokenize arbitrary Python strings, evaluate imports or prove the behavior of unrelated functions. Calls and branches have separate evidence.

### Check a 32-bit result

For Rust `i32` and Java, C++ or C `int`, use `--full` to inspect the word-level theorem. AnyProof assumes 32-bit signed integers for C and C++. The arithmetic fragment includes addition, subtraction, negation and multiplication by an integer constant.

Lean checks `wordCorrespondence` for every expression in this fragment. It connects evaluation with 32-bit words to encoding the mathematical value. The `machineAgreement` theorem proves that decoding the word as signed recovers that value when every operation stays in range. For the particular function, `machineContract` links the result to the parsed equation. An output range also requires `machineBound`.

For example, `(x + 1) - 1` has the same mathematical value as `x`. At 2,147,483,647 the addition overflows. AnyProof withholds the proof for that input even on platforms where wrapping would recover the original result. It does not certify programs that rely on overflow. The theorem concerns the parsed arithmetic under these assumptions. It does not establish compiler correctness, target ABI or execution of a particular binary.

Replaying an earlier matching arithmetic certificate reconstructs its original module and checks the new word theorem as well. Use the newly generated report to inspect that theorem. Replaying a changed source, domain, or claim requires fresh certification.

### Check local assignments in Python

Save the following function in a file named `count.py`.

    def count(n: int, used: int) -> int:
        remaining = n - used
        total = remaining * 2
        return total

From that folder run

    anyproof vc count.py count '0 <= result <= 200' --requires '["0 <= used <= n <= 100"]' --full

Here the caller promises that the used count fits inside a capacity of at most 100. Each remaining item takes two bytes. Change subtraction to addition and the upper bound can fail. For example, when both inputs are 100 the altered function returns 400.

For supported local assignments, `pythonSelection` establishes the complete module bytes. The `sourceAgreement` theorem checks the selected body with `readLocalBody`. Lean reads each assignment using only parameters and earlier names, then checks the final expression. The reader accepts up to eleven fresh names with one assignment per line, consistent indentation, and a final return. It rejects reassignment, unknown names and unsupported syntax. The arithmetic proof still assumes exact built-in integers, the restricted Python grammar and the stated input conditions. It does not prove that callers meet those conditions.

Binding the file bytes and requested symbol to the proof input, interpreting the specification, and matching the formal grammar to actual language semantics remain trusted. Check these assumptions before relying on a result. A kernel check does not establish end-to-end execution correctness. Regenerate old certificates after a change to the checker or its semantics.

## Slow proof checks

The default limit is 20 seconds per Lean process. For a slower machine, run a command with `ANYPROOF_LEAN_TIMEOUT_SECONDS=60` in its environment. Only the exact value `60` selects the longer limit. Other values keep the default. The proof requirements and Lean computation limit stay the same. A timeout always withholds proof, even when Lean has already printed some results.

## Checking a Python function for external effects

For a standalone, typed integer function with a conditional and two returns, add the exact effects clause `no mutation, state write or I/O`. The effects phrases `No side effects` and `none` have this same restricted meaning. The raises clauses `No exceptions for valid inputs` and `None for valid inputs` require a normal integer result on every permitted input, checked in the source and physical instruction models. Resource failures and runtime hooks remain outside that model. Run `certify_contract` on the file. To keep a successful result, pass its `save_args` to `save_contract_proof`. AnyProof reconstructs both proofs on a fresh read. A return claim still needs its own check.

Lean checks that every finite trace in the restricted instruction model preserves external state and emits no events. A separate proof checks the return against the compiled instructions. Lean decodes the comparison, jump target, constants and both return arms from the physical instructions and requires the same branch as the source parser. The host binds the instruction and constant tables to the compiled function. Older frame receipts require a fresh check. Unknown instructions, calls and stores prevent certification even in a branch that appears unreachable.

This check assumes exact built-in integers, the modeled opcode effects, the CPython 3.11 or 3.12 compiler and runtime, the host binding checks, and Lean. Module startup, tracing, custom operators, resource exhaustion and interrupts are outside the claim. This does not prove the implementation of CPython or guarantee that an application using the function has no side effects.

MCP replies put the decision, assumptions and optional save arguments first. Exact checks omit the Lean theorem text by default. Set `full=true` on an exact `certify_contract` request to retrieve it. During an edit, `save_contract_proof` rechecks the claim before recording it. The optional local tool permissions include this operation and preserve existing restrictions. These permissions do not approve project execution, waivers or baseline changes.

Guarded integer methods can also use a claim such as `result == min(length, end) - offset`. The contract expression uses mathematical integers. Each evaluated source operation must fit the language model. A standalone Java class may include one plain ASCII Javadoc comment without embedded slashes or backslashes. Lean checks its replacement by whitespace against the original file. Unsupported documentation layouts remain unchecked.

For guarded C, C++, Rust and Java functions over signed 32-bit integers, AnyProof can also check a stored `No side effects` or `No exceptions for valid inputs` clause. Lean reads the original branch, checks the safety of evaluated arithmetic and relates each operation to a 32-bit evaluator that records observable events. The claim covers the method body only. It assumes fixed bindings, no preprocessing changes, and faithful compilation and execution. Startup, class initialization, instrumentation, resource failures and interrupts are outside the proof.

## Checking C++ buffer sizes

A standalone C++17 function with the exact `#include <cstddef>` header, two `std::size_t` parameters and a guarded subtraction can be checked over the full unsigned 64-bit range. The checker assumes standard headers, unchanged preprocessing and a 64-bit size type. It verifies the comparison and only the selected arm, withholding a proof if subtraction could wrap. The supported form uses an early return and a final return, with a parameter, zero or a difference of two parameters in each arm. Use a guarded equation such as `result == (0 if count >= limit else limit - count)`. Other widths and mixed signedness are outside this proof.

For these size functions, an external-effect or no-exception clause needs a separate certificate. Lean checks that both arms use only by-value arguments, zero and local subtraction, and that evaluation returns a representable value for every permitted input. This does not cover runtime instrumentation or resource failure.
