<h1><picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/logo-dark.svg">
  <img alt="AnyProof" src="docs/logo.svg" height="72">
</picture></h1>

**Know what your agent's code really does.** Write down what a function promises. AnyProof checks the promise with the strongest
method your machine has, and tells you how much the answer is worth: a proof, a search within limits, or a test.

![AnyProof finds a failing input for a discount function. One line is changed, and it proves the function for every input.](docs/demo.svg)

- **Works with your agent.** Claude Code and Codex get the result after every edit, on macOS and Linux. The command line works too.
- **Uses the tools that exist.** 33 languages and 91 verifiers and testers are connected, among them CBMC, Kani, Frama-C, JBMC and
  Hypothesis. You install the ones you want.
- **Says what it does not know.** A test is never called a proof, and a limit is always named.

## Try it

    sh install.sh --quick
    sh ap.sh check examples/price.py
    sh ap.sh check examples/shop.py

It needs Python 3.10 or later. The first file is the one above. The second has no contracts and no type hints. AnyProof then looks for
inputs that make a function crash:

```python
def average(prices):
    return sum(prices) / len(prices)

def slug(title):
    words = title.lower().split(" ")
    return "-".join(w[0].upper() + w[1:] for w in words)
```

The answer:

    examples/shop.py:1 average: fails on an input whose type was guessed — guessed prices: list[int]
        with prices=[]: ZeroDivisionError: division by zero
    examples/shop.py:4 slug: fails on an input whose type was guessed — guessed title: str
        with title="  ": IndexError: string index out of range

## What the results mean

| Result | Meaning |
|---|---|
| FAILS (input reproduced) | The real function was run on the printed input, and it crashed or broke its contract |
| proved for every input | AnyProof's own method covered every path of the real function, for every input the contract allows |
| proved by an installed verifier | That tool proved the contract as AnyProof translated it. The answer names the tool |
| BOUNDED proof, only for: … | AnyProof or an installed tool covered every input and every path inside the limits it names, for example lists with at most 5 elements. Nothing is known beyond them |
| no failure found, but the search was not complete | A search stopped before it had covered everything. This is not a proof |
| TESTED only | Generated inputs were run and nothing failed. This is not a proof |
| fails on an input whose type was guessed | The function declares no types. AnyProof tried values that fit its code, and one failed. Add the types to be sure |
| may fail (not reproduced) | A tool reported a failure that no real run confirmed. Treat it as a lead |
| not decided, not analysed | No guarantee. The reason is printed |

A proof trusts AnyProof's record of what each operation means, the Z3 solver, and any tool that is named. Proofs by the own method
are not checked by a proof kernel. A proof also covers only what the contract says: check that it is the promise you want.

## Connect your agent

    sh ap.sh setup                          # macOS
    sh install-linux.sh claude codex        # Linux: one or both

The Linux script lists the files it will change and asks first. Restart the agent afterwards. Codex also asks you to approve the
hooks with `/hooks`. [START.md](START.md) has the details. The licences of the packages and tools are in [docs/LICENCES.md](docs/LICENCES.md).

The tools in the table below are not included. AnyProof uses the ones it finds on `PATH`, in `~/.anyproof/tools`, or in the folder
that `ANYPROOF_TOOLS` names. `sh ap.sh methods` shows what this machine has and which tool to add first.

## Writing contracts

Write clauses as comments directly above the function, in the comment style of the language.

- `requires:` what callers must ensure
- `ensures:` what the function promises. `result` is the returned value and `old(x)` is a value before the call
- `raises ValueError: n < 0` when it must fail
- `invariant:` above a loop that the check cannot close alone. It is checked, never trusted

Clauses use comparisons, arithmetic, `len`, indexing, and `all(...)` or `any(...)` over a range or a list. `//` rounds down. In
C, C++, Java and Rust, `/` and `%` are the language's own and round toward zero, and `&&`, `||` and `!` can be used. In all other
languages `%` goes with `//` and rounds down.

A C contract has to say how long an array is: `// requires: len(a) >= n`. When it does not, the result names the missing line.

## Commands

    sh ap.sh check                          the current folder
    sh ap.sh check --changed                files changed since the last commit
    sh ap.sh check --backend hybrid FILE    own method, then the installed verifiers
    sh ap.sh check --backend tested FILE    tests only
    sh ap.sh check --backend kani FILE      one tool
    sh ap.sh check --contracts-proved       for continuous integration
    sh ap.sh check --lock                   approve the present contracts, so that a weaker one is reported
    sh ap.sh check --all FILE               every function, with reasons
    sh ap.sh methods                        languages and tools on this machine

A method named in `.anyproof.json` takes priority over the one an agent chooses.

## Languages and tools

"none" under Proof means that AnyProof cannot prove anything in that language yet. A tool covers part of its language, and
AnyProof's translation covers part of that. AnyProof's own tester works for every language except C, Dafny, Lean and Solidity, and
needs the language's compiler or interpreter.

| Language | Proof | Search up to a limit | Testing |
|---|---|---|---|
| Ada | SPARK / GNATprove | none | own tester |
| C | own method, CPAchecker, ESBMC, Frama-C/WP, SAW, Ultimate Automizer, VerCors, VeriFast | CBMC, Crux, KLEE, SMACK | AFL++, DeepState, FuzzTest, honggfuzz, libFuzzer, RapidCheck |
| C# | none | none | CsCheck, FsCheck, Hedgehog, SharpFuzz |
| C++ | own method (the part that is also C) | ESBMC | AFL++, DeepState, FuzzTest, honggfuzz, libFuzzer, RapidCheck |
| Clojure | none | none | test.check |
| Dafny | Dafny | none | none |
| Dart | none | none | kiri_check |
| Elixir | none | none | StreamData |
| Erlang | none | none | PropEr |
| F# | none | none | FsCheck, Hedgehog |
| Go | Gobra | none | Go native fuzzing, gopter, rapid, testing/quick |
| Haskell | LiquidHaskell | none | falsify, Hedgehog, LeanCheck, QuickCheck, SmallCheck |
| Java | own method, KeY, OpenJML, VerCors | Java PathFinder, JBMC | Jazzer, JQF, jqwik |
| JavaScript | none | none | fast-check, Jazzer.js |
| Julia | none | none | Supposition.jl |
| Kotlin | none | none | Kotest |
| Lean 4 | Lean 4 | none | none |
| Lua | none | none | own tester |
| Move | Move Prover, Sui Prover | none | own tester |
| Objective-C | none | none | own tester |
| OCaml | none | none | Crowbar, Monolith, QCheck |
| PHP | none | none | Eris, PHP-Fuzzer |
| Python | own method, Nagini | CrossHair, ESBMC | Atheris, deal, Hypothesis, hypothesis-crosshair |
| R | none | none | hedgehog, quickcheck |
| Ruby | none | none | own tester |
| Rust | own method, Creusot, Flux, Prusti, Verus | Kani | afl.rs, bolero, cargo-fuzz, proptest, quickcheck |
| Scala | Stainless | none | ScalaCheck |
| Solidity | Kontrol, solc SMTChecker | Halmos, hevm | Echidna, Foundry, Medusa |
| Swift | none | none | swift-property-based |
| TypeScript | none | none | fast-check, Jazzer.js |
| Vyper | none | none | titanoboa |
| WebAssembly | none | Owi | own tester |
| Zig | none | none | Zig built-in fuzzing |

A check asks these without being told to, when they are installed:

- Python: the own method, ESBMC, CrossHair and Hypothesis.
- C: the own method, CBMC and Frama-C/WP. For what is still open: CPAchecker, then Ultimate Automizer.
- C++: the own method and ESBMC.
- Java: the own method and JBMC. For what is still open: OpenJML.
- Rust: the own method and Kani. For what is still open: Flux, Verus, then Creusot.
- Go, Haskell, Scala, Ada: generated inputs first. For what these do not break: Gobra, LiquidHaskell, Stainless, GNATprove.
- Dafny, Lean 4, Move and Solidity: the tool of the language.

The later ones take up to 40 seconds for a function, so they do not run right after an edit, only in a check that you or the agent
start. Every other tool runs when it is named (`--backend NAME`).

Three more tools only look for failures: Gillian (C), Symbolic PathFinder (Java) and Mythril (Solidity). They miss some failures,
so when they find nothing, that is no evidence. A failure they suggest counts after AnyProof has run the real function on it.

## Limits

- Checking runs the functions of your project, and for Python it also imports their files with Hypothesis when it is installed
  (`ANYPROOF_IN_PLACE=0` turns that off). Use it on code you trust. Functions that visibly use files, the network or other programs
  are not run, and such an action stops the run, but this is not a sandbox.
- Most real functions are not proved yet. Objects, imports and library calls often lead to "not analysed".
- Unless a result says otherwise, it covers calls that return. An endless loop is not excluded.
- Concurrency and timing are not covered.
- The hooks report results to the agent. They do not block a merge.

## More

- [Setup, recovery and upgrades](START.md)
- [The contract store, Lean certificates and planner](docs/CONTRACT-STORE.md), the earlier workflow
- [Contributing](CONTRIBUTING.md)

Apache 2.0, see [LICENSE](LICENSE).
