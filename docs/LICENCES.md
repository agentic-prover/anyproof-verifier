# Licences

AnyProof itself is under the Apache License 2.0 (see `LICENSE`).

## Tools AnyProof can call

None of these is part of AnyProof or installed by it. AnyProof starts the ones that are on your machine as separate
programs. Their licences apply to your use of them, and some restrict it. This list is a help and not legal advice:
the text that comes with a tool decides.

| Tool | Licence |
|---|---|
| afl.rs | Apache-2.0 (crates.io metadata) |
| aflpp | AGPL-3.0-or-later for afl-fuzz, with parts under Apache-2.0 (its README) |
| atheris | Apache-2.0 |
| bolero | MIT |
| cargo-fuzz | MIT OR Apache-2.0 |
| cbmc | BSD-4-Clause (as recorded by Homebrew; repo LICENSE is a custom BSD-style text, GitHub reports NOASSERTION) |
| cpachecker | Apache-2.0 |
| creusot | LGPL-2.1 (repo); creusot-contracts crate LGPL-2.1-or-later |
| crosshair | MIT (with Apache-2.0 and PSF-licensed parts, see LICENSE) |
| crowbar | MIT |
| crux | BSD-3-Clause |
| cscheck | Apache-2.0 |
| dafny | MIT |
| deal | MIT |
| deepstate | Apache-2.0 |
| echidna | AGPL-3.0 |
| eris | MIT |
| esbmc | Apache-2.0 for its own code, with parts under CBMC's and other licences; some solvers it can link restrict use. Read its COPYING |
| esbmc-python | Apache-2.0 for its own code, with parts under CBMC's and other licences; some solvers it can link restrict use. Read its COPYING |
| esbmc-k-induction | as ESBMC (the same program) |
| esbmc-kotlin | as ESBMC |
| falsify | BSD-3-Clause |
| fast-check | MIT |
| flux | MIT |
| foundry | MIT OR Apache-2.0 |
| foundry-fuzz | MIT OR Apache-2.0 |
| frama-c-wp | LGPL-2.1-only (opam package metadata; upstream GitLab not checked) |
| fscheck | BSD-3-Clause |
| fuzztest | Apache-2.0, with parts under other licences (see its LICENSE) |
| gillian | BSD-3-Clause |
| gnatprove | GPL-3.0 |
| go-fuzz | Apache-2.0 |
| gobra | MPL-2.0 (with listed exceptions) |
| gopter | MIT |
| halmos | AGPL-3.0 |
| hedgehog-hs | BSD-3-Clause (package metadata; not confirmed in the repository) |
| hedgehog-net | Apache-2.0 |
| hedgehog-r | MIT (CRAN: MIT + file LICENSE) |
| hevm | AGPL-3.0 |
| honggfuzz | Apache-2.0 |
| hypothesis | MPL-2.0 |
| hypothesis-crosshair | MIT |
| jazzer | Apache-2.0 |
| jazzer-js | Apache-2.0 |
| jbmc | BSD-4-Clause (same repository and licence text as CBMC) |
| jpf | Apache-2.0 |
| jqf | BSD-2-Clause |
| jqwik | EPL-2.0 |
| kani | Apache-2.0 (repo); kani-verifier crate MIT OR Apache-2.0 |
| key | GPL-2.0-or-later |
| kiri-check | Apache-2.0 |
| klee | NCSA |
| kontrol | BSD-3-Clause |
| kotest | Apache-2.0 |
| lean | Apache-2.0 |
| leancheck | BSD-3-Clause |
| libfuzzer | Apache-2.0 WITH LLVM-exception |
| liquidhaskell | BSD-3-Clause |
| medusa | AGPL-3.0 |
| monolith | LGPL-3.0-or-later (opam metadata) |
| move-prover | Innovation-Enabling Source Code License (Aptos): not an open-source licence, it restricts use. Read it first |
| mythril | MIT |
| nagini | MPL-2.0 |
| openjml | GPL-2.0 |
| owi | AGPL-3.0 |
| php-fuzzer | MIT |
| proper | GPL-3.0 |
| proptest | MIT OR Apache-2.0 |
| prusti | MPL-2.0 (with listed exceptions) |
| qcheck | BSD-2-Clause |
| quickcheck | BSD-3-Clause |
| quickcheck-r | MIT (CRAN: MIT + file LICENSE) |
| quickcheck-rs | Unlicense OR MIT |
| rapid | MPL-2.0 |
| rapidcheck | BSD-2-Clause |
| saw | BSD-3-Clause |
| scalacheck | BSD-3-Clause |
| seahorn | BSD-style custom licence (license.txt, Carnegie Mellon; README: "modified BSD license") |
| sharpfuzz | MIT |
| smack | MIT |
| smallcheck | BSD-3-Clause |
| solc-smtchecker | GPL-3.0 |
| spf | no licence file at the repository's root; it extends Java PathFinder, which is Apache-2.0 |
| stainless | Apache-2.0 |
| streamdata | Apache-2.0 (README and Hex metadata; no LICENSE file detected by GitHub) |
| sui-prover | Apache-2.0 (Cargo.toml; no LICENSE file at repo root) |
| supposition | EUPL-1.2 |
| swift-property-based | MIT |
| symbiotic | MIT |
| test-check | EPL-1.0 |
| testing-quick | BSD-3-Clause |
| titanoboa | custom MIT-style licence with an added clause (GitHub reports NOASSERTION) |
| ultimate | LGPL-3.0-or-later with linking exception (README badge "LGPLv3+LE"; no LICENSE file at repo root) |
| vercors | MPL-2.0 |
| verifast | MIT |
| verus | MIT |
| why3 | LGPL-2.1-only (opam metadata) |
| zig-fuzz | MIT (part of Zig) |

## Python packages the installer downloads

From PyPI, at the versions and checksums in `requirements.lock`.

| Package | Version | Licence |
|---|---|---|
| annotated-types | 0.8.0 | MIT |
| anyio | 4.16.0 | MIT |
| attrs | 26.1.0 | MIT |
| cattrs | 26.2.1 | MIT |
| certifi | 2026.11.20 | MPL-2.0 |
| cffi | 2.1.1 | MIT-0 |
| click | 8.5.1 | BSD-3-Clause |
| crosshair-tool | 0.0.118 | MIT |
| cryptography | 51.0.1 | Apache-2.0 OR BSD-3-Clause |
| h11 | 0.16.0 | MIT |
| httpcore | 1.0.9 | BSD-3-Clause |
| httpx | 0.29.0 | BSD-3-Clause |
| httpx-sse | 0.4.3 | MIT |
| idna | 3.22 | BSD-3-Clause |
| jsonschema | 4.26.0 | MIT |
| jsonschema-specifications | 2025.9.1 | MIT |
| lsprotocol | 2025.0.0 | MIT License |
| mcp | 1.30.0 | MIT |
| mypy-extensions | 1.2.0 | MIT |
| packaging | 26.4 | Apache-2.0 OR BSD-2-Clause |
| pycparser | 3.12 | BSD-3-Clause |
| pydantic | 2.14.4 | MIT |
| pydantic-core | 2.50.5 | MIT |
| pydantic-settings | 2.16.4 | MIT |
| pygls | 3.0.0 | Apache-2.0 |
| pyjwt | 2.15.1 | MIT |
| python-dotenv | 1.2.4 | BSD-3-Clause |
| python-multipart | 0.0.37 | Apache-2.0 |
| referencing | 0.37.0 | MIT |
| rpds-py | 2026.9.1 | MIT |
| sse-starlette | 4.0.1 | BSD-3-Clause |
| starlette | 1.11.2 | BSD-3-Clause |
| tree-sitter | 0.27.0 | MIT License |
| tree-sitter-c | 0.24.2 | MIT |
| tree-sitter-cpp | 0.23.4 | MIT |
| tree-sitter-java | 0.23.5 | MIT |
| tree-sitter-rust | 0.24.2 | MIT |
| typeshed-client | 2.15.0 | MIT |
| typing-extensions | 4.16.0 | PSF-2.0 |
| typing-inspect | 0.9.0 | MIT |
| typing-inspection | 0.4.5 | MIT |
| uvicorn | 0.58.0 | BSD-3-Clause |
| z3-solver | 5.5.0.0 | MIT License |
