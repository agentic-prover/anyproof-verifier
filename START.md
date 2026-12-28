# Set up AnyProof

You need Python 3.10 or later (3.12 is best) and an internet connection for the Python packages. The install takes less than a
minute.

## 1. Install

Unzip the package into a folder that will stay where it is, and run this in it:

    sh install.sh --quick

Everything goes into that folder. No agent is changed yet. To try the command line first, run

    sh ap.sh check examples/price.py

It should report a failing input.

## 2. Connect your agents

On macOS:

    sh ap.sh setup

It connects the agents it finds (Claude Code, Codex) and puts the `anyproof` command in `~/.local/bin`.

On Linux, name the agents:

    sh install-linux.sh claude codex

Run it from a shell in which your compilers work, because it records where they are. It lists the files it will change and waits
for your answer. Run it again after you install another compiler. On a server where Codex runs without a person, `--allow-check`
lets it call the check without a prompt.

Then restart the agents. In Codex, type `/hooks` and approve the AnyProof hooks.

## 3. See it work

Ask the agent:

> Write clamp(v, lo, hi) in clamp.py with type hints and a contract.

After the edit, the agent receives AnyProof's result for each function. If nothing arrives, start a new session, then look at
"When something is wrong" below.

## 4. Add tools (optional)

Python, C, Java and Rust are checked by AnyProof's own method. C, Java and Rust need `clang++`, a JDK and `rustc`. Other languages
need their compiler or interpreter for testing. Proof tools such as Frama-C, Kani or Gobra are found on `PATH`, in
`~/.anyproof/tools`, or in the folder named by `ANYPROOF_TOOLS`.

    sh ap.sh methods

lists what this machine has, and where to get the rest.

## Upgrade

Agents read a copy of AnyProof's instructions, so replacing the files is not enough. After the files of a new version are in the folder, run

    sh install.sh --crosshair
    .venv/bin/python -I enable.py
    claude plugin update anyproof@anyproof-local --scope user

and restart the agent. If the version number did not change, uninstall and install the plug-in instead of updating it.

## Settings for a project

A file `.anyproof.json` in the project's folder decides the method. It takes priority over what an agent asks for:

    {"method": {"python": "hybrid", "go": "tested"}, "enough": "tested"}

`enough` is the weakest evidence you accept in `--strict` and `--contracts-proved`: `proved` (the default), `bounded` or `tested`.
Results keep their names whatever you accept: a test is still reported as a test.

`sh ap.sh check --lock` records the present contracts as approved. A contract that later asks more of callers or promises less is
reported as weakened. Do this yourself, not through the agent.

## When something is wrong

| What you see | What to do |
|---|---|
| "not analysed", "... is not installed" | Install that compiler. On Linux run `install-linux.sh` again |
| "not analysed" with another reason | Declare parameter and result types, and keep files, network and time out of the function |
| "not decided" at a loop | Write an `invariant:` comment directly above the loop |
| Results of an old version | Restart the agent. Add `--fresh` to ignore saved results |
| No result after an edit | Run `sh ap.sh doctor`, then start a new session |

## Remove

For Claude Code:

    claude plugin uninstall anyproof@anyproof-local --scope user
    claude plugin marketplace remove anyproof-local

For Codex, run `codex mcp remove anyproof` and delete the AnyProof entries from its `hooks.json`. Then run
`sh link-cli.sh --remove` and delete the folder.

## The earlier workflow

Stored contracts, Lean certificates, the dashboard and team rules are described in the
[guide to the contract store](docs/CONTRACT-STORE-GUIDE.md). It also explains `anyproof release switch`, which moves from one
installed version to another.
