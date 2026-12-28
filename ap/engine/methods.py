"""Which method checks a file: the catalogue an agent chooses from, and the project's own choice.

Order of authority, highest first:
  1. the project's configuration (.anyproof.json in the folder the check runs from), written by
     the person responsible for the project;
  2. the method an agent asks for on the command line (--method);
  3. the default: the strongest method available, then testing for what it leaves open.

A choice decides what is run and what the exit code accepts. It never changes what a result is
called: a test is reported as a test and a bounded check as a bounded check, whoever chose it.

.anyproof.json:
  {"method": {"python": "tested", "c": "cbmc", "*": "auto"},
   "enough": "tested"}
"method" names, per language or for all ("*"), one of: auto, traced, hybrid, tested, or the name
of an installed verifier. "enough" is the weakest level the project accepts for a function with
a contract: proved (default), bounded or tested; it relaxes --strict and --contracts-proved.
"""
import json
from pathlib import Path

FILE = ".anyproof.json"
LEVELS = ("tested", "bounded", "proved")
BUILTIN = ("auto", "traced", "hybrid", "tested")
# statuses that satisfy each level of "enough"
ACCEPT = {"proved": set(), "bounded": {"bounded_proof", "bounded_no_violation"},
          "tested": {"bounded_proof", "bounded_no_violation", "tested_no_violation"}}


def config(root):
    """The project's configuration: ({...}, None) or ({}, "what is wrong with the file")."""
    path = Path(root) / FILE
    if not path.is_file():
        return {}, None
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as e:
        return {}, "%s cannot be read: %s" % (FILE, str(e)[:120])
    if not isinstance(data, dict):
        return {}, "%s must hold one JSON object" % FILE
    method = data.get("method", {})
    if isinstance(method, str):
        method = {"*": method}
    if not isinstance(method, dict) or not all(isinstance(v, str) for v in method.values()):
        return {}, '%s: "method" must be a name, or {"language": "name"}' % FILE
    enough = data.get("enough", "proved")
    if enough not in LEVELS:
        return {}, '%s: "enough" must be one of %s' % (FILE, ", ".join(LEVELS))
    return {"method": method, "enough": enough}, None


def names(lang):
    from . import backends
    backends._plugins()
    return list(BUILTIN) + [b.name for b in backends.REGISTRY if lang in b.langs and b.adapter]


def choose(lang, asked, conf):
    """(method, who chose it). The project's choice outranks the agent's."""
    mine = (conf.get("method") or {})
    if lang in mine or "*" in mine:
        return mine.get(lang, mine.get("*")), "the project's %s" % FILE
    if asked and asked != "auto":
        return asked, "--method"
    return "auto", "default"


def own_tester(lang):
    """Whether AnyProof's own tester runs functions of this language (some languages have only the reader, for their proof tools)."""
    from . import langtest, testing
    runner = langtest.LANGUAGES.get(lang) or langtest.EXTRA.get(lang)
    return lang in testing.RUNNERS and getattr(runner, "runs", True)


def catalogue(lang=None):
    """Every method AnyProof knows for each language: its level of evidence, whether it can be
    used here now, and what it needs. This is what an agent reads to decide."""
    from . import api, backends, testing, universal
    langs = [lang] if lang else sorted(set(api.LANGS.values()) | set(testing.RUNNERS) | {
        l for b in backends.REGISTRY for l in b.langs} | {k["language"] for k in known()})
    out = []
    for l in langs:
        rows = []
        if l in universal.TRACERS or l == "cpp":
            rows.append({"method": "traced", "level": "proved", "available": True,
                         "what": "runs the real function under a tracer and replays every path in a solver; "
                                 "loops need invariants, which are checked"
                                 + ("; only the part of C++ that is also C" if l == "cpp" else "")})
        for b in backends.REGISTRY:
            if l not in b.langs:
                continue
            found = b.detect()
            rows.append({"method": b.name, "level": ("proved" if b.method == backends.DEDUCTIVE else
                                                     "tested" if b.method == backends.TESTING else
                                                     "finds" if b.method == backends.FINDER else "bounded"),
                         "available": bool(found and b.adapter),
                         "what": b.trust,
                         "needs": None if found and b.adapter else (
                             "adapter not written yet" if found else "not installed: %s" % b.install)})
        rows.append({"method": "tested", "level": "tested", "available": own_tester(l),
                     "what": "AnyProof's own test core: runs the real function on generated inputs that satisfy "
                             "the requires clauses; not a proof",
                     "needs": None if own_tester(l) else "no test runner for this language yet"})
        have = {plain(m["method"]) for m in rows} | {plain(SAME.get(m["method"], "")) for m in rows}
        other = [{"tool": k["tool"], "level": k["level"], "licence": k["licence"], "maintained": k["maintained"],
                  "result": k["result_meaning"], "install": k["install_macos_arm64"], "url": k["url"]}
                 for k in known(l)
                 if not {plain(k["tool"]), plain(k["tool"].split("(")[0])} & have]
        out.append({"language": l, "methods": rows, "known_tools": other})
    return out


# adapters whose name differs from the tool's name in the survey
SAME = {"gnatprove": "SPARK / GNATprove", "ultimate": "Ultimate Automizer", "aflpp": "AFL++", "hedgehog-net": "Hedgehog (.NET)",
        "hedgehog-hs": "Hedgehog (Haskell)", "hedgehog-r": "hedgehog (R)", "quickcheck-r": "quickcheck (R)",
        "quickcheck-rs": "quickcheck (Rust)", "jpf": "Java PathFinder (jpf-core)", "spf": "Symbolic PathFinder (jpf-symbc)", "supposition": "Supposition.jl",
        "lean": "Lean 4", "go-fuzz": "Go native fuzzing", "kotest": "Kotest property testing", "zig-fuzz": "Zig built-in fuzzing"}


def plain(name):
    return "".join(c for c in name.lower() if c.isalnum() or c == "+")


KEYS = {"lean 4": "lean", "c++": "cpp", "c#": "csharp", "f#": "fsharp", "ada/spark": "ada", "elixir/erlang": "elixir",
        "webassembly": "wasm", "objective-c": "objc", "racket/rosette": "racket"}


def known(lang=None):
    """The survey of existing tools (known_tools.json, checked 2026-12-27): for each language, every
    tool found, with what a positive result means, its licence and how it installs. Reference
    data: a tool listed here is used only if it also has an adapter."""
    try:
        rows = json.loads((Path(__file__).parent / "known_tools.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return []
    out = []
    for r in rows:
        key = r["language"].split(" (")[0].strip().lower()
        key = KEYS.get(key, key.replace(" ", "-"))
        if lang in (None, key):
            out.append(dict(r, language=key, level={"proof": "proved", "bounded": "bounded"}.get(r["class"], "tested")))
    return out


# The tool worth adding first: (language, program that shows it is there, what it adds, macOS, Linux). Only tools that install with
# one command and that this version runs.
FIRST = [
    (("c",), "cbmc", "CBMC finds failures and gives bounded proofs", "brew install cbmc", "see github.com/diffblue/cbmc/releases"),
    (("java",), "jbmc", "JBMC finds failures and gives bounded proofs", "brew install cbmc", "see github.com/diffblue/cbmc/releases"),
    (("rust",), "cargo-kani", "Kani finds failures and gives proofs and bounded proofs", "cargo install --locked kani-verifier && cargo kani setup",
     "cargo install --locked kani-verifier && cargo kani setup"),
    (("javascript", "typescript"), "node", "Node.js is needed to test it", "brew install node", "see nodejs.org"),
    (("go",), "go", "the Go toolchain is needed to test it", "brew install go", "see go.dev/dl"),
]


def suggest(lang):
    """One line on what to install for a language, or None when nothing stands out or it is there."""
    import sys
    from .backends import find_tool
    for langs, program, what, mac, linux in FIRST:
        if lang in langs and not find_tool(program):
            return "%s: %s" % (what, mac if sys.platform == "darwin" else linux)
    return None


def usable(lang, method):
    """Whether a method listed as available has the programs it needs."""
    from . import langtest
    from .backends import find_tool
    runner = langtest.LANGUAGES.get(lang) or langtest.EXTRA.get(lang)
    needs = (getattr(runner, "needs", ()) or getattr(runner, "programs", ())) if method == "tested" else ()
    return all(find_tool(p) for p in needs)


def short(rows):
    """One line for each language that something on this machine can check."""
    lines, none = ["%-12s %s" % ("", "strongest first: proof | search within limits | testing")], []
    for entry in rows:
        lang, by = entry["language"], {}
        for m in entry["methods"]:
            if m["available"] and usable(lang, m["method"]) and m["level"] != "finds":
                by.setdefault(m["level"], []).append({"traced": "own method", "tested": "own tester"}.get(m["method"], m["method"]))
        if not by:
            none.append(lang)
            continue
        lines.append("%-12s %s" % (lang, " | ".join(", ".join(by.get(k, ["-"])) for k in ("proved", "bounded", "tested"))))
        more = suggest(lang)
        if more:
            lines.append("%-12s   to add: %s" % ("", more))
    if none:
        lines.append("Nothing here checks yet: %s" % ", ".join(none))
    lines.append("All known tools and how to install them: add --all, or --lang NAME for one language")
    return "\n".join(lines)


def render(rows):
    lines = []
    for entry in rows:
        lines.append(entry["language"])
        for m in entry["methods"]:
            lines.append("  %-10s %-8s %s%s" % (m["method"], m["level"], "available" if m["available"] else "unavailable",
                                               " (%s)" % m["needs"] if m.get("needs") else ""))
        extra = entry.get("known_tools") or []
        if extra:
            lines.append("  also known, no adapter: " + ", ".join(
                "%s [%s, %s]" % (k["tool"], k["level"], k["licence"]) for k in extra))
    lines.append("Levels: proved holds for every input; bounded found no violation within a limit; tested ran "
                 "generated inputs; finds only proposes failing inputs, and finding nothing is no evidence. Choose with: anyproof check --method NAME. A method named in the project's "
                 "%s is used instead of the one asked for." % FILE)
    return "\n".join(lines)
