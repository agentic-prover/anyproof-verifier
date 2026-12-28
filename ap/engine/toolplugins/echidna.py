"""Echidna (Trail of Bits): a coverage-guided fuzzer with an EVM of its own, on the function's bytecode.

The generated contract is the one of toolplugins/foundry.py: the same added function, the same clauses, each
evaluated in a call of its own, and the same reading of how a call ended (a Panic is a failure, any other
revert is the function declining the input). Two things differ, because a fuzzer that deploys the test
contract itself is used: the constructor deploys the code under test with `create`, not with a cheatcode,
and there is one function for the fuzzer to call:

    function ap_contract(T a, T b, uint256 mirror) external
                                                 runs one input; fails an assert on a Panic or a false clause

`mirror` is there only when a parameter is a number: bits taken from it choose which arguments are first reduced
to their remainder by 17 (one in eight), and which signed ones x are then replaced by -1 - x (one in two). Echidna
2.4.0 gives signed parameters a negative number in very few calls (measured: none that was odd in 1700) and
often never tries 0 or 1, so without it a function that fails for every other negative number passed.

What was run is read from the line coverage Echidna writes, not guessed from its settings. The generated
contract has one line of its own for each of these events:

    limits      the first call of every sequence also runs inputs made of the smallest and the largest
                values of the parameter types: a line that says it ran, and one that says it failed;
    held        the function returned, and every ensures clause was evaluated and true, for the N-th
                time in one sequence (N in STEPS). The number reported is the largest N seen, so it is a
                lower bound on the runs that count, never the number of calls;
    below       the function returned for a negative value of this parameter, and every clause held;
    open        a clause had no value in 256 bits, or the gas ran out, or the transaction was given too
                little gas to see that: the result is then inconclusive.

Echidna starts crytic-compile, which starts the installed solc. No RPC address is given, fetching sources
from block explorers is switched off, and Slither is not used.

`harness`, `lines` and `judge` are shared with toolplugins/medusa.py.
"""
import json
import os
import re
import subprocess
import tempfile

from .. import backends
from ..langplugins import solidity as plug
from . import foundry

CALLS, SEQUENCE, SEED = 10000, 1000, 616970726
STEPS = (1, 10, 25, 50, 100, 200, 300, 400, 500, 600, 700, 800, 900, 1000)
FEWEST = 100            # fewer runs that count are not reported as a test
TX_GAS = 1000000000     # one transaction runs up to nine calls of foundry.GAS each: at least
TX_NEEDS = 300000000    # this is needed, or a call that never ends would undo the whole transaction unseen
ETCHED = "address constant ap_at = address(uint160(0xa9a9a9a9));"
SETUP = "function setUp() public { ap_vm.etch(ap_at, type(ap_Target).runtimeCode); }"
CREATE = """constructor() {
        bytes memory code = type(ap_Target).runtimeCode;
        require(code.length > 0 && code.length < 65536);
        // init code that returns the bytes after it
        bytes memory init = abi.encodePacked(hex"61", uint16(code.length), hex"80600a3d393df3", code);
        address spot;
        assembly { spot := create(0, add(init, 32), mload(init)) }
        require(spot.codehash == keccak256(code));
        ap_at = spot;
    }"""


def deployed(text):
    """The generated test file of foundry.contract, with the code under test deployed by the constructor."""
    for old, new in ((ETCHED, "address immutable ap_at;"), (SETUP, CREATE), ('"../src/unit.sol"', '"./unit.sol"')):
        if text.count(old) != 1:
            raise ValueError("the generated contract is not the expected one")
        text = text.replace(old, new)
    return text


def signed(plan):
    """The positions of the signed parameters."""
    return [i for i, (_, t) in enumerate(plan["params"]) if t != "bool" and plug.int_type(t)[0]]


MIX = 0x9E3779B97F4A7C15F39CC0605CEDC8341082276BF3A27251F86C6A11D0C18E95     # odd; spreads a small number over all bits


def numbers(plan):
    """The positions of the parameters that are numbers; at most 14 of them are changed by the generated contract."""
    return [i for i, (_, t) in enumerate(plan["params"]) if t != "bool"][:14]


def mirrored(values, mirror, plan):
    """The arguments that the generated contract makes of those it is given."""
    bits = mirror * MIX % (1 << 256) >> 200
    out, below = list(values), signed(plan)
    for k, i in enumerate(numbers(plan)):
        if bits >> 4 * k + 1 & 7 == 0:
            out[i] = abs(out[i]) % 17 * (-1 if out[i] < 0 else 1)           # as % of the EVM: the sign of the number
        if i in below and bits >> 4 * k & 1:
            out[i] = ~out[i]
    return out


def limits(plan):
    """Inputs made of the smallest and largest values of the parameter types: every combination for up
    to three parameters, otherwise all smallest, all largest and the two alternations."""
    ends = []
    for _, t in plan["params"]:
        if t == "bool":
            ends.append((False, True))
        else:
            signed, bits = plug.int_type(t)
            ends.append((-(1 << bits - 1), (1 << bits - 1) - 1) if signed else (0, (1 << bits) - 1))
    n = len(ends)
    picks = ([[k >> i & 1 for i in range(n)] for k in range(1 << n)] if n <= 3 else
             [[0] * n, [1] * n, [i % 2 for i in range(n)], [1 - i % 2 for i in range(n)]])
    return [{p: ends[i][pick[i]] for i, (p, _) in enumerate(plan["params"])} for pick in picks]


def harness(plan):
    """(text of the test file, {what: line number}); what is ("ran", i), ("failed", i), ("held", n) or
    ("open", "clause", "gas" or "budget", a number)."""
    params, encoded = foundry.arguments(plan)
    below = signed(plan)
    if numbers(plan):
        params += ", uint256 ap_mirror"
    H, rows, marks = foundry, [], []

    def put(row, what=None):
        rows.append(row)
        if what:
            marks.append((what, len(rows) - 1))

    def unread(pad):
        for how, why in ((H.UNREAD, "clause"), (H.GAS_OUT, "gas")):
            put(pad + "if (how == %d)" % how)
            put(pad + "    ap_note = %d;" % how, ("open", why, len(rows)))
    put("    uint256 ap_held;")
    put("    uint256 ap_note;")
    put("    bool ap_begun;")
    put("    function ap_contract(%s) external {" % params)
    put("        uint256 how;")
    put("        if (gasleft() < %d)" % TX_NEEDS)
    put("            ap_note = 99;", ("open", "budget", 0))
    put("        if (!ap_begun) {")
    put("            ap_begun = true;")
    for i, given in enumerate(limits(plan)):
        put('            (how, , ) = ap_run(hex"%s", ALL);' % "".join(foundry.word(given[p], t) for p, t in plan["params"]))
        put("            ap_note = 100;", ("ran", i))
        put("            if (how == %d || how == %d)" % (H.PANIC, H.BROKEN))
        put("                ap_note = 101;", ("failed", i))
        unread("            ")
    put("        }")
    if numbers(plan):
        put("        unchecked { ap_mirror = (ap_mirror * %d) >> 200; }" % MIX)
    for k, i in enumerate(numbers(plan)):
        put("        if ((ap_mirror >> %d) & 7 == 0) ap_%d %%= 17;" % (4 * k + 1, i))
        if i in below:
            put("        if ((ap_mirror >> %d) & 1 == 1) ap_%d = ~ap_%d;" % (4 * k, i, i))
    put("        (how, , ) = ap_run(%s, ALL);" % encoded)
    unread("        ")
    put("        assert(how != %d && how != %d);" % (H.PANIC, H.BROKEN))
    put("        if (how != %d) return;" % H.HELD)
    for i in below:
        put("        if (ap_%d < 0)" % i)
        put("            ap_note = 103;", ("below", i))
    put("        ap_held++;")
    for n in STEPS:
        put("        if (ap_held == %d)" % n)
        put("            ap_note = 102;", ("held", n))
    put("    }")
    entries = "\n".join(rows)
    text = deployed(foundry.contract(plan, entries))
    first = text.count("\n", 0, text.index(entries)) + 1
    return text, {what: first + k for what, k in marks}


def lines(folder, name="ap.sol"):
    """{line: hits} of the file `name` in the LCOV reports under `folder`; empty without a report."""
    out = {}
    for base, _, files in os.walk(folder):
        for f in files:
            if not f.endswith((".lcov", "lcov.info")):
                continue
            mine = False
            with open(os.path.join(base, f), encoding="utf-8", errors="replace") as fh:
                for row in fh:
                    if row.startswith("SF:"):
                        mine = os.path.basename(row[3:].strip()) == name
                    m = mine and re.match(r"DA:(\d+),(\d+)", row)
                    if m:
                        out[int(m.group(1))] = out.get(int(m.group(1)), 0) + int(m.group(2))
    return out


def judge(tool, text, func, spec, plan, marks, covered, given, calls, seed=None):
    """The result of one campaign. `given`: the inputs on which the assert failed; `covered`: `lines`."""
    no = lambda why: {"status": "inconclusive", "reason": why}
    edges = limits(plan)
    hit = lambda what: covered.get(marks[what], 0) > 0
    failing = list(given) + [e for i, e in enumerate(edges) if hit(("failed", i))]
    if failing:
        inputs = failing[0]
        seen = foundry.run_given(text, func, spec, inputs)       # which clause, and what was returned
        if seen.get("how") in (foundry.PANIC, foundry.BROKEN):
            what = "ensures clause violated: " + seen["clause"] if seen["clause"] else "the call " + seen["outcome"]
            why = "found by %s; in Foundry's EVM the function %s on this input" % (tool, seen["outcome"])
        elif "how" in seen:
            return no("%s reports a failure on %s that Foundry's EVM does not show (%s)" % (
                tool, json.dumps(inputs), seen["outcome"]))
        else:
            what, why = "a Panic or a violated ensures clause", "found by %s; not replayed (%s)" % (tool, seen["skipped"])
        return {"status": "potential_counterexample", "failures": [{
            "status": "potential_counterexample", "line": None, "inputs": inputs, "what": what, "reason": why}]}
    if not covered:
        return no("%s wrote no line coverage of the generated contract, so it is not known what was run" % tool)
    if not all(hit(("ran", i)) for i in range(len(edges))):
        return no("%s did not run the smallest and largest values of the parameter types" % tool)
    opened = sorted({what[1] for what in marks if what[0] == "open" and hit(what)})
    if opened:
        return no("%s for some generated input, so the contract was not tested as written" % " and ".join(
            {"clause": "an ensures clause has no value in 256 bits",
             "gas": "the call did not finish within %d gas" % foundry.GAS,
             "budget": "the transaction had too little gas"}[k] for k in opened))
    held = max([n for n in STEPS if hit(("held", n))] or [0])
    if held < FEWEST:
        return no("too few generated inputs meet the requires clauses and make the function return: at least %d in one "
                  "sequence of %s's %d calls, and %d are needed. Nothing is claimed" % (held, tool, calls, FEWEST))
    n = len(plan["ensures"])
    without = [plan["params"][i][0] for i in signed(plan) if not hit(("below", i))]
    return {"status": "tested_no_violation", "runs": held, "calls": calls, "seed": seed,
            "translated_contract": {"requires": plan["requires"], "ensures": plan["ensures"]},
            "reason": "%s ran the function on at least %d generated inputs (%d calls, %s, repeats possible) %son which it "
                      "returned: %s, and no call ended in a Panic, also not for the smallest and largest values of the "
                      "parameter types%s; a test, not a proof" % (
                          tool, held, calls, "seed %d" % seed if seed else "no fixed seed",
                          "that met the requires clauses and " if plan["requires"] else "",
                          "every ensures clause held" if n else "there is no ensures clause to check",
                          "; no input with a negative value of %s met the requires clauses and returned" % ", ".join(without)
                          if without else "")}


def argument(text, t):
    """The value of type `t` printed as `text`; ValueError when it is not one."""
    text = str(text).strip()
    v = text == "true" if t == "bool" and text in ("true", "false") else int(text)
    foundry.word(v, t)
    return v


def signature(plan):
    """The signature of the function the fuzzer calls: `uint` and `int` have longer names there."""
    types = [{"uint": "uint256", "int": "int256"}.get(t, t) for _, t in plan["params"]]
    return "ap_Test.ap_contract(%s)" % ",".join(types + ["uint256"] * bool(numbers(plan)))


def write(work, files):
    os.makedirs(os.path.join(work, "home"), exist_ok=True)
    for name, body in files.items():
        with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
            fh.write(body)


def start(cmd, timeout, work, path=()):
    """foundry.launch, without the variables from which a tool would take a node's address or a key."""
    names = [k for k in os.environ if k.endswith("_RPC_URL") or re.match(
        r"(?:ECHIDNA|MEDUSA|CRYTIC|HEVM|ETHERSCAN|SOLC|WEB3|INFURA|MYTHRIL)", k)]
    env = ["env"] + [x for k in names for x in ("-u", k)]
    return foundry.launch(env + ["PATH=" + os.pathsep.join(list(path) + [os.environ.get("PATH", "")])] + cmd, timeout, work)


class Echidna(backends.Backend):
    name, langs, method, adapter = "echidna", ("solidity",), backends.TESTING, True
    executes_code = True
    trust = ("solc (without its optimizer) and Echidna's EVM (hevm), with every failure run again in Foundry's EVM; the "
             "contract as translated to Solidity by AnyProof; pure functions only, called through an added function, with "
             "the contract's constructor not run. A test on generated inputs, not a proof. A revert by require or revert "
             "is the function declining the input")
    install = ("the release archive from github.com/crytic/echidna/releases, and crytic-compile from PyPI in a virtual "
               "environment of its own; echidna, crytic-compile, forge and solc on the PATH")

    def detect(self):
        if not all(backends.find_tool(x) for x in ("echidna", "crytic-compile", "forge", "solc")):
            return None
        return backends._version([backends.find_tool("echidna"), "--version"])

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        made = foundry.prepare(text, func, spec)
        if made is None or isinstance(made, dict):
            return made
        no = lambda why: {"status": "inconclusive", "reason": why}
        unit, plan = made
        if not plan["params"]:
            return no("the function has no parameters, so there is nothing to generate; the method foundry runs it once")
        test, marks = harness(plan)
        calls, limit = int(options.get("calls", CALLS)), options.get("timeout", 180)
        config = {"testMode": "assertion", "testLimit": calls, "seqLen": SEQUENCE, "shrinkLimit": 500, "workers": 1,
                  "seed": SEED, "format": "json", "coverageFormats": ["lcov"], "filterBlacklist": False,
                  "filterFunctions": [signature(plan)], "disableSlither": True, "disableOnchainSources": True,
                  "allContracts": False, "allowFFI": False, "symExec": False, "testMaxGas": TX_GAS, "stopOnFail": True}
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            write(work, {"unit.sol": unit, "ap.sol": test, "echidna.yaml": json.dumps(config)})
            cover = os.path.join(work, "coverage")
            cmd = [backends.find_tool("echidna"), "ap.sol", "--contract", "ap_Test", "--config", "echidna.yaml",
                   "--coverage-dir", cover, "--disable-slither", "--disable-onchain-sources", "--crytic-args",
                   "--solc " + os.path.realpath(backends.find_tool("solc"))]
            try:
                r = start(cmd, limit, work, [os.path.dirname(backends.find_tool("crytic-compile"))])
            except subprocess.TimeoutExpired:
                return no("Echidna timed out after %d seconds" % limit)
            except OSError as e:
                return no("Echidna could not run: %s" % e)
            covered = lines(cover)
        # a setting that Echidna does not know is only a warning there
        ignored = re.search(r"unused option: *(\w+)", r.stdout + r.stderr)
        if ignored:
            return no("this version of Echidna does not know the setting %s, so it did not run as intended" % ignored.group(1))
        said = self.read(r.stdout, plan)
        if said is None:
            return no("Echidna could not compile or run the test: %s" % foundry.complaint(r.stdout[-3000:] + "\n" + r.stderr))
        done = re.findall(r"fuzzing: (\d+)/%d\b" % calls, r.stdout + r.stderr)
        if not said and not (done and int(done[-1]) >= calls):
            return no("Echidna stopped before it had made its %d calls" % calls)
        return judge("Echidna", text, func, spec, plan, marks, covered, said, calls, SEED)

    @staticmethod
    def read(out, plan):
        """The inputs of the calls that failed the assert, or None when there is no result to read."""
        row = next((x for x in reversed(out.split("\n")) if x.startswith("{")), None)
        try:
            data = json.loads(row or "")
            if data["success"] is not True or data["error"] or not data["tests"]:
                return None
            found = []
            for t in data["tests"]:
                if t["status"] in ("fuzzing", "passed") and not t["transactions"]:
                    continue
                last = (t["transactions"] or [])[-1]
                given, extra = last["arguments"], bool(numbers(plan))
                if last["function"] != "ap_contract" or len(given) != len(plan["params"]) + extra:
                    return None
                values = [argument(a, ty) for a, (_, ty) in zip(given, plan["params"])]
                if extra:
                    values = mirrored(values, argument(given[-1], "uint256"), plan)
                found.append({p: v for v, (p, _) in zip(values, plan["params"])})
            return found
        except (ValueError, KeyError, TypeError, IndexError):
            return None


BACKEND = Echidna()
