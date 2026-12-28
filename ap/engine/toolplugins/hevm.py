"""hevm: symbolic execution of the function's EVM bytecode, for all inputs within a loop bound.

The generated contract is the one of toolplugins/foundry.py, with the code under test deployed by the
constructor (toolplugins/echidna.py), and its test functions are those of toolplugins/halmos.py under
hevm's prefix:

    prove_panic         fails when the call ends in a Panic, whatever its code
    prove_ensures_<k>   fails when ensures clause k is false for the returned value
    prove_evaluates_<k> fails when a clause has no value in 256 bits
    prove_reach         must fail: it shows an input that meets the requires clauses and returns

Two things hevm needs. It looks only at contracts with a public `IS_TEST` and says nothing, with exit code
0, when there is none: here every expected check must be named in the output. And it leaves the length of
the call data symbolic, which gives counterexamples of 2^62 bytes: each check first returns unless the
call data has the length of its arguments, which every real call has.

A pass (`bounded_no_violation`) needs [PASS] for every check but prove_reach, no warning at all in its part
of the output, and a counterexample of prove_reach that hevm ran itself ("validated"). hevm marks a check
that it explored only partly (loop bound, a solver that timed out or answered unknown, an unsupported
operation) with [FAIL] and a warning: that is `inconclusive`. A counterexample is used only when hevm
validated it. Gas is not modelled.
"""
import json
import os
import re
import subprocess
import tempfile

from .. import backends
from . import echidna, foundry, halmos

LOOP, SOLVER_SECONDS = 10, 30
ANSI = re.compile(r"\x1b\[[0-9;]*m")
SWITCH = "    uint256 constant ALL"


class Hevm(backends.Backend):
    name, langs, method, adapter = "hevm", ("solidity",), backends.BOUNDED, True
    trust = ("solc (without its optimizer), hevm's symbolic EVM and the SMT solver Bitwuzla, whose answers are accepted "
             "without a certificate; the contract as translated to Solidity by AnyProof; pure functions only, called "
             "through an added function; loops followed to a fixed bound, so absence of a violation is not a proof; gas is "
             "not modelled. A revert by require or revert is the function declining the input")
    install = ("the static binary from github.com/argotorg/hevm/releases and bitwuzla from "
               "github.com/bitwuzla/bitwuzla/releases; hevm, bitwuzla, forge and solc on the PATH")

    def detect(self):
        if not all(backends.find_tool(x) for x in ("hevm", "bitwuzla", "forge", "solc")):
            return None
        v = backends._version([backends.find_tool("hevm"), "version"])
        s = backends._version([backends.find_tool("bitwuzla"), "--version"])
        return v and s and ("hevm %s; bitwuzla %s" % (v.split(" ")[0], s))[:80]

    @staticmethod
    def contract(plan):
        entries = halmos.Halmos.entries(plan).replace("    function check_", "    function prove_").replace(
            "view {\n", "view {\n        if (msg.data.length != %d) return;\n" % (4 + 32 * len(plan["params"])))
        text = echidna.deployed(foundry.contract(plan, entries, metered=False)).replace('"./unit.sol"', '"../src/unit.sol"')
        return text.replace(SWITCH, "    bool public IS_TEST = true;\n" + SWITCH, 1)

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        made = foundry.prepare(text, func, spec)
        if made is None or isinstance(made, dict):
            return made
        unit, plan = made
        loop, limit = int(options.get("loop", LOOP)), options.get("timeout", 240)
        no = lambda why: {"status": "inconclusive", "reason": why}
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            foundry.project(work, unit, self.contract(plan))
            try:
                r = foundry.launch([backends.find_tool("forge"), "build", "--offline", "--ast", "--threads", "2",
                                    "--root", work], limit, work)
                if r.returncode:
                    return no("the check does not compile: %s" % foundry.complaint(r.stderr + "\n" + r.stdout))
                r = echidna.start([backends.find_tool("hevm"), "test", "--root", work, "--solver", "bitwuzla",
                                   "--num-solvers", "2", "--smt-timeout", str(int(options.get("solver_seconds", SOLVER_SECONDS))),
                                   "--max-iterations", str(loop)], limit, work,
                                  [os.path.dirname(backends.find_tool("bitwuzla"))])
            except subprocess.TimeoutExpired:
                return no("hevm timed out after %d seconds" % limit)
            except OSError as e:
                return no("hevm could not run: %s" % e)
        return self.judge(plan, spec, r, loop)

    @staticmethod
    def read(out, plan):
        """{check: {"pass": bool, "partial": why or None, "warned": bool, "inputs": [validated inputs]}}"""
        got = {}
        for part in re.split(r"(?m)^\s*\[RUNNING\]\s*", ANSI.sub("", out))[1:]:
            name = re.match(r"prove_\w+", part)
            said = re.findall(r"(?m)^\s*\[(PASS|FAIL)\]\s*(prove_\w+)", part)
            if not name or len(said) != 1 or said[0][1] != name.group(0) or name.group(0) in got:
                return {}
            why = re.search(r"only able to partially explore[^\n]*\n\s*([^\n]*)", part)
            inputs = []
            for m in re.finditer(r"Counterexample:\s*\[validated\]\s*\n\s*calldata:\s*prove_\w+\(([^()\n]*)\)", part):
                values = [v for v in m.group(1).split(",") if v.strip()]
                try:
                    if len(values) == len(plan["params"]):
                        inputs.append({p: echidna.argument(v, t) for v, (p, t) in zip(values, plan["params"])})
                except ValueError:
                    pass
            got[name.group(0)] = {"pass": said[0][0] == "PASS", "partial": why and " ".join(why.group(1).split()),
                                  "warned": bool(re.search(r"WARNING|ERROR|[Uu]nsupported|not supported", part)),
                                  "inputs": inputs}
        return got

    def judge(self, plan, spec, r, loop):
        no = lambda why: {"status": "inconclusive", "reason": why}
        n, got = len(plan["ensures"]), self.read(r.stdout, plan)
        proofs = ["prove_panic"] + ["prove_ensures_%d" % k for k in range(n)]
        reads = ["prove_evaluates_%d" % k for k in range(n)] or ["prove_evaluates_requires"]
        if set(got) != set(proofs + reads + ["prove_reach"]):
            return no("hevm did not report every check: %s" % (" ".join((r.stderr or r.stdout).split())[-200:] or "no output"))
        clause = lambda w: spec["ensures"][int(w.rsplit("_", 1)[1])]
        failures = [{"status": "potential_counterexample", "line": None, "inputs": got[w]["inputs"][0],
                     "what": "the call reverts with a Panic (overflow, division by zero, bounds, assert or the like)"
                             if w == "prove_panic" else "ensures clause violated: " + clause(w),
                     "reason": "counterexample of hevm (symbolic EVM), run by hevm itself; not replayed by AnyProof"}
                    for w in proofs if not got[w]["pass"] and got[w]["inputs"]]
        if failures:
            return {"status": "potential_counterexample", "failures": failures}
        opened = []
        for w in proofs + reads:
            what = ("freedom from a Panic" if w == "prove_panic" else "whether every clause can be evaluated" if w in reads
                    else "the ensures clause '%s'" % clause(w))
            if w in reads and got[w]["inputs"]:
                opened.append("a clause has no value in 256 bits on the input %s, so the contract was not checked as "
                              "written" % json.dumps(got[w]["inputs"][0]))
            elif got[w]["partial"]:
                opened.append("%s: hevm explored it only partly (%s)" % (what, got[w]["partial"][:160]))
            elif not got[w]["pass"]:
                opened.append("%s: hevm's counterexample could not be run by hevm itself" % what)
            elif got[w]["warned"]:
                opened.append("%s: hevm warned about it" % what)
        if opened:
            return no("; ".join(dict.fromkeys(opened))[:600])
        if got["prove_reach"]["pass"] or not got["prove_reach"]["inputs"]:
            return no("hevm found no input that meets the requires clauses and on which the function returns")
        return {"status": "bounded_no_violation", "bound": loop, "within": "every path, with loops followed up to %d times; gas is not modelled" % loop,
                "bounds": {"loop": loop, "array_lengths": "none: no parameter has a dynamic length"},
                "translated_contract": {"requires": plan["requires"], "ensures": plan["ensures"]},
                "reason": "hevm explored every path of the function for %s with branching points revisited at most %d times "
                          "(no loop needed more) and found no Panic%s; no parameter has a dynamic length, so no "
                          "array-length bound applies; gas is not modelled; this is not a proof" % (
                              "all inputs that meet the requires clauses" if plan["requires"] else "all inputs", loop,
                              " and no violated ensures clause" if n else "")}


BACKEND = Hevm()
