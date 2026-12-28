"""Kontrol: a proof about the function's EVM bytecode in the K framework's semantics of the EVM (KEVM).

What is proved. The source file is prepared as for Foundry (toolplugins/foundry.py: one added function `ap_call`
that calls the real one; the same clauses, the same refusals). A second file holds a contract that inherits
the user's and has one function, which Kontrol runs on symbolic arguments:

    function prove_contract(T ap_0, ...) public view {
        if (!ap_pre(ap_0, ...)) return;                           // the requires clauses
        try this.ap_call(ap_0, ...) returns (T ap_r) { assert(ap_post(ap_0, ..., ap_r)); }     // the ensures clauses
        catch Panic(uint256) { assert(false); }
        catch (bytes memory ap_why) { assert(ap_why.length > 0); }
    }

A run of it that reverts for any reason fails the proof. So it also fails when a clause has no value in 256 bits
(its own checked arithmetic reverts). A revert of the function with data (`require(c, "text")`, a custom
error) is the function declining the input. A revert without data (`require(c)`) cannot be told from
a call that ended because its stack was full, as endless recursion does: it fails the proof.

Why a pass is a proof. Kontrol is run without --bmc-depth: loops are followed until they end on every path, however
often that is; a loop whose length depends on an unbounded argument does not finish, and the time limit makes that
`inconclusive`. A pass needs exit status 0, exactly one line PROOF PASSED naming the function, and, in the proof that
Kontrol wrote, `admitted` false, no bounded nodes and no subproofs. Arguments have value types only, so nothing
bounds a length. Only the definition KONTROL-BASE is used: neither the keccak nor the auxiliary
lemmas. Gas is infinite in this proof.

Whether the contract says anything. The proof also passes when no input meets the requires clauses. So Foundry's
fuzzer first runs the same contract on concrete inputs, and there must be some on which the function returned
and every clause held. If it finds a failing input instead, that input is returned and Kontrol is not run.

Kontrol sends usage data to its maker unless KPROFILE_TELEMETRY_DISABLED is "true"; it is set for every run here.
"""
import glob
import json
import os
import re
import signal
import subprocess
import tempfile

from .. import procs, backends
from . import foundry

SECONDS, RUNS = 600, 256
TEST = "ap_Test.prove_contract"
ANSI = re.compile(r"\x1b\[[0-9;]*m")
FORGE = ["build", "--offline", "--build-info", "--threads", "2", "--extra-output", "storageLayout", "evm.bytecode.generatedSources",
         "evm.deployedBytecode.generatedSources", "--root", "."]


def places():
    """(the program, the compiled definition KONTROL-BASE), or None."""
    exe = backends.find_tool("kontrol")
    base = os.environ.get("ANYPROOF_TOOLS") or os.path.join(os.path.expanduser("~"), ".anyproof", "tools")
    near = os.path.join(base, "kontrol", "bin", "kontrol")
    exe = exe or (near if os.access(near, os.X_OK) else None)
    if not exe:
        return None
    root = os.path.dirname(os.path.dirname(os.path.realpath(exe)))
    found = [os.environ.get("ANYPROOF_KONTROL_DEFINITION")] + sorted(glob.glob(os.path.join(root, "cache", "kdist-*", "kontrol", "base")))
    held = next((d for d in found if d and os.path.isfile(os.path.join(d, "definition.kore"))), None)
    return (exe, os.path.realpath(held)) if held else None


def quiet(home):
    env = foundry.environment(home)
    env.update(KPROFILE_TELEMETRY_DISABLED="true", TMPDIR=home, LANG="C.UTF-8")
    return env


def contract(plan):
    params = plan["params"]
    named = ", ".join("%s %s" % (t, p) for p, t in params)
    own = ", ".join("%s ap_%d" % (t, i) for i, (_, t) in enumerate(params))
    args = ", ".join("ap_%d" % i for i in range(len(params)))
    ret = plan["ret"]
    both = lambda clauses: " && ".join("(%s)" % c for c in clauses) or "true"
    return """// SPDX-License-Identifier: UNLICENSED
pragma solidity >=0.8.0;
import {%s as ap_Target} from "../src/unit.sol";

contract ap_Test is ap_Target {
    function ap_pre(%s) internal pure returns (bool) { return %s; }
    function ap_post(%s) internal pure returns (bool) { return %s; }

    function prove_contract(%s) public view {
        if (!ap_pre(%s)) return;
        try this.ap_call(%s)%s { assert(ap_post(%s)); }
        catch Panic(uint256) { assert(false); }
        catch (bytes memory ap_why) { assert(ap_why.length > 0); }
    }
}
""" % (plan["target"], named, both(plan["requires"]), ", ".join(filter(None, [named, ret and "%s result" % ret])),
       both(plan["ensures"]), own, args, args, " returns (%s ap_r)" % ret if ret else "",
       ", ".join(filter(None, [args, ret and "ap_r"])))


def group(cmd, seconds, work):
    """The finished process, or None after the time limit; the servers and solvers the tool started end with it."""
    with procs.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, text=True, errors="replace",
                     cwd=work, env=quiet(os.path.join(work, "home")), start_new_session=True, limit=seconds) as p:
        try:
            out, _ = p.communicate(timeout=seconds)
        except subprocess.TimeoutExpired:
            out = None
        finally:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except OSError:
                pass
    return None if out is None else subprocess.CompletedProcess(cmd, p.returncode, out, "")


class Kontrol(backends.Backend):
    name, langs, method, adapter = "kontrol", ("solidity",), backends.DEDUCTIVE, True
    trust = ("solc (without its optimizer), KEVM (the K semantics of the EVM with its simplification rules), K's Haskell backend "
             "and booster, Kontrol, and Z3's answers, accepted without a certificate; the contract as translated to Solidity by "
             "AnyProof; pure functions only, called through an added function. Gas is infinite in the proof, so that a call "
             "fits in a block's gas is not covered. A revert with data is the function declining the input")
    install = ("the layers of the official image docker.io/runtimeverificationinc/kontrol unpacked under $ANYPROOF_TOOLS/kontrol "
               "with a start script (no container is run), or Kontrol from kup; forge and solc on the PATH")

    def detect(self):
        found = places()
        if not found or not backends.find_tool("forge") or not backends.find_tool("solc"):
            return None
        with tempfile.TemporaryDirectory() as home:
            try:
                r = procs.call([found[0], "version"], 60, text=True, cwd=home, env=quiet(home))
            except (OSError, subprocess.TimeoutExpired):
                return None
        m = re.search(r"version:?\s*(\d[\w.]*)", r.stdout)
        return "Kontrol " + m.group(1) if r.returncode == 0 and m else None

    def check(self, text, lang, func, spec, options):
        found, spec = places(), spec or {}
        if lang != "solidity" or not found or any(v for k, v in spec.items() if k not in ("requires", "ensures")):
            return None
        made = foundry.prepare(text, func, spec)
        if made is None or isinstance(made, dict):
            return made
        unit, plan = made
        no = lambda why: {"status": "inconclusive", "reason": why}
        if not plan["params"]:
            return no("not proved: the function has no parameters, so there is one input, and running it once decides it")
        m = re.search(r"\b(?:setUp|IS_TEST|kevm|vm)\b", text)
        if m:
            return no("not proved: the file uses the name %s, which has a meaning of its own for Kontrol" % m.group(0))
        first = foundry.BACKEND.check(text, lang, func, spec, {"runs": RUNS})
        if not first or first["status"] != "tested_no_violation":
            if first and first["status"] == "potential_counterexample":
                return dict(first, reason="found by Foundry's fuzzer while looking for an input that meets the requires clauses; "
                                          "Kontrol was not run")
            return no("not proved: no input was found on which the requires clauses hold, the function returns and every clause has "
                      "a value, so a proof might say nothing (%s)" % (first or {}).get("reason", "Foundry does not apply"))
        seconds = int(options.get("timeout", SECONDS))
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            foundry.project(work, unit, contract(plan))
            try:
                r = foundry.launch([backends.find_tool("forge")] + FORGE, 120, work)
                if r.returncode:
                    return no("the check does not compile: %s" % foundry.complaint(r.stderr + "\n" + r.stdout))
                os.symlink(found[1], os.path.join(work, "out", "kompiled"))
                r = group([found[0], "prove", "--foundry-project-root", ".", "--match-test", TEST, "--hide-status-bar",
                           "--no-log-rewrites", "--workers", "1"], seconds, work)
            except subprocess.TimeoutExpired:
                return no("forge did not compile the check in 120 seconds")
            except OSError as e:
                return no("Kontrol could not run: %s" % e)
            if r is None:
                return no("Kontrol did not finish in %d seconds (a loop or recursion whose length depends on an argument never "
                          "does)" % seconds)
            proof = self.proof(work)
        return self.judge(plan, first, ANSI.sub("", r.stdout), r.returncode, proof)

    @staticmethod
    def proof(work):
        """The one proof about prove_contract that Kontrol wrote, or {}."""
        got = [p for p in glob.glob(os.path.join(glob.escape(work), "out", "proofs", "*", "proof.json")) if "prove_contract(" in p]
        try:
            with open(got[0] if len(got) == 1 else "", encoding="utf-8") as fh:
                return json.load(fh)
        except (OSError, ValueError):
            return {}

    @staticmethod
    def judge(plan, first, said, code, proof):
        no = lambda why: {"status": "inconclusive", "reason": why}
        said = said.replace("\n", " ")
        ends = re.findall(r"PROOF (PASSED|FAILED)\W+(\S+?ap_Test\.prove_contract\()", said)
        if len(ends) != 1:
            return no("Kontrol ended without an answer about the contract (exit status %d): %s" % (code, " ".join(said.split())[-300:]))
        if ends[0][0] == "FAILED" or code:
            why = re.search(r"Failure reason:\s*(.{0,200})", said)
            return no("Kontrol could not prove the contract%s. A failed proof is not a counterexample" % (
                ": " + " ".join(why.group(1).split()) if why else ""))
        if proof.get("type") != "APRProof" or proof.get("admitted") is not False or proof.get("bounded") != [] or proof.get(
                "subproof_ids") != [] or proof.get("node_refutations") != {}:
            return no("Kontrol reports a pass, but the proof it wrote is bounded, admitted or rests on other proofs")
        n = len(plan["ensures"])
        claim = "for every input that meets the requires clauses the call ends, without a Panic (overflow, division by zero, bounds, " \
                "assert or the like), and either returns%s or reverts with data, which is the function declining the input. Gas is not " \
                "covered" % (" with every ensures clause true" if n else "")
        return {"status": "tool_proved", "claim": claim, "translated_contract": {"requires": plan["requires"], "ensures": plan["ensures"]},
                "reason": "Kontrol proved on the compiled bytecode, all paths explored and no loop bound set: %s. The contract is not "
                          "empty: Foundry ran the function on %d inputs that meet it" % (claim, first["runs"])}


BACKEND = Kontrol()
