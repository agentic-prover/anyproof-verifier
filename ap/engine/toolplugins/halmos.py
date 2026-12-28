"""Halmos: symbolic execution of the function's EVM bytecode, for all inputs within a loop bound.

The generated contract is the one of toolplugins/foundry.py (same added function, same clauses, same
reading of a revert). Its functions, each run by Halmos on symbolic arguments:

    check_panic         fails when the call ends in a Panic, whatever its code
    check_ensures_<k>   fails when ensures clause k is false for the returned value
    check_evaluates     fails when a clause has no value in 256 bits
    check_reach         fails when an input meets the requires clauses and the function returns; it must
                        fail, otherwise nothing was checked

Panics. By default Halmos counts only Panic(0x01), a failed assert, as a failure: overflow, division by zero
and an index out of bounds are silently treated as reverts. The option --panic-error-codes would be
about a test function's own end. Here the function is called from the test, which reads the Panic
selector of the call's return data itself and then fails its own assert, so every code counts.

A pass (`bounded_no_violation`) needs all of this from Halmos's JSON result and output: every check but
check_reach passed; no loop hit the bound of LOOP unrollings; no path is stuck; no solver timeout,
unknown or error; no warning at all about those checks; and check_reach found a real input. Anything
else is `inconclusive`, unless a check failed with a counterexample that Halmos calls valid. Halmos
does not count gas: a function that needs more gas than a block has is not noticed.
"""
import json
import os
import re
import subprocess
import tempfile

from .. import procs, backends
from . import foundry

LOOP, SOLVER_SECONDS = 8, 30
PASS, FAIL = 0, 1
ENDS = {2: "the solver timed out or answered unknown", 3: "a path could not be executed to its end",
        4: "every path reverted", 5: "Halmos or its solver failed"}
NOISE = re.compile(r"check_reach\b")


class Halmos(backends.Backend):
    name, langs, method, adapter = "halmos", ("solidity",), backends.BOUNDED, True
    trust = ("solc (without its optimizer), Halmos's symbolic EVM and its SMT solver (yices), whose answers are accepted "
             "without a certificate; the contract as translated to Solidity by AnyProof; pure functions only, called "
             "through an added function; loops unrolled to a fixed bound, so absence of a violation is not a proof; "
             "gas is not modelled. A revert by require or revert is the function declining the input")
    install = ("pip install halmos in its own virtual environment; forge from github.com/foundry-rs/foundry/releases "
               "and solc on the PATH")

    def detect(self):
        exe = backends.find_tool("halmos")
        if not exe or not backends.find_tool("forge") or not backends.find_tool("solc"):
            return None
        with tempfile.TemporaryDirectory() as home:
            try:
                r = procs.call([exe, "--version"], capture_output=True, text=True, timeout=60, cwd=home,
                                   env=foundry.environment(home))
            except (OSError, subprocess.TimeoutExpired):
                return None
        return r.stdout.strip().split("\n")[0][:80] or None if r.returncode == 0 else None

    @staticmethod
    def entries(plan):
        params, encoded = foundry.arguments(plan)
        row = """    function check_%s(%s) public view {
        (uint256 how, , ) = ap_run(%s, %s);
        assert(%s);
    }"""
        out = [row % ("panic", params, encoded, "ALL - 1", "how != %d" % foundry.PANIC)]
        out += [row % ("ensures_%d" % k, params, encoded, k, "how != %d" % foundry.BROKEN)
                for k in range(len(plan["ensures"]))]
        # each clause on its own: a false clause before it must not hide one without a value
        out += [row % ("evaluates_%d" % k, params, encoded, k, "how != %d && how != %d" % (
            foundry.UNREAD, foundry.UNREAD_REQUIRES)) for k in range(len(plan["ensures"]))]
        if not plan["ensures"]:
            out.append(row % ("evaluates_requires", params, encoded, "ALL - 1", "how != %d" % foundry.UNREAD_REQUIRES))
        out.append(row % ("reach", params, encoded, "ALL - 1", "how != %d" % foundry.HELD))
        return "\n".join(out)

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
            foundry.project(work, unit, foundry.contract(plan, self.entries(plan), metered=False))
            cmd = [backends.find_tool("halmos"), "--root", work, "--contract", "ap_Test", "--function", "check_",
                   "--loop", str(loop), "--width", "0", "--depth", "0", "--solver", "yices",
                   "--solver-timeout-assertion", "%ds" % int(options.get("solver_seconds", SOLVER_SECONDS)),
                   "--solver-threads", "4", "--no-status", "--json-output", os.path.join(work, "result.json")]
            try:
                r = foundry.launch(cmd, limit, work)
            except subprocess.TimeoutExpired:
                return no("Halmos timed out after %d seconds" % limit)
            except OSError as e:
                return no("Halmos could not run: %s" % e)
            try:
                with open(os.path.join(work, "result.json"), encoding="utf-8") as fh:
                    suites = json.load(fh)["test_results"]
                got = {t["name"].split("(")[0]: t for s in suites.values() for t in s}
            except (OSError, ValueError, KeyError, TypeError, AttributeError):
                return no("Halmos could not compile or run the check: %s" % foundry.complaint(r.stdout + "\n" + r.stderr))
        return self.judge(plan, spec, got, r.stdout + "\n" + r.stderr, loop)

    @staticmethod
    def inputs(test, plan):
        """The arguments in Halmos's model, or None. An argument the model leaves out may be anything: 0."""
        for m in test.get("models") or []:
            model = m.get("model") or {}
            if not m.get("is_valid") or not isinstance(model, dict):
                continue
            out = {}
            for i, (p, t) in enumerate(plan["params"]):
                hit = next((v for k, v in model.items() if re.match(r"p_ap_%d_" % i, k)), None)
                value = hit.get("value") if isinstance(hit, dict) else 0 if hit is None else None
                if not isinstance(value, int):
                    return None
                out[p] = foundry.unword("%064x" % value, t)
                try:
                    foundry.word(out[p], t)
                except ValueError:
                    return None
            return out
        return None

    def judge(self, plan, spec, got, said, loop):
        no = lambda why: {"status": "inconclusive", "reason": why}
        n = len(plan["ensures"])
        wanted = ["check_panic"] + ["check_ensures_%d" % k for k in range(n)] + (
            ["check_evaluates_%d" % k for k in range(n)] or ["check_evaluates_requires"])
        if any(w not in got for w in wanted + ["check_reach"]):
            return no("Halmos did not report every check")
        valid = lambda t: any(m.get("is_valid") for m in t.get("models") or [])
        failures = []
        for w in wanted[:n + 1]:
            if got[w]["exitcode"] == FAIL and valid(got[w]):
                failures.append({"status": "potential_counterexample", "line": None, "inputs": self.inputs(got[w], plan),
                                 "what": "the call reverts with a Panic (overflow, division by zero, bounds, assert or the "
                                         "like)" if w == "check_panic" else "ensures clause violated: " +
                                 spec["ensures"][int(w.rsplit("_", 1)[1])],
                                 "reason": "counterexample of Halmos (symbolic EVM); not replayed by AnyProof"})
        if failures:
            return {"status": "potential_counterexample", "failures": failures}
        opened = []
        for w in wanted:
            t = got[w]
            what = ("freedom from a Panic" if w == "check_panic" else "whether every requires clause can be evaluated"
                    if w == "check_evaluates_requires" else "%s '%s'" % (
                        "the ensures clause" if "ensures" in w else "whether every requires clause can be evaluated, and",
                        spec["ensures"][int(w.rsplit("_", 1)[1])]))
            if t["exitcode"] == FAIL and "evaluates" in w and valid(t):
                opened.append("a requires clause%s has no value in 256 bits on the input %s, so the contract was not "
                              "checked as written" % (" or the ensures clause '%s'" % spec["ensures"][int(
                                  w.rsplit("_", 1)[1])] if n else "", json.dumps(self.inputs(t, plan))))
            elif t["exitcode"] == FAIL:
                opened.append("%s: Halmos's counterexample may be invalid (it depends on an abstraction)" % what)
            elif t["exitcode"] != PASS:
                opened.append("%s: %s" % (what, ENDS.get(t["exitcode"], "Halmos did not decide it")))
            elif t.get("num_bounded_loops") != 0:
                opened.append("a loop needs more than %d unrollings, so not every path was explored" % loop)
            elif not t.get("num_paths") or t["num_paths"][2]:
                opened.append("%s: not every path was executed to its end" % what)
        if opened:
            return no("; ".join(dict.fromkeys(opened))[:600])
        noise = [x.strip() for x in said.split("\n") if re.match(r"\s*(WARNING|ERROR|CRITICAL)\b", x) and not NOISE.search(x)]
        if got["check_reach"]["exitcode"] != FAIL or not valid(got["check_reach"]):
            return no("Halmos found no input that meets the requires clauses and on which the function returns")
        if noise:
            return no("Halmos warned: %s" % noise[0][:200])
        return {"status": "bounded_no_violation", "bound": loop, "within": "every path, with loops unrolled up to %d times; gas is not modelled" % loop,
                "bounds": {"loop": loop, "array_lengths": "none: no parameter has a dynamic length"},
                "paths": sum(got[w]["num_paths"][0] for w in wanted),
                "translated_contract": {"requires": plan["requires"], "ensures": plan["ensures"]},
                "reason": "Halmos explored every path of the function for %s with loops unrolled at most %d times (no "
                          "loop needed more) and found no Panic%s; no parameter has a dynamic length, so no array-length "
                          "bound applies; gas is not modelled; this is not a proof" % (
                              "all inputs that meet the requires clauses" if plan["requires"] else "all inputs", loop,
                              " and no violated ensures clause" if n else "")}


BACKEND = Halmos()
