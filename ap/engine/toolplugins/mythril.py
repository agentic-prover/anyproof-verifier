"""Mythril: a finder of failing inputs for a pure Solidity function.

The unit is the one of toolplugins/foundry.py (the source file with one added function `ap_call` that calls the
function; same clauses). A second function is added beside it, and Mythril explores it on symbolic arguments:

    function ap_check(T a, T b) external view {
        if (!(requires)) return;
        try this.ap_call(a, b) returns (T result) { assert(ensures); }
        catch Panic(uint256) { assert(false); }     // overflow, division by zero, bounds, assert
        catch { }                                   // the function declined the input
    }

Mythril by itself reports only failed asserts of Solidity 0.8 code, hence the `catch`. It reads the runtime
bytecode that the installed solc makes (nothing is downloaded; it is given no node, and no way to the network).

It is a FINDER, not a bounded checker, because it reports no issue on functions with a planted failure and gives
no sign of having left something out. Seen with 0.24.8: `x[a]` with `a` past the end of a fixed array, `-a` for the
smallest int64, and any failure after more loop rounds than its bound. So "no issues" is reported as having found
nothing. An input it gives is a proposal, which AnyProof runs in Foundry's EVM.
"""
import json
import os
import re
import tempfile

from .. import backends
from . import foundry
from .jqwik import last_words, open_, run

MARK = " function ap_call("


class Mythril(backends.Backend):
    name, langs, method, adapter = "mythril", ("solidity",), backends.FINDER, True
    title = "Mythril"
    trust = ("nothing: a failure counts only after AnyProof ran the real function on the proposed input in Foundry's EVM and "
             "it failed. Mythril misses some failures, so finding none is no evidence")
    install = "pip install mythril==0.24.8 in its own virtual environment (Python 3.10), and solc; myth and solc on the PATH"
    SECONDS, LOOP = 60, 20

    def detect(self):
        exe, solc = backends.find_tool("myth"), backends.find_tool("solc")
        if not exe or not solc:
            return None
        with tempfile.TemporaryDirectory() as home:
            r, _ = run([exe, "version"], 60, home, self.environment(home))
        m = re.search(r"Mythril version v?([\d.]+\w*)", r.stdout) if r is not None and r.returncode == 0 else None
        return "Mythril " + m.group(1) if m else None

    @staticmethod
    def environment(home):
        env = {k: v for k, v in foundry.environment(home).items() if not k.startswith(("MYTHRIL_", "INFURA", "PYTHON"))}
        env.update(MYTHRIL_DIR=os.path.join(home, "mythril"), TMPDIR=home)
        for k in ("http_proxy", "https_proxy", "all_proxy"):        # nothing listens there: no request leaves
            env[k] = env[k.upper()] = "http://127.0.0.1:9"
        env.pop("no_proxy", None), env.pop("NO_PROXY", None)
        return env

    @staticmethod
    def harness(text, func, spec):
        """(source, plan), a result, or None as foundry.prepare gives them."""
        made = foundry.prepare(text, func, spec)
        if made is None or isinstance(made, dict):
            return made
        unit, plan = made
        if unit.count(MARK) != 1 or re.search(r"\bap_check\b", text):
            return None
        names = ", ".join(p for p, _ in plan["params"])
        both = lambda clauses: " && ".join("(%s)" % c for c in clauses)
        check = " function ap_check(%s) external view { %stry this.ap_call(%s)%s { %s} catch Panic(uint256) { assert(false); } catch { } } " % (
            ", ".join("%s %s" % (t, p) for p, t in plan["params"]),
            "if (!(%s)) return; " % both(plan["requires"]) if plan["requires"] else "", names,
            " returns (%s result)" % plan["ret"] if plan["ret"] else "",
            "assert(%s); " % both(plan["ensures"]) if plan["ensures"] else "")
        return unit.replace(MARK, check + MARK), plan

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        if lang != "solidity" or not (spec.get("requires") or spec.get("ensures")) or not backends.find_tool("myth"):
            return None
        made = self.harness(text, func, spec)
        if made is None or isinstance(made, dict):
            return made
        unit, plan = made
        if not plan["params"]:
            return None                     # one input: any tester runs it
        limit = int(options.get("seconds", self.SECONDS))
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            env = self.environment(work)
            with open(os.path.join(work, "unit.sol"), "w", encoding="utf-8") as fh:
                fh.write(unit)
            # "paris": the newest instruction set that Mythril 0.24.8 knows in full
            r, why = run([backends.find_tool("solc"), "--combined-json", "bin-runtime,hashes", "--evm-version", "paris", "unit.sol"],
                         120, work, env)
            try:
                code = json.loads(r.stdout)["contracts"]["unit.sol:" + plan["target"]]
                selector = next(h for s, h in code["hashes"].items() if s.startswith("ap_check("))
                if not re.fullmatch(r"[0-9a-f]+", code["bin-runtime"]):
                    return open_("Mythril was not asked: the contract is abstract or needs a library to be linked")
            except (AttributeError, KeyError, ValueError, StopIteration, TypeError):
                return open_("solc could not compile the check for Mythril: %s" % (why or foundry.complaint(r.stderr)))
            with open(os.path.join(work, "code.hex"), "w", encoding="utf-8") as fh:
                fh.write(code["bin-runtime"])
            r, why = run([backends.find_tool("myth"), "analyze", "-f", "code.hex", "--bin-runtime", "-t", "1", "-m", "Exceptions",
                          "-b", str(int(options.get("loop", self.LOOP))), "-o", "json", "--execution-timeout", str(limit),
                          "--no-onchain-data"], limit + 60, work, env)
        if r is None:
            return open_("the Mythril run %s" % why)
        try:
            said = json.loads(r.stdout.strip().split("\n")[-1])
            issues, done = said["issues"], said["success"] is True and not said["error"]
            if not isinstance(issues, list) or r.returncode not in (0, 1):
                raise ValueError
        except (ValueError, KeyError, TypeError):
            return open_("Mythril ended without a result: %s" % last_words(r))
        failures = []
        for issue in issues:
            inputs = self.inputs(issue, selector, plan)
            if inputs is not None and all(inputs != f["inputs"] for f in failures):
                failures.append({"status": "potential_counterexample", "line": None, "inputs": inputs,
                                 "what": "an ensures clause is false, or the call reverts with a Panic",
                                 "reason": "reported by Mythril, which is sometimes wrong; not replayed by AnyProof"})
        if failures:
            return {"status": "potential_counterexample", "failures": failures[:12]}
        if not done:
            return open_("Mythril stopped with an error: %s" % str(said["error"])[:200])
        return backends.nothing_found(self.title)

    @staticmethod
    def inputs(issue, selector, plan):
        """The arguments in the last call of an issue, or None when it is not a call of ap_check with proper values."""
        try:
            data = issue["tx_sequence"]["steps"][-1]["input"]
        except (KeyError, IndexError, TypeError):
            return None
        body = data[10:]
        if issue.get("swc-id") != "110" or data[:10] != "0x" + selector or len(body) < 64 * len(plan["params"]):
            return None
        out = {}
        try:
            for i, (p, t) in enumerate(plan["params"]):
                out[p] = foundry.unword(body[64 * i:64 * i + 64], t)
                if foundry.word(out[p], t) != body[64 * i:64 * i + 64]:
                    return None
        except ValueError:
            return None
        return out


BACKEND = Mythril()
