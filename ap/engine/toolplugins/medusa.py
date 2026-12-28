"""Medusa (Trail of Bits): a coverage-guided fuzzer on go-ethereum's EVM.

The generated contract, the reading of its line coverage and the judgement are those of
toolplugins/echidna.py (see there): one function that runs one input and fails an assert on a Panic or a
false clause, the smallest and largest values of the parameter types run first, and lines of its own that
tell how many runs counted. Medusa also takes constants for its inputs from the source.

Medusa starts the installed solc itself. Forking from a node, cheatcodes, ffi and Slither are switched
off. It has no setting for the seed of its generator: two runs use different inputs. It accepts settings
it does not know without a word; the generated contract therefore checks the one that matters, the gas of
a transaction, and a campaign counts only when Medusa says that it reached the number of calls.
"""
import json
import os
import subprocess
import tempfile

from .. import backends
from . import echidna, foundry

CALLS, SEQUENCE = 10000, 1000


class Medusa(backends.Backend):
    name, langs, method, adapter = "medusa", ("solidity",), backends.TESTING, True
    executes_code = True
    trust = ("solc (without its optimizer) and Medusa's EVM (go-ethereum), with every failure run again in Foundry's EVM; "
             "the contract as translated to Solidity by AnyProof; pure functions only, called through an added function, "
             "with the contract's constructor not run. A test on generated inputs without a fixed seed, not a proof. A "
             "revert by require or revert is the function declining the input")
    install = "the release archive from github.com/crytic/medusa/releases; medusa, forge and solc on the PATH"

    def detect(self):
        if not all(backends.find_tool(x) for x in ("medusa", "forge", "solc")):
            return None
        return backends._version([backends.find_tool("medusa"), "--version"])

    @staticmethod
    def config(plan, calls):
        return {
            "fuzzing": {
                "workers": 1, "workerResetLimit": 50, "timeout": 0, "testLimit": calls, "shrinkLimit": 1000,
                "callSequenceLength": SEQUENCE, "corpusDirectory": "corpus", "coverageEnabled": True,
                "coverageFormats": ["lcov"], "targetContracts": ["ap_Test"], "transactionGasLimit": echidna.TX_GAS,
                "testing": {
                    "stopOnFailedTest": True, "stopOnFailedContractMatching": False, "stopOnNoTests": True,
                    "testAllContracts": False, "testViewMethods": False,
                    "assertionTesting": {"enabled": True, "panicCodeConfig": {"failOnAssertion": True}},
                    "propertyTesting": {"enabled": False}, "optimizationTesting": {"enabled": False},
                    "targetFunctionSignatures": [echidna.signature(plan)]},
                "chainConfig": {"codeSizeCheckDisabled": True, "forkConfig": {"forkModeEnabled": False},
                                "cheatCodes": {"cheatCodesEnabled": False, "enableFFI": False}}},
            "compilation": {"platform": "solc", "platformConfig": {"target": "ap.sol"}},
            "slither": {"useSlither": False}, "logging": {"level": "info", "noColor": True}}

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        made = foundry.prepare(text, func, spec)
        if made is None or isinstance(made, dict):
            return made
        no = lambda why: {"status": "inconclusive", "reason": why}
        unit, plan = made
        if not plan["params"]:
            return no("the function has no parameters, so there is nothing to generate; the method foundry runs it once")
        test, marks = echidna.harness(plan)
        calls, limit = int(options.get("calls", CALLS)), options.get("timeout", 120)
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            echidna.write(work, {"unit.sol": unit, "ap.sol": test, "medusa.json": json.dumps(self.config(plan, calls))})
            try:
                # Medusa starts "solc" by that name
                r = echidna.start([backends.find_tool("medusa"), "fuzz", "--config", "medusa.json", "--no-color"], limit,
                                  work, [os.path.dirname(backends.find_tool("solc"))])
            except subprocess.TimeoutExpired:
                return no("Medusa timed out after %d seconds" % limit)
            except OSError as e:
                return no("Medusa could not run: %s" % e)
            covered = echidna.lines(os.path.join(work, "corpus"))
            given = self.failures(os.path.join(work, "corpus", "test_results"), plan)
        name = "Assertion Test: " + echidna.signature(plan)
        failed, passed = "[FAILED] " + name in r.stdout, "[PASSED] " + name in r.stdout
        if failed == passed or (failed and not given):
            return no("Medusa could not compile or run the test: %s" % foundry.complaint(r.stdout[-3000:] + "\n" + r.stderr))
        if passed and (r.returncode or "Transaction test limit reached" not in r.stdout):
            return no("Medusa stopped before it had made its %d calls" % calls)
        return echidna.judge("Medusa", text, func, spec, plan, marks, covered, given if failed else [], calls)

    @staticmethod
    def failures(folder, plan):
        """The inputs of the last call of every failing sequence, read from its call data."""
        out = []
        for name in sorted(os.listdir(folder)) if os.path.isdir(folder) else []:
            try:
                with open(os.path.join(folder, name), encoding="utf-8") as fh:
                    call = json.load(fh)[-1]["call"]
                data = call["data"][2:]
                extra = bool(echidna.numbers(plan))
                if not call["dataAbiValues"]["methodSignature"].startswith("ap_contract(") or len(data) != 8 + 64 * (
                        len(plan["params"]) + extra):
                    continue
                values = [foundry.unword(data[8 + 64 * i:72 + 64 * i], t) for i, (_, t) in enumerate(plan["params"])]
                if extra:
                    values = echidna.mirrored(values, int(data[-64:], 16), plan)
                inputs = {p: v for v, (p, _) in zip(values, plan["params"])}
                for p, t in plan["params"]:
                    foundry.word(inputs[p], t)
                out.append(inputs)
            except (OSError, ValueError, KeyError, TypeError, IndexError):
                continue
        return out


BACKEND = Medusa()
