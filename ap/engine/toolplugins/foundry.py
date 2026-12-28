"""Foundry's fuzzer (`forge test`): the real function, compiled by solc, run in an EVM on generated inputs.

What is run. The source file is kept as it is, with one function added on the line of the contract's
closing brace (or in a new contract at the end, for a free function or a library function):

    function ap_call(T a, T b) external pure returns (T) { return f(a, b); }

A generated test contract puts the contract's runtime code at a fixed address (its constructor is not
run: a pure function cannot depend on it) and, for one input,

    1. evaluates the requires clauses in order; an input that does not meet them is rejected;
    2. calls ap_call with 30,000,000 gas and reads how the call ended;
    3. evaluates every ensures clause on the arguments and the returned value;
    4. reverts with a marker error (ap_Panic(code), ap_Broken(clause, result)) when something failed.

The clauses are the ones toolplugins/solc_smtchecker.py uses (printed by langplugins/solidity.py), so
the functions refused there are refused here for the same reasons. Each clause is evaluated in a call
of its own: a clause whose 256-bit value overflows does not look like a failure of the function.

How a run counts. As in solc_smtchecker.py: a Panic (checked arithmetic, division by zero, index out of
bounds, enum conversion, memory, assert) is a failure; any other revert is the function declining the
input, about which nothing is claimed. A call that used all its gas is neither. The number reported is
exactly the number of generated inputs that met the requires clauses, on which the function returned
and every ensures clause was evaluated; every other input is given to `vm.assume(false)`. Forge gives up
after REJECTS such inputs, and that is reported as inconclusive. A second fuzz test looks for inputs
on which an ensures clause cannot be evaluated or the gas runs out: one such input also makes
the result inconclusive. Inputs may repeat: the number counts runs, not distinct inputs.

`confirm(text, name, spec, inputs)` runs one given input on the real function the same way.
"""
import json
import os
import re
import signal
import subprocess
import tempfile

from .. import procs, backends
from ..langplugins import solidity as plug
from . import solc_smtchecker

RUNS, REJECTS, SEED, GAS = 2000, 200000, "0x616e7970726f6f66", 30000000
VM = "0x7109709ECfa91a80626fF3989D68f67F5b1DD12D"       # where forge and halmos listen for cheatcodes
# how one input ended, as numbered in the generated contract
NOT_MET, DECLINED, HELD, PANIC, BROKEN, UNREAD, GAS_OUT, UNREAD_REQUIRES = range(8)
PANICS = {0x01: "a failed assert", 0x11: "arithmetic overflow or underflow", 0x12: "division or modulo by zero",
          0x21: "a conversion to an enum out of range", 0x22: "a badly encoded storage byte array",
          0x31: "pop of an empty array", 0x32: "index out of bounds", 0x41: "too much memory allocated",
          0x51: "a call of an uninitialised function value"}
# allowed in a pure function, but the value depends on how the function was called, not on its arguments
OUTSIDE = re.compile(r"\bmsg\s*\.\s*(?:data|sig)\b|\b(?:calldataload|calldatasize|calldatacopy|codesize|codecopy|"
                     r"returndatasize|returndatacopy|gas|gasleft|pc|invalid)\s*\(")


def panic(code):
    return "Panic(0x%02x): %s" % (code, PANICS.get(code, "a failure raised by the language"))


def word(v, t):
    """The 32-byte ABI word of value `v` of type `t`, or ValueError when it is not a value of it."""
    if t == "bool":
        if v not in (0, 1):
            raise ValueError(v)
        return "%064x" % int(v)
    signed, bits = plug.int_type(t)
    if isinstance(v, bool) or not isinstance(v, int) or not (
            -(1 << bits - 1) <= v < 1 << bits - 1 if signed else 0 <= v < 1 << bits):
        raise ValueError(v)
    return "%064x" % (v % (1 << 256))


def unword(text, t):
    """The value of type `t` in a 64-digit word."""
    v = int(text, 16)
    if t == "bool":
        return bool(v)
    signed, _ = plug.int_type(t)
    return v - (1 << 256) if signed and v >> 255 else v


def prepare(text, func, spec):
    """(unit text, plan), or a result dict, or None when a clause cannot be stated exactly."""
    spec = spec or {}
    if spec.get("raises"):
        return None              # what a revert means is then part of the contract: not stated here
    made = solc_smtchecker.BACKEND.harness(text, func, spec)
    if made is None or isinstance(made, dict):
        return made
    plan = made[1]
    spans, _, _ = solc_smtchecker.BACKEND.reach(text, plan["quiet"], plan["fn"])      # the code it may call
    m = next(filter(None, (OUTSIDE.search(plan["quiet"][a:b]) for a, b in spans)), None)
    if m:
        return {"status": "inconclusive", "reason": "not run: the code uses %s, whose value depends on how the "
                                                    "function is called and not only on its arguments" % m.group(0).strip()}
    norm = lambda t: " ".join(t.split())
    sol, params = plan["fn"]["solidity"], [(p, norm(t)) for p, t in plan["params"]]
    ret = norm(sol["returns"][0][0]) if sol["returns"] else None
    unit = sol["unit"]
    inside = unit and unit["kind"] == "contract"
    call = "%s(%s);" % (sol["plain"] if inside or not unit else "%s.%s" % (unit["name"], sol["plain"]),
                        ", ".join("ap_%d" % i for i in range(len(params))))
    wrap = " function ap_call(%s) external pure%s { %s%s } " % (
        ", ".join("%s ap_%d" % (t, i) for i, (_, t) in enumerate(params)), " returns (%s)" % ret if ret else "",
        "return " if ret else "", call)
    source = (text[:unit["close"]] + wrap + text[unit["close"]:] if inside
              else text + "\ncontract ap_Harness {" + wrap + "}\n")
    return source, {"target": unit["name"] if inside else "ap_Harness", "params": params, "ret": ret,
                    "requires": plan["requires"], "ensures": plan["ensures"]}


def contract(plan, entries, metered=True):
    """The generated test file. `entries` is the text of its test functions, which call
    ap_run(encoded arguments, clause) -> (how it ended, clause or Panic code, returned bytes); clause
    is the one ensures clause to evaluate, or ALL. `metered`: give the call a gas limit and
    tell a call that used it up from a revert (Halmos does not count gas)."""
    names = lambda more: ", ".join("%s %s" % (t, p) for p, t in plan["params"] + more)
    result = [("result", plan["ret"])] if plan["ret"] else []
    rows = ["    function ap_requires_%d(%s) external pure returns (bool) { return %s; }" % (k, names([]), c)
            for k, c in enumerate(plan["requires"])]
    rows += ["    function ap_ensures_%d(%s) external pure returns (bool) { return %s; }" % (k, names(result), c)
             for k, c in enumerate(plan["ensures"])]
    req = "".join("""
        said = ap_ask(this.ap_requires_%d.selector, a);
        if (said != 1) return (said == 0 ? %d : %d, %d, "");""" % (k, NOT_MET, UNREAD_REQUIRES, k)
                  for k in range(len(plan["requires"])))
    ens = "".join("""
        if (which == %d || which == ALL) {
            said = ap_ask(this.ap_ensures_%d.selector, abi.encodePacked(a, out));
            if (said == 0) return (%d, %d, out);
            if (said == 2) { how = %d; k = %d; }
        }""" % (k, k, BROKEN, k, UNREAD, k) for k in range(len(plan["ensures"])))
    return """// SPDX-License-Identifier: UNLICENSED
pragma solidity >=0.8.0;
import {%s as ap_Target} from "../src/unit.sol";

interface ap_Vm { function assume(bool) external pure; function etch(address, bytes calldata) external; }

contract ap_Test {
    ap_Vm constant ap_vm = ap_Vm(%s);
    address constant ap_at = address(uint160(0xa9a9a9a9));
    uint256 constant ALL = type(uint256).max;
    error ap_Panic(uint256 code);
    error ap_Broken(uint256 clause, bytes result);
    error ap_Open(uint256 how, uint256 clause);
    error ap_Given(uint256 how, uint256 k, bytes result);

    function setUp() public { ap_vm.etch(ap_at, type(ap_Target).runtimeCode); }

%s

    // 1 true, 0 false, 2 the clause has no value in 256 bits
    function ap_ask(bytes4 selector, bytes memory a) internal view returns (uint256) {
        (bool ok, bytes memory out) = address(this).staticcall(abi.encodePacked(selector, a));
        if (!ok) return 2;
        return abi.decode(out, (bool)) ? 1 : 0;
    }

    function ap_run(bytes memory a, uint256 which) internal view returns (uint256 how, uint256 k, bytes memory out) {
        uint256 said;
        bool ok;%s
        %s(ok, out) = ap_at.staticcall%s(abi.encodePacked(ap_Target.ap_call.selector, a));
        if (!ok) {
            if (out.length == 36 && bytes4(out) == 0x4e487b71) {
                assembly { k := mload(add(out, 36)) }
                return (%d, k, "");
            }%s
            return (%d, 0, "");
        }
        how = %d;%s
        which; said;
    }

%s
}
""" % (plan["target"], VM, "\n".join(rows), req, "said = gasleft();\n        " if metered else "",
       "{gas: %d}" % GAS if metered else "", PANIC,
       "\n            if (out.length == 0 && said - gasleft() >= %d) return (%d, 0, \"\");" % (GAS, GAS_OUT)
       if metered else "", DECLINED, HELD, ens, entries)


def arguments(plan):
    """(parameter list, encoded arguments) of a test function, with names of our own."""
    n = range(len(plan["params"]))
    return (", ".join("%s ap_%d" % (plan["params"][i][1], i) for i in n),
            "abi.encode(%s)" % ", ".join("ap_%d" % i for i in n) if n else '""')


def environment(home):
    """No configuration from outside, and nothing written to the user's home."""
    env = {k: v for k, v in os.environ.items() if not k.startswith(("FOUNDRY_", "DAPP_", "HALMOS_", "ETH_"))}
    env.update(HOME=home, XDG_CONFIG_HOME=os.path.join(home, "config"), XDG_CACHE_HOME=os.path.join(home, "cache"),
               XDG_DATA_HOME=os.path.join(home, "data"), NO_COLOR="1", FOUNDRY_DISABLE_NIGHTLY_WARNING="1")
    return env


def project(work, unit, test, runs=RUNS, rejects=REJECTS):
    """The forge project in `work`. The compiler is the installed solc; nothing is downloaded."""
    for d in ("src", "test", "home"):
        os.makedirs(os.path.join(work, d), exist_ok=True)
    config = """[profile.default]
src = "src"
test = "test"
out = "out"
cache_path = "cache"
libs = []
solc = %s
offline = true
auto_detect_solc = false
auto_detect_remappings = false
optimizer = false
ffi = false
fs_permissions = []
[profile.default.fuzz]
runs = %d
max_test_rejects = %d
seed = "%s"
failure_persist_dir = "cache/fuzz"
""" % (json.dumps(os.path.realpath(backends.find_tool("solc"))), runs, rejects, SEED)
    for name, body in (("foundry.toml", config), (os.path.join("src", "unit.sol"), unit),
                       (os.path.join("test", "ap.t.sol"), test)):
        with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
            fh.write(body)


def complaint(text):
    """The first compiler error in a tool's output, in one line."""
    m = re.search(r"Error \(\d+\):[^\n]*", text) or re.search(r"Error: (?!Compiler run failed)[^\n]*", text)
    return " ".join((m.group(0) if m else text.strip()[-200:]).split())[:220]


def launch(cmd, timeout, work):
    """subprocess.run in a process group of its own, so that after a timeout the compiler and the solvers
    the tool started are stopped as well."""
    env = environment(os.path.join(work, "home"))
    env.update(PATH=os.path.dirname(backends.find_tool("forge")) + os.pathsep + env.get("PATH", ""),
               TMPDIR=os.path.join(work, "home"))
    with procs.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, text=True,
                          cwd=work, env=env, start_new_session=True) as p:
        try:
            out, err = p.communicate(timeout=timeout)
        except BaseException:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except OSError:
                pass
            raise
    return subprocess.CompletedProcess(cmd, p.returncode, out, err)


def forge(unit, test, match, timeout, runs=RUNS, rejects=REJECTS):
    """{test name: forge's result} or a reason in words."""
    with tempfile.TemporaryDirectory() as work:
        work = os.path.realpath(work)
        project(work, unit, test, runs, rejects)
        cmd = [backends.find_tool("forge"), "test", "--offline", "--json", "--threads", "2", "--root", work,
               "--match-path", "test/ap.t.sol", "--match-contract", "^ap_Test$", "--match-test", match]
        try:
            r = launch(cmd, timeout, work)
        except subprocess.TimeoutExpired:
            return "forge timed out after %d seconds" % timeout
        except OSError as e:
            return "forge could not run: %s" % e
    for row in r.stdout.split("\n"):
        if row.startswith("{"):
            try:
                suites = json.loads(row)
                got = {k.split("(")[0]: v for s in suites.values() for k, v in s["test_results"].items()}
            except (ValueError, KeyError, AttributeError, TypeError):
                continue
            if got:
                return got
    return "forge could not compile or run the test: %s" % complaint(r.stderr + "\n" + r.stdout)


def marker(result):
    """(error name, [arguments as texts]) of the marker a test reverted with, or None."""
    m = re.search(r"\b(ap_Panic|ap_Broken|ap_Open|ap_Given)\(([^)]*)\)", result.get("reason") or "")
    if not m:
        return None
    return m.group(1), [re.sub(r"\s*\[[^\]]*\]", "", x).strip() for x in m.group(2).split(",")]


def example(result, params):
    """The inputs of forge's counterexample, read from its call data, or None."""
    call = ((result.get("counterexample") or {}).get("Single") or {}).get("calldata") or ""
    call = call[2:] if call.startswith("0x") else call
    if len(call) != 8 + 64 * len(params):
        return None
    return {p: unword(call[8 + 64 * i:72 + 64 * i], t) for i, (p, t) in enumerate(params)}


def returned(data, plan):
    data = data[2:] if data.startswith("0x") else data
    return "returns %s" % json.dumps(unword(data, plan["ret"])) if plan["ret"] and len(data) == 64 else "returns"


def run_given(text, name, spec, inputs, timeout=60):
    """Run the real function once, on `inputs`: {"how": one of the constants above, "outcome": words,
    "clause": the violated ensures clause or None}, or {"skipped": reason}."""
    if not (backends.find_tool("forge") and backends.find_tool("solc")):
        return {"skipped": "forge or solc is not installed"}
    made = prepare(text, name, spec)
    if made is None:
        return {"skipped": "a clause cannot be stated exactly in Solidity"}
    if isinstance(made, dict):
        return {"skipped": made["reason"]}
    unit, plan = made
    try:
        data = "".join(word(inputs[p], t) for p, t in plan["params"])
    except (KeyError, ValueError, TypeError):
        return {"skipped": "the inputs are not values of the parameter types"}
    got = forge(unit, contract(plan, """    function test_given() public view {
        (uint256 how, uint256 k, bytes memory out) = ap_run(hex"%s", ALL);
        revert ap_Given(how, k, out);
    }""" % data), r"^test_given\b", timeout)
    if isinstance(got, str):
        return {"skipped": got}
    said = marker(got.get("test_given") or {})
    if not said or said[0] != "ap_Given":
        return {"skipped": "forge's answer was not understood"}
    how, k, out = int(said[1][0]), int(said[1][1]), said[1][2]
    clause = lambda kind: spec[kind][k]
    words = {NOT_MET: lambda: "the input does not meet: " + clause("requires"),
             DECLINED: lambda: "the function declined the input (it reverted)",
             HELD: lambda: "returned; every ensures clause held",
             PANIC: lambda: "reverts with " + panic(k),
             BROKEN: lambda: returned(out, plan),
             UNREAD: lambda: "a clause has no value in 256 bits: " + clause("ensures"),
             GAS_OUT: lambda: "did not finish within %d gas" % GAS,
             UNREAD_REQUIRES: lambda: "a clause has no value in 256 bits: " + clause("requires")}[how]()
    return {"how": how, "outcome": words, "clause": clause("ensures") if how == BROKEN else None}


def confirm(text, name, spec, inputs):
    """What testing.confirm returns: the failure of the real function on this input, or None when the
    run did not fail or could not be made."""
    got = run_given(text, name, spec or {}, inputs)
    if got.get("how") not in (PANIC, BROKEN):
        return None
    return {"inputs": dict(inputs), "outcome": got["outcome"], "clause": got["clause"]}


class Foundry(backends.Backend):
    name, langs, method, adapter = "foundry", ("solidity",), backends.TESTING, True
    executes_code = True
    trust = ("solc (without its optimizer) and Foundry's EVM; the contract as translated to Solidity by AnyProof; pure "
             "functions only, called through an added function, with the contract's constructor not run. A test on "
             "generated inputs with a fixed seed, not a proof. A revert by require or revert is the function declining "
             "the input")
    install = ("the release archive from github.com/foundry-rs/foundry/releases, and solc from "
               "github.com/argotorg/solidity/releases; forge and solc on the PATH")

    def detect(self):
        exe, solc = backends.find_tool("forge"), backends.find_tool("solc")
        if not exe or not solc:
            return None
        with tempfile.TemporaryDirectory() as home:
            try:
                r = procs.call([exe, "--version"], capture_output=True, text=True, timeout=20, env=environment(home))
            except (OSError, subprocess.TimeoutExpired):
                return None
        v = backends._version([solc, "--version"], 1)
        if r.returncode or not r.stdout.strip() or not v:
            return None
        return ("%s; solc %s" % (r.stdout.split("\n")[0].replace(" Version:", ""), v.replace("Version:", "").strip()))[:80]

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        made = prepare(text, func, spec)
        if made is None or isinstance(made, dict):
            return made
        unit, plan = made
        params, encoded = arguments(plan)
        if not params:
            return self.single(text, func, spec)
        entries = """    function testFuzz_contract(%s) public view {
        (uint256 how, uint256 k, bytes memory out) = ap_run(%s, ALL);
        ap_vm.assume(how == %d || how == %d || how == %d);
        if (how == %d) revert ap_Panic(k);
        if (how == %d) revert ap_Broken(k, out);
    }
    function testFuzz_evaluates(%s) public view {
        (uint256 how, uint256 k, ) = ap_run(%s, ALL);
        ap_vm.assume(how != %d && how != %d);
        if (how == %d || how == %d) revert ap_Open(how, k);
    }""" % (params, encoded, HELD, PANIC, BROKEN, PANIC, BROKEN, params, encoded, NOT_MET, UNREAD_REQUIRES, UNREAD, GAS_OUT)
        runs = int(options.get("runs", RUNS))
        got = forge(unit, contract(plan, entries), "^testFuzz_", options.get("timeout", 120), runs,
                    int(options.get("rejects", REJECTS)))
        if isinstance(got, str):
            return {"status": "inconclusive", "reason": got}
        return self.judge(plan, spec, got, runs)

    @staticmethod
    def single(text, func, spec):
        """A function without parameters has one input: it is run once."""
        got = run_given(text, func, spec, {})
        if got.get("how") in (PANIC, BROKEN):
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "line": None, "inputs": {}, "what": (
                    "ensures clause violated: " + got["clause"] if got["clause"] else got["outcome"]),
                "reason": "%s in Foundry's EVM; not replayed by AnyProof" % got["outcome"]}]}
        if got.get("how") == HELD:
            return {"status": "tested_no_violation", "runs": 1, "reason": (
                "forge ran the function once (it has no parameters) and every ensures clause held; a test, not a proof")}
        return {"status": "inconclusive", "reason": got.get("skipped") or got["outcome"]}

    @staticmethod
    def judge(plan, spec, got, runs):
        main, side = got.get("testFuzz_contract"), got.get("testFuzz_evaluates")
        no = lambda why: {"status": "inconclusive", "reason": why}
        if not main or not side:
            return no("forge did not report both tests")
        said = marker(main)
        if main.get("status") == "Failure" and said and said[0] in ("ap_Panic", "ap_Broken"):
            inputs = example(main, plan["params"])
            if said[0] == "ap_Panic":
                what = seen = "the call reverts with %s" % panic(int(said[1][0]))
            else:
                what = "ensures clause violated: " + spec["ensures"][int(said[1][0])]
                seen = "the function " + returned(said[1][1], plan)
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "what": what, "line": None, "inputs": inputs,
                "reason": "%s in Foundry's EVM on this generated input; not replayed by AnyProof" % seen}]}
        why = " ".join((main.get("reason") or "").split())
        if "reject" in why:
            return no("forge gave up: too few generated inputs meet the requires clauses and make the function return "
                      "(%s). Nothing is claimed" % why[:120])
        if main.get("status") != "Success":
            return no("forge's test did not pass and gave no failure of the function: %s" % why[:160])
        kind = main.get("kind") or {}
        ran = (kind.get("Fuzz") or {}).get("runs")
        if ran != runs:
            return no("forge reports %s of %d runs" % (ran, runs))
        if side.get("status") != "Success":
            said, inputs = marker(side), example(side, plan["params"])
            if said and said[0] == "ap_Open":
                how, k = int(said[1][0]), int(said[1][1])
                return no("%s on the input %s, so the contract was not tested as written" % (
                    "the ensures clause '%s' has no value in 256 bits" % spec["ensures"][k] if how == UNREAD
                    else "the call did not finish within %d gas" % GAS, json.dumps(inputs)))
            return no("forge could not check that the clauses can be evaluated: %s" % (side.get("reason") or "")[:160])
        n = len(plan["ensures"])
        return {"status": "tested_no_violation", "runs": ran, "seed": SEED,
                "translated_contract": {"requires": plan["requires"], "ensures": plan["ensures"]},
                "reason": "forge ran the function on %d generated inputs (seed %s, repeats possible) %son which it "
                          "returned: %s, and no run ended in a Panic; a test, not a proof" % (
                              ran, SEED, "that met the requires clauses and " if plan["requires"] else "",
                              "every ensures clause held" if n else "there is no ensures clause to check")}


BACKEND = Foundry()
