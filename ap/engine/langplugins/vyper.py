"""Vyper 0.4, tested against its contract (no proof method here): the real function in an EVM.

    # requires: a <= 1000 and b <= 1000
    # ensures: result == a + b
    @external
    @pure
    def add(a: uint256, b: uint256) -> uint256:
        return a + b

Tested are the functions of the file declared `@external` or `@internal` together with `@pure` or
`@view`. An external one is called as deployed; for an internal one an external wrapper is added at
the end of the file (`def ap_call(...)`, which returns `self.f(...)`), so no line of the file moves.

How a run is made, and who evaluates what
-----------------------------------------
1. `harness` (Python, in the engine's process) fits the generated values to the declared types,
   evaluates the `requires` clauses and keeps the cases that satisfy all of them.
2. `execute` (this file as a script, under the Python that has the official `vyper` package and
   py-evm) compiles the file once with the installed compiler and the file's own pragmas, and calls the
   runtime code once per case in py-evm, as a static call with 10,000,000 gas.
3. `decide` (this file as a script, under AnyProof's Python) evaluates each `ensures` clause on the
   returned value with exact integers and fractions, and prints the one JSON line.

Which reverts are failures
--------------------------
Vyper's own checks (overflow, division by zero, index and conversion range, `UNREACHABLE`) and a bare
`assert` or `raise` revert with the same empty data. They are told apart by the compiler's own table
of the source map (`error_map`: program counter -> which check). The instruction that ended the call is
looked up there:
  - "user assert", "user raise", or a revert that carries data (a reason): the function declines the
    input. The call is not counted and nothing is claimed about it;
  - any other named check, or the INVALID instruction: a failure, clause -1;
  - no name in the table: a failure when neither the function nor a function it calls contains `assert`,
    `raise` or `raw_revert`; otherwise the run ends as not tested, because it cannot be said who reverted.
A call that uses up its gas ends the run as not tested.

What a function may depend on
-----------------------------
Its arguments only. Every executed instruction is watched: one that reads or writes storage, transient
storage or the chain, asks who calls, calls another contract (the precompiles 1 to 10 are allowed), or
reads an immutable (the constructor is not run) ends the run as "not run on generated inputs". So a
`@view` function is tested as long as the generated inputs do not make it touch state.

Values: `int8`..`int256`, `uint8`..`uint256` ("int"; some values are the limits of the type), `bool`,
`decimal` ("float"; exact in clauses), `String[N]`, `DynArray[T, N]` and `T[N]` ("list:..."). N is a
number or a constant of the file. Results may also be of these types; any other result has no value
in a clause.
"""
import ast
import json
import os
import random
import re
import sys
import time
from fractions import Fraction

WANTED = 200            # calls that return
ROWS = 400              # cases run, so that some may decline
GAS = 10_000_000
LIMIT = 45              # seconds for all calls of one function
SCALE = 10 ** 10        # a decimal is an integer number of 10^-10


# ------------------------------------------------------------------ the EVM step (a script)

class Stop(Exception):
    """Nothing can be concluded, and why."""


STATE = {0x31: "a balance", 0x32: "tx.origin", 0x33: "msg.sender", 0x3a: "tx.gasprice", 0x3b: "another contract's code",
         0x3c: "another contract's code", 0x3f: "another contract's code", 0x40: "a block hash", 0x41: "block.coinbase",
         0x42: "block.timestamp", 0x43: "block.number", 0x44: "block.prevrandao", 0x45: "block.gaslimit",
         0x46: "chain.id", 0x47: "self.balance", 0x48: "block.basefee", 0x49: "a blob hash", 0x4a: "block.blobbasefee",
         0x30: "the contract's address", 0x54: "contract storage", 0x55: "contract storage", 0x5c: "transient storage",
         0x5d: "transient storage", 0xf0: "contract creation", 0xf5: "contract creation", 0xf1: "a call of another contract",
         0xf2: "a call of another contract", 0xf4: "a call of another contract", 0xff: "selfdestruct",
         0xa0: "a log", 0xa1: "a log", 0xa2: "a log", 0xa3: "a log", 0xa4: "a log"}
OUTSIDE = "not run on generated inputs: the function uses %s, which is not one of its arguments"


def execute(path, out_path):
    """Compile, call every case, write the rows [{"i", "st", ...}]."""
    try:
        from eth.chains.base import MiningChain
        from eth.db.atomic import AtomicDB
        from eth.vm.code_stream import CodeStream
        from eth.vm.message import Message
        from eth import constants
        import importlib
        from eth_abi import decode, encode
        from eth_utils import keccak
        import vyper
        from vyper.compiler import compile_code
        from vyper.compiler.settings import Settings
    except ImportError as e:
        raise Stop("vyper's Python environment lacks a needed package: %s" % e)
    with open(path, encoding="utf-8") as fh:
        meta = json.load(fh)
    try:
        made = compile_code(meta["source"], output_formats=["bytecode_runtime", "source_map_runtime", "abi", "settings_dict"],
                            settings=Settings(enable_decimals=True))
    except Exception as e:
        raise Stop("the file does not compile with vyper %s: %s: %s" % (
            vyper.__version__, type(e).__name__, " ".join(str(e).split())[:200]))
    code = bytes.fromhex(made["bytecode_runtime"][2:])
    names = {int(k): v for k, v in made["source_map_runtime"]["error_map"].items()}
    fork = made["settings_dict"].get("evm_version") or "prague"
    if made["settings_dict"].get("experimental_codegen"):
        raise Stop("the file asks for the experimental code generator, whose checks cannot be told from the function's own")
    try:
        forks = importlib.import_module("eth.vm.forks")
        vm_class = getattr(forks, fork.capitalize() + "VM")
    except (ImportError, AttributeError):
        raise Stop("py-evm has no rules for the EVM version %s" % fork)
    entry = [f for f in made["abi"] if f.get("type") == "function" and f["name"] == meta["target"]]
    if len(entry) != 1 or [i["type"] for i in entry[0]["inputs"]] != meta["abi"]:
        raise Stop("the compiler's signature of the function is not the one read from the text")
    inputs, outputs = [i["type"] for i in entry[0]["inputs"]], [o["type"] for o in entry[0]["outputs"]]
    selector = keccak(text="%s(%s)" % (meta["target"], ",".join(inputs)))[:4]
    deadline = time.time() + LIMIT
    as_int = lambda x: x if isinstance(x, int) else int.from_bytes(x, "big") if isinstance(x, bytes) else as_int(x[1])

    class Watched(CodeStream):
        """The code of one call; keeps what is needed to name the check that ended it."""

        def __iter__(self):
            raw, size = self._raw_code_bytes, self._length_cache
            self.jump, self.steps, n, gas = None, 0, 0, False
            while self.program_counter < size:
                pc = self.program_counter
                op = raw[pc]
                if gas and op != 0xfa:
                    raise Stop(OUTSIDE % "msg.gas")
                gas = op == 0x5a
                if op in STATE:
                    raise Stop(OUTSIDE % STATE[op])
                if op == 0xfa and not 1 <= as_int(self.owner._stack.values[-2]) <= 10:
                    raise Stop(OUTSIDE % "a call of another contract")
                if op == 0x39 and as_int(self.owner._stack.values[-2]) + as_int(self.owner._stack.values[-3]) > size:
                    raise Stop(OUTSIDE % "an immutable (the constructor is not run)")
                if op == 0x57:
                    self.jump, self.steps = (pc, as_int(self.owner._stack.values[-2]) != 0), 0
                self.steps += 1
                self.at = pc
                n += 1
                if n % 20000 == 0 and time.time() > deadline:
                    raise Stop("the calls did not finish in %d seconds" % LIMIT)
                self.program_counter = pc + 1
                yield op
            yield 0

    chain = MiningChain.configure("Chain", vm_configuration=((constants.GENESIS_BLOCK_NUMBER, vm_class),))
    vm = chain.from_genesis(AtomicDB(), {"difficulty": 0, "gas_limit": 30_000_000, "timestamp": 1}).get_vm()
    base = vm.state.computation_class

    class Call(base):
        def __init__(self, state, message, context):
            super().__init__(state, message, context)
            self.code = Watched(message.code)
            self.code.owner = self

    context = vm.state.transaction_context_class(gas_price=0, origin=b"\x01" * 20)
    here = b"\xa9" * 20

    def call(case):
        data = selector + encode(inputs, case)
        got = Call.apply_computation(vm.state, Message(gas=GAS, to=here, sender=b"\x01" * 20, value=0, data=data, code=code,
                                                       is_static=True), context)
        if got.is_success:
            try:
                values = decode(outputs, bytes(got.output)) if outputs else ()
            except Exception as e:
                raise Stop("the returned data was not understood: %s" % str(e)[:100])
            return {"st": "ok", "r": plain(values[0]) if len(values) == 1 else None}
        kind, stream = type(got.error).__name__, got.code
        if kind == "Revert":
            if got.output:
                return {"st": "declined", "msg": "a revert with a reason"}
            why = None
            if stream.jump and stream.jump[1] and stream.steps <= 8:
                why = names.get(stream.jump[0])
            why = why or names.get(stream.at)
            if why is None:
                if meta["own_reverts"]:
                    raise Stop("a revert could not be attributed to the function or to a check of the compiler")
                why = "a check without a name"
            if why.startswith("user "):
                return {"st": "declined", "msg": why}
            if re.match(r"nonpayable|calldatasize|bad calldatasize|fallback", why):
                raise Stop("the call did not reach the function (%s)" % why)
            return {"st": "fail", "msg": "reverts: %s (a check inserted by Vyper)" % CHECKS.get(why, why)}
        if kind == "OutOfGas":
            raise Stop("a call did not finish within %d gas" % GAS)
        if kind == "InvalidInstruction":
            return {"st": "fail", "msg": "reaches UNREACHABLE (%s)" % names.get(stream.at, "the INVALID instruction")}
        raise Stop("a call ended with %s" % kind)

    rows, ok = [], 0
    for i, case in meta["cases"]:
        try:
            row = call(case)
        except Stop as e:
            row = {"st": "stop", "msg": str(e)}
        rows.append(dict(row, i=i))
        ok += row["st"] == "ok"
        if row["st"] in ("fail", "stop") or ok >= WANTED:
            break
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(rows, fh)
    return 0


CHECKS = {"safeadd": "overflow in an addition (safeadd)", "safesub": "overflow or underflow in a subtraction (safesub)",
          "safemul": "overflow in a multiplication (safemul)", "safediv": "division by zero or overflow (safediv)",
          "safemod": "modulo by zero (safemod)", "safepow": "overflow in a power (safepow)", "clamp gt 0": "division or modulo by zero (clamp gt 0)"}


def plain(v):
    if isinstance(v, (bool, int, str)):
        return v
    if isinstance(v, (list, tuple)):
        return [plain(x) for x in v]
    return {"x": "a value of another type"}


# ------------------------------------------------------------------ evaluating the clauses

def valued(v, t, ev):
    """A returned or generated value as the clause evaluator sees it; `t` is a type as `shape` gives it."""
    if t is None or isinstance(v, dict):
        return ev.Opaque("a value of a type that clauses cannot talk about")
    if t[0] == "dec":
        return Fraction(v, SCALE) if type(v) is int else Fraction(v)
    return [valued(x, t[1], ev) for x in v] if t[0] == "list" else v


def show(v):
    if isinstance(v, Fraction):
        return str(v.numerator) if v.denominator == 1 else str(float(v)) if Fraction(repr(float(v))) == v else str(v)
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, list):
        s = "[%s]" % ", ".join(show(x) for x in v)
        return s if len(s) <= 300 else s[:300] + "..."
    return json.dumps(v) if isinstance(v, str) else getattr(v, "what", None) or ("nothing" if v is None else str(v))


def verdict(rows, meta, ev):
    """The JSON line of the protocol from rows {"i", "st": ok | declined | fail | stop, "r", "out", "msg"}."""
    trees = [ast.parse(t, mode="eval").body for t in meta["ensures"]]
    cases = {i: case for i, case in meta["cases"]}
    ran, declined, held = 0, None, [0] * len(trees)
    for row in rows:
        if row["st"] == "stop":
            raise Stop(row["msg"])
        if row["st"] == "declined":
            declined = row["msg"]
            continue
        if row["st"] == "fail":
            return {"ran": ran + 1, "failure": {"case": row["i"], "clause": -1, "outcome": row["msg"][:300]}, "held": held}
        entry = dict(zip(meta["params"], [valued(v, t, ev) for v, t in zip(cases[row["i"]], meta["shapes"])]))
        after = dict(entry, **{p: valued(v, dict(zip(meta["params"], meta["shapes"]))[p], ev)
                               for p, v in (row.get("out") or {}).items()})
        result = valued(row["r"], meta["ret"], ev)
        env = {"now": after, "old": entry, "result": result}
        ran += 1
        for j, tree in enumerate(trees):
            try:
                ok = ev.truth(ev.evaluate(tree, env))
            except (ev.NoValue, RecursionError):
                continue
            if not ok:
                return {"ran": ran, "failure": {"case": row["i"], "clause": j, "outcome": show(result)}, "held": held}
            held[j] += 1
        if ran >= WANTED:
            break
    if ran == 0 and declined is not None:
        raise Stop("the function declined (%s) every input that satisfies the requires clauses" % declined)
    return {"ran": ran, "failure": None, "held": held}


def decide(path, rows_path):
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
    from ap.engine.langplugins import lua as ev
    with open(path, encoding="utf-8") as fh:
        meta = json.load(fh)
    with open(rows_path, encoding="utf-8") as fh:
        rows = json.load(fh)
    print(json.dumps(verdict(rows, meta, ev)))
    return 0


if __name__ == "__main__":
    try:
        sys.exit({"execute": execute, "decide": decide}[sys.argv[1]](*sys.argv[2:]))
    except Stop as stop:
        sys.stderr.write("not tested: %s\n" % stop)
        sys.exit(3)


# ------------------------------------------------------------------ generated inputs that fit a type
#
# A shape is what values of a type look like: ("int", lo, hi), ("bool",), ("dec",), ("str", most),
# ("list", shape, fewest, most).

from .. import langtest                             # noqa: E402
from ..langtest import Language, Unreadable         # noqa: E402
from . import lua as exact                          # noqa: E402


def kind_of(shape):
    if shape is None:
        return None
    if shape[0] == "list":
        inner = kind_of(shape[1])
        return inner and "list:" + inner
    return {"int": "int", "bool": "bool", "dec": "float", "str": "str"}[shape[0]]


def fits(v, s):
    if s[0] == "int":
        return type(v) is int and s[1] <= v <= s[2]
    if s[0] == "bool":
        return isinstance(v, bool)
    if s[0] == "dec":
        return type(v) in (int, float) and abs(v) < 10 ** 30 and (Fraction(v) * SCALE).denominator == 1
    if s[0] == "str":
        return isinstance(v, str) and len(v) <= s[1] and v.isascii()
    return isinstance(v, list) and s[2] <= len(v) <= s[3] and all(fits(x, s[1]) for x in v)


def fitted(v, s, rng, top=True):
    """A generated value moved into the type; now and then a limit of the type in its place."""
    if s[0] == "int":
        lo, hi = s[1], s[2]
        if rng.random() < (0.06 if top else 0.015):
            return rng.choice((lo, hi, hi, hi - 1, hi // 2 + 1))
        return max(lo, min(hi, -v if v < 0 and lo == 0 else v))
    if s[0] == "str":
        return v[:s[1]]
    if s[0] == "list":
        v = [fitted(x, s[1], rng, False) for x in v[:s[3]]]
        while len(v) < s[2]:
            v.append(fitted(langtest.make(kind_of(s[1]), rng, []), s[1], rng, False))
        return v
    return v


def select(source, cases, shapes, params, requires, rows):
    """[(index, case)] of the cases to run: they fit the types and meet every requires clause. The list
    `cases` is the core's own: generated values are changed in place and more are appended, so that
    the index names the input that is reported. Fewer than 100 cases are inputs given to be confirmed: they
    are never changed."""
    rng, generated = random.Random(20261228), len(cases) >= 100
    kinds = [kind_of(s) for s in shapes]
    pool = sorted({int(x) for x in re.findall(r"(?<![\w.])\d{1,9}(?![\w.])", source)})[:60]
    trees = [ast.parse(t, mode="eval").body for t in requires]
    kept, i = [], 0
    while len(kept) < (rows if params else 1):
        if i == len(cases):
            if not generated or i >= 12000 or not params:
                break
            cases.append([langtest.make(k, rng, pool) for k in kinds])
        case = cases[i]
        if generated:
            case[:] = [fitted(v, s, rng) for v, s in zip(case, shapes)]
        i += 1
        if not all(fits(v, s) for v, s in zip(case, shapes)):
            continue
        now = dict(zip(params, [valued(v, s, exact) for v, s in zip(case, shapes)]))
        try:
            if all(exact.truth(exact.evaluate(t, {"now": now, "old": now})) for t in trees):
                kept.append((i - 1, case))
        except (exact.NoValue, RecursionError):
            continue
    if not kept:
        raise Unreadable("no input that fits the declared types satisfied the requires clauses")
    return kept


# ------------------------------------------------------------------ the plug-in

IDENT = r"[A-Za-z_]\w*"
DEF = re.compile(r"^def[ \t]+(%s)[ \t]*\(" % IDENT, re.M)
QUIET = re.compile(r'#[^\n]*|"""(?:\\.|[^\\])*?"""|\'\'\'(?:\\.|[^\\])*?\'\'\'|"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'', re.S)


def blank(text):
    """The text with comments and strings replaced by spaces; offsets and lines kept."""
    return QUIET.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), text)


def closing(text, at):
    depth = 0
    for k in range(at, len(text)):
        depth += (text[k] in "([{") - (text[k] in ")]}")
        if depth == 0:
            return k + 1
    return -1


def split(text):
    out, depth, start = [], 0, 0
    for k, c in enumerate(text):
        depth += (c in "([{<") - (c in ")]}>")
        if c == "," and depth == 0:
            out.append(text[start:k])
            start = k + 1
    return [p.strip() for p in out + [text[start:]] if p.strip()]


class Vyper(Language):
    name = "vyper"
    suffixes = (".vy",)
    needs = ("vyper",)
    file = "unit.json"

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        quiet = blank(text)
        numbers = {m.group(1): int(m.group(2).replace("_", "")) for m in re.finditer(
            r"^(%s)[ \t]*:[ \t]*(?:public[ \t]*\([ \t]*)?constant[ \t]*\([^()]*\)[ \t]*\)?[ \t]*=[ \t]*([\d_]+)[ \t]*$" % IDENT,
            quiet, re.M)}
        out, seen = [], set()
        for m in DEF.finditer(quiet):
            end = closing(quiet, m.end() - 1)
            head = re.match(r"\s*(?:->([^\n:]+))?\s*:", quiet[end:]) if end > 0 else None
            if not head:
                continue
            rows, marks = quiet[:m.start()].split("\n")[:-1], set()
            while rows and (not rows[-1].strip() or rows[-1].startswith("@")):
                row = rows.pop().strip()
                if not row and not text.split("\n")[len(rows)].strip():
                    break                           # an empty line ends the decorators; a comment does not
                marks.update(re.findall(r"^@(\w+)", row))
            params = []
            for part in split(quiet[m.end():end - 1]):
                p, _, t = part.partition(":")
                if "=" in t:
                    params.append(("%s (a default value)" % p.strip(), None))
                else:
                    t = re.sub(r"(?<![\w.])(%s)(?!\w)" % IDENT, lambda x: str(numbers.get(x.group(1), x.group(1))), t)
                    params.append((p.strip(), " ".join(t.split())))
            name, why = m.group(1), None
            if name.startswith("__"):
                continue                            # __init__ and __default__ are not called by name
            if "deploy" in marks:
                why = "the constructor"
            elif not marks & {"pure", "view"}:
                why = "contract state (a function that is not declared @pure or @view can change it)"
            elif name in seen:
                why = "%s (defined twice)" % name
            seen.add(name)
            if why:
                params = [(why, None)] + params
            ret = head.group(1)
            if ret:
                ret = re.sub(r"(?<![\w.])(%s)(?!\w)" % IDENT, lambda x: str(numbers.get(x.group(1), x.group(1))), ret).strip()
            out.append({"name": name, "line": quiet.count("\n", 0, m.start()) + 1, "params": params, "ret": ret,
                        "external": "external" in marks, "pure": "pure" in marks,
                        "raw": (quiet[m.end():end - 1], (head.group(1) or "").strip())})
        return out

    def shape(self, t):
        t = " ".join((t or "").split())
        if t == "bool":
            return ("bool",)
        if t == "decimal":
            return ("dec",)
        m = re.fullmatch(r"(u?)int(\d+)", t)
        if m:
            bits = int(m.group(2))
            if bits % 8 or not 8 <= bits <= 256:
                return None
            return ("int", 0, 2 ** bits - 1) if m.group(1) else ("int", -2 ** (bits - 1), 2 ** (bits - 1) - 1)
        m = re.fullmatch(r"String ?\[ ?(\d+) ?\]", t)
        if m:
            return ("str", int(m.group(1)))
        m = re.fullmatch(r"DynArray ?\[(.+), ?(\d+) ?\]", t)
        if m:
            inner = self.shape(m.group(1))
            return inner and ("list", inner, 0, int(m.group(2)))
        m = re.fullmatch(r"(.+?) ?\[ ?(\d+) ?\]", t)
        if m and int(m.group(2)) <= 64:
            inner = self.shape(m.group(1))
            return inner and ("list", inner, int(m.group(2)), int(m.group(2)))
        return None

    def abi(self, t):
        """The ABI type the compiler must report for a declared type."""
        s = self.shape(t)
        if s[0] == "list":
            m = re.fullmatch(r"DynArray ?\[(.+), ?\d+ ?\]", t)
            return self.abi(m.group(1)) + "[]" if m else "%s[%d]" % (self.abi(re.sub(r" ?\[ ?\d+ ?\]$", "", t)), s[2])
        return {"dec": "int168", "str": "string"}.get(s[0]) or t

    def kind(self, t):
        return kind_of(self.shape(t))

    # --- clauses -----------------------------------------------------------------------
    def expr(self, n, params, bound=(), old=False):
        """A clause is checked to be one the exact evaluator knows, and handed on as text."""
        exact.check(n, params, tuple(bound))
        return ast.unparse(n)

    # --- the harness -------------------------------------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        quiet = blank(source)
        for m in re.finditer(r"^[ \t]*(?:from|import)\b[^\n]*", quiet, re.M):
            if not re.match(r"\s*from\s+(?:ethereum\.ercs|vyper\.interfaces)\s+import\b", m.group(0)):
                raise Unreadable("the file imports another module (%s); one file is compiled alone" % m.group(0).strip()[:60])
        if re.search(r"\bap_\w*", quiet):
            raise Unreadable("the file uses a name that starts with ap_")
        params, types = [p for p, _ in fn["params"]], [t for _, t in fn["params"]]
        shapes = [self.shape(t) for t in types]
        kept = select(source, cases, shapes, params, requires, ROWS)
        target, unit = fn["name"], source
        if not fn["external"]:
            target = "ap_call"
            listed, ret = " ".join(fn["raw"][0].split()), fn["raw"][1]
            unit += "\n\n@external\n@%s\ndef ap_call(%s)%s:\n    %sself.%s(%s)\n" % (
                "pure" if fn["pure"] else "view", listed, " -> " + ret if ret else "", "return " if ret else "", fn["name"],
                ", ".join(params))
        return json.dumps({
            "source": unit, "target": target, "abi": [self.abi(t) for t in types], "params": params, "shapes": shapes,
            "ret": self.shape(fn["ret"]) if fn["ret"] else None, "ensures": list(ensures),
            "own_reverts": self.reverts(quiet, fn["name"]),
            "cases": [(i, [self.word(v, s) for v, s in zip(case, shapes)]) for i, case in kept]})

    @staticmethod
    def reverts(quiet, name):
        """Whether the function, or one it can reach through `self.`, holds a revert of its own."""
        marks = list(DEF.finditer(quiet))
        body = {}
        for k, m in enumerate(marks):
            end = marks[k + 1].start() if k + 1 < len(marks) else len(quiet)
            body[m.group(1)] = body.get(m.group(1), "") + quiet[m.start():end]
        reached, todo = set(), [name]
        while todo:
            f = todo.pop()
            if f in reached or f not in body:
                continue
            reached.add(f)
            todo += re.findall(r"\bself\s*\.\s*(%s)" % IDENT, body[f])
        return any(re.search(r"\b(?:assert|raise|raw_revert)\b", body[f]) for f in reached)

    def word(self, v, s):
        """The value as it is encoded: a decimal is its number of 10^-10."""
        if s[0] == "dec":
            return int(Fraction(v) * SCALE)
        return [self.word(x, s[1]) for x in v] if s[0] == "list" else v

    def command(self, path, work):
        from ..backends import find_tool
        python = os.path.join(os.path.dirname(os.path.realpath(find_tool("vyper"))), "python")
        rows, me = os.path.join(work, "rows.json"), os.path.abspath(__file__)
        return [([python, "-I", me, "execute", path, rows], LIMIT + 45), ([sys.executable, "-I", me, "decide", path, rows], 60)]


LANGUAGE = Vyper()
