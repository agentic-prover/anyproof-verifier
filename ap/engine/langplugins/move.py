"""Move (Aptos, language version 2.x), tested against its contract; toolplugins/move_prover.py proves.

    /// requires: a <= 1000 && b <= 1000
    /// ensures: result == a + b
    public fun add(a: u64, b: u64): u64 { a + b }

Read are the functions of a file that holds one `module address::name { ... }`,
with any visibility. `#[test]` and `#[test_only]` functions and functions of `spec` blocks are not entries.

How a run is made, and who evaluates what
-----------------------------------------
1. `harness` (Python, in the engine's process) fits the generated values to the declared types,
   evaluates the `requires` clauses and keeps the cases that satisfy all of them.
2. `run` (this file as a script) writes a package with the user's file, to which one `#[test]` function
   per case is added in front of the module's closing brace (no line moves), and runs it once with
   the official command line tool, `aptos move test`. Each test calls the real function in the Move VM and
   prints the result, and what the `&mut` arguments hold afterwards, as the bytes of their binary encoding.
   Every test starts with empty storage and runs at most 300,000 instructions.
3. `run` decodes these bytes and evaluates each `ensures` clause with Python's integers. No clause is
   evaluated by Move.

Failures and declining
----------------------
- An error the VM raises is a failure, clause -1: overflow, underflow, division by zero, a cast or shift
  out of range, a vector index out of range, stack overflow; so is an abort that starts in a library
  module (the library refused what the function gave it).
- An abort with a code that starts in the user's module (`abort c`, `assert!(cond, c)`) is the function
  declining the input. It is not counted and nothing is claimed about it.
- A call that meets the instruction limit ends the run as not tested.

A function is not run when it, or a function of the file it can reach by name, touches global storage
(`borrow_global`, `move_to`, `acquires`, ...), or when the file uses a module other than the pure ones
of the standard library listed in PURE. A function whose own `spec` block has `requires` or `aborts_if`
is not run either: the generated inputs would not respect that native contract.

Values: `u8`..`u256`, `i8`..`i256` ("int"; some values are the limits of the type), `bool`, and `vector<T>`
of these ("list:..."); parameters may be `&T` or `&mut T`. In a clause `old(v)` of a `&mut` parameter is the
value before the call. Any other result has no value in a clause.
"""
import json
import os
import re
import subprocess
import sys

LIMIT = 100             # seconds for one run of aptos
STEPS = 300_000       # instructions of one test
MARK = 0x616e7970726f6f66
PURE = {"std": ("vector", "error", "option", "string", "bcs", "hash", "cmp", "mem"), "aptos_std": ("math64", "math128")}


def environment(home, tools=None):
    """Nothing from outside, no telemetry, nothing written to the user's home."""
    env = {"HOME": home, "PATH": "/usr/bin:/bin", "APTOS_DISABLE_TELEMETRY": "1", "NO_COLOR": "1", "LANG": "C.UTF-8",
           "TMPDIR": home}
    env.update(tools or {})
    return env


def package(work, unit, framework, names, whole=True):
    """The Move package in `work`; `names` are the named addresses to define. All dependencies are local."""
    os.makedirs(os.path.join(work, "sources"), exist_ok=True)
    os.makedirs(os.path.join(work, "home"), exist_ok=True)
    part, folder = ("AptosStdlib", "aptos-stdlib") if whole else ("MoveStdlib", "move-stdlib")
    with open(os.path.join(work, "Move.toml"), "w", encoding="utf-8") as fh:
        fh.write('[package]\nname = "unit"\nversion = "0.0.0"\n[addresses]\n%s[dependencies]\n%s = { local = %s }\n' % (
            "".join('%s = "0x%x"\n' % (n, 0xa9a900 + k) for k, n in enumerate(names)), part,
            json.dumps(os.path.join(framework, folder))))
    with open(os.path.join(work, "sources", "unit.move"), "w", encoding="utf-8") as fh:
        fh.write(unit)


# ------------------------------------------------------------------ the run step (a script)

def take(data, at, t):
    """(value, next offset) of a value of shape `t` in its binary encoding."""
    if t[0] == "bool":
        if data[at] > 1:
            raise ValueError("a bool")
        return bool(data[at]), at + 1
    if t[0] == "int":
        size = (t[2] - t[1] + 1).bit_length() // 8
        if at + size > len(data):
            raise ValueError("short")
        return int.from_bytes(data[at:at + size], "little", signed=t[1] < 0), at + size
    n = shift = 0
    while True:
        b = data[at]
        at += 1
        n |= (b & 127) << shift
        shift += 7
        if b < 128:
            break
    out = []
    for _ in range(n):
        v, at = take(data, at, t[1])
        out.append(v)
    return out, at


def told_as(what):
    what = re.sub(r"^gave an? ", "raises: ", re.sub(r"^aborted ", "aborts ", what.rstrip(". ")))
    return re.sub(r" error with error message: ", " error, ", what)


WHY = re.compile(r"Test was not expected to error, but it (.*?)(?: originating in the module ([0-9a-f]{64}::\w+))?"
                 r"(?:\. Error originating in the module ([0-9a-f]{64}::\w+))? rooted here")
INCOMPLETE_MATCH = 0xCA26CBD9BE0B0001


def read_run(out, meta):
    """The rows of vyper.verdict from what `aptos move test` printed."""
    if "Test result:" not in out:
        rows = [x.strip() for x in out.split("\n")]
        first = next((x for x in rows if x.startswith("error")), None) or next(
            (x for x in rows if '"Error"' in x), rows[-1] if rows else "")
        return None, "the test program could not be built: %s" % first[:240]
    ended = dict((int(k), s) for s, k in re.findall(r"^\[\s*(PASS|FAIL|TIMEOUT)\s*\]\s+\S+::ap_t(\d+)\s*$", out, re.M))
    printed = {}
    for m in re.finditer(r"^\[debug\] 0x([0-9a-f]+)$", out, re.M):
        data = bytes.fromhex(m.group(1))
        if len(data) >= 16 and int.from_bytes(data[:8], "little") == MARK:
            printed[int.from_bytes(data[8:16], "little")] = data
    told = {int(m.group(1)): m.group(2) for m in re.finditer(r"^┌── ap_t(\d+) ─+\n(.*?)^└──", out, re.M | re.S)}
    rows = []
    for i, _ in meta["cases"]:
        how = ended.get(i)
        if how == "TIMEOUT" or how is None:
            rows.append({"i": i, "st": "stop", "msg": "a call did not finish within %d instructions" % STEPS if how
                         else "the test runner did not report case %d" % i})
        elif how == "PASS":
            if i not in printed:
                rows.append({"i": i, "st": "stop", "msg": "the result of a call was not printed"})
                continue
            data, at, row = printed[i], 16, {"i": i, "st": "ok", "r": None, "out": {}}
            try:
                if meta["ret"]:
                    row["r"], at = take(data, at, meta["ret"])
                for p, t in meta["changed"]:
                    row["out"][p], at = take(data, at, t)
                if at != len(data):
                    raise ValueError("trailing bytes")
            except (ValueError, IndexError):
                row = {"i": i, "st": "stop", "msg": "the result of a call was not understood"}
            rows.append(row)
        else:
            text = " ".join(re.sub(r"[│┌└─]", " ", told.get(i, "")).split())
            m = WHY.search(text)
            if not m:
                rows.append({"i": i, "st": "stop", "msg": "an error could not be read: %s" % text[:200]})
                continue
            what, home = m.group(1), (m.group(2) or m.group(3) or "").split("::")[-1]
            code = re.match(r"aborted with code (\d+)", what)
            own = home == meta["module"] and int((m.group(2) or m.group(3)).split("::")[0], 16) != 1
            if code and own and int(code.group(1)) != INCOMPLETE_MATCH:
                rows.append({"i": i, "st": "declined", "msg": "abort code %s" % code.group(1)})
            elif re.search(r"OUT_OF_GAS|MEMORY_LIMIT|INVARIANT|VERIF|LINKER", what):
                rows.append({"i": i, "st": "stop", "msg": "a call ended with: %s" % what[:200]})
            else:
                rows.append({"i": i, "st": "fail", "msg": told_as(what) + ("" if own else " (in the library module %s)" % home)})
    return rows, None


def run(path, aptos, framework):
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
    from ap.engine.langplugins import lua, vyper
    with open(path, encoding="utf-8") as fh:
        meta = json.load(fh)
    work = os.path.join(os.path.dirname(os.path.abspath(path)), "package")
    package(work, meta["unit"], framework, meta["names"])
    why = None
    try:
        r = subprocess.run([aptos, "move", "test", "--skip-fetch-latest-git-deps", "--ignore-compile-warnings", "-i", str(STEPS),
                            "--package-dir", work, "--filter", "ap_t"], capture_output=True, text=True, errors="replace",
                           timeout=LIMIT, cwd=work, env=environment(os.path.join(work, "home")), stdin=subprocess.DEVNULL)
        rows, why = read_run(r.stdout + "\n" + r.stderr, meta)
    except subprocess.TimeoutExpired:
        why = "aptos move test did not finish in %d seconds" % LIMIT
    try:
        if why:
            raise vyper.Stop(why)
        print(json.dumps(vyper.verdict(rows, meta, lua)))
    except vyper.Stop as stop:
        sys.stderr.write("not tested: %s\n" % stop)
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(run(*sys.argv[1:]))


# ------------------------------------------------------------------ reading a Move file

import ast                                          # noqa: E402

from ..langtest import Language, Unreadable         # noqa: E402
from . import lua as exact                          # noqa: E402
from . import vyper as common                       # noqa: E402

IDENT = r"[A-Za-z_]\w*"
MODULE = re.compile(r"\bmodule\s+(?:(0x[0-9a-fA-F_]+|\d+|%s)\s*::\s*)?(%s)\s*([{;])" % (IDENT, IDENT))
FUN = re.compile(r"(?<![\w.])((?:(?:public(?:\s*\(\s*\w+\s*\))?|entry|native|inline|friend|package)\s+)*)fun\s+(%s)" % IDENT)
STORAGE = re.compile(r"\b(?:borrow_global(?:_mut)?|move_to|move_from|exists\s*<|acquires|reads|writes)\b|\bexists\s*<")


def blank(text):
    """The text with comments and string literals replaced by spaces; offsets and lines kept."""
    out, k, n = list(text), 0, len(text)
    while k < n:
        end = None
        if text.startswith("//", k):
            end = text.find("\n", k)
            end = n if end < 0 else end
        elif text.startswith("/*", k):          # block comments nest
            depth, end = 1, k + 2
            while end < n and depth:
                if text.startswith("/*", end):
                    depth, end = depth + 1, end + 2
                elif text.startswith("*/", end):
                    depth, end = depth - 1, end + 2
                else:
                    end += 1
        elif text[k] == '"':
            end = k + 1
            while end < n and text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            end = min(n, end + 1)
        if end is None:
            k += 1
            continue
        for j in range(k, end):
            if out[j] != "\n":
                out[j] = " "
        k = end
    return "".join(out)


def closing(text, at):
    depth = 0
    for k in range(at, len(text)):
        depth += (text[k] in "([{") - (text[k] in ")]}")
        if depth == 0:
            return k + 1
    return -1


def angle(text, at):
    """The offset after the `>` that closes the `<` at `at`, or -1."""
    depth = 0
    for k in range(at, len(text)):
        depth += (text[k] == "<") - (text[k] == ">")
        if depth == 0:
            return k + 1
    return -1


def specs(quiet):
    """[{"what", "start", "open", "end"}] of the `spec ... { }` blocks and `spec fun` definitions; `what`
    is the text between `spec` and the brace."""
    out, k = [], 0
    for m in re.finditer(r"(?<![\w.])spec\b([^{};]*)([{;])", quiet):
        if m.start() < k:
            continue
        end = closing(quiet, m.end() - 1) if m.group(2) == "{" else m.end()
        k = end if end > 0 else len(quiet)
        out.append({"what": " ".join(m.group(1).split()), "start": m.start(), "open": m.end() - 1, "end": k})
    return out


def module(quiet):
    """{"address", "name", "insert": where a member can be added} of the only module of the file, or a reason."""
    found = list(MODULE.finditer(quiet))
    found = [m for m in found if not re.search(r"\bspec\s*$", quiet[:m.start()])]
    if len(found) != 1 or re.search(r"(?m)^\s*(?:script|address)\b[^;]*\{", quiet):
        return "the file is not one single module"
    m = found[0]
    if m.group(1) is None:
        return "the module has no address"
    if m.group(1) in ("std", "aptos_std", "aptos_framework", "vm", "Extensions") or re.fullmatch(r"0x0*[01]?", m.group(1)):
        return "the module is at an address of the standard library"
    if m.group(3) == ";":
        return "the module has no braces (aptos 9.7 does not read that form)"
    end = closing(quiet, m.end() - 1)
    if end < 0 or quiet[end:].strip():
        return "the module is not closed, or there is code after it"
    return {"address": m.group(1), "name": m.group(2), "insert": end - 1, "named": not m.group(1)[0].isdigit()}


def definitions(text):
    """Every function with its offsets: name, line, mods, attributes, generic, params, ret, body span."""
    quiet = blank(text)
    held = specs(quiet)
    out = []
    for m in FUN.finditer(quiet):
        if any(s["start"] <= m.start() < s["end"] for s in held):
            continue
        k, generic = m.end(), False
        k += len(quiet[k:]) - len(quiet[k:].lstrip())
        if quiet[k:k + 1] == "<":
            generic, k = True, angle(quiet, k)
            k += len(quiet[k:]) - len(quiet[k:].lstrip())
        if k < 0 or quiet[k:k + 1] != "(":
            continue
        close = closing(quiet, k)
        head = re.match(r"\s*(?::([^{;]*?))?\s*(\b(?:acquires|reads|writes|pure)\b[^{;]*|![^{;]*)?([{;])", quiet[close:])
        if close < 0 or not head:
            continue
        body = close + head.end() - 1
        end = closing(quiet, body) if head.group(3) == "{" else body + 1
        params = []
        for part in common.split(quiet[k + 1:close - 1]):
            p, _, t = part.partition(":")
            params.append((re.sub(r"^\s*mut\s+", "", p).strip(), " ".join(t.split()) or None))
        marks, at = "", m.start()
        while True:
            back = quiet[:at].rstrip()
            a = re.search(r"#\[[^\[\]]*(?:\[[^\[\]]*\][^\[\]]*)*\]$", back)
            if not a:
                break
            marks, at = a.group(0) + marks, a.start()
        out.append({"name": m.group(2), "start": m.start(), "end": end, "line": quiet.count("\n", 0, m.start()) + 1,
                    "mods": m.group(1).split(), "marks": marks, "generic": generic, "params": params,
                    "ret": " ".join((head.group(1) or "").split()) or None, "body": (body, end) if head.group(3) == "{" else None})
    return out


def reach(quiet, defs, name):
    """The functions of the file that `name` can reach: every function whose name occurs in reached code."""
    out, todo = [], [d for d in defs if d["name"] == name]
    while todo:
        d = todo.pop()
        out.append(d)
        words = set(re.findall(IDENT, quiet[d["start"]:d["end"]]))
        todo += [x for x in defs if x["name"] in words and x not in out and x not in todo]
    return out


def native(quiet, name):
    """The text of the function's own `spec` blocks, or ''."""
    return " ".join(quiet[s["open"] + 1:s["end"] - 1] for s in specs(quiet) if re.match(r"%s\b" % re.escape(name), s["what"]))


def paths(quiet):
    """Every module the file names: [(address or alias, module or None)] from `use` and `a::b::c` paths."""
    out = []
    for m in re.finditer(r"\buse\s+([^;]+);", quiet):
        whole = "".join(m.group(1).split())
        a, _, rest = whole.partition("::")
        if rest.startswith("{"):
            out += [(a, re.split(r"::|as\b", x)[0]) for x in common.split(re.sub(r"\{[^{}]*\}", "", rest[1:-1]))]
        else:
            out.append((a, re.match(IDENT, rest).group(0) if re.match(IDENT, rest) else None))
    for m in re.finditer(r"(?<![\w:])(0x[0-9a-fA-F]+|%s)\s*::\s*(%s)\s*::" % (IDENT, IDENT), re.sub(r"\buse\s+[^;]+;", "", quiet)):
        out.append((m.group(1), m.group(2)))
    return out


class Move(Language):
    name = "move"
    suffixes = (".move",)
    needs = ("aptos",)
    file = "unit.json"

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        out, seen = [], set()
        for d in definitions(text):
            if re.search(r"\b(?:test|test_only|verify_only)\b", d["marks"]):
                continue
            params, why = list(d["params"]), None
            if d["generic"]:
                why = "a type parameter (a generic function)"
            elif d["body"] is None:
                why = "a native function (it has no body)"
            elif d["name"] in seen:
                why = "%s (defined twice)" % d["name"]
            seen.add(d["name"])
            out.append({"name": d["name"], "line": d["line"], "params": ([(why, None)] if why else []) + params,
                        "ret": d["ret"], "move": d})
        return out

    @staticmethod
    def bare(t):
        """(the type without its reference, "", "&" or "&mut")."""
        m = re.match(r"\s*(&\s*mut\b|&)?\s*(.*)$", t or "", re.S)
        return m.group(2).strip(), re.sub(r"\s+", "", m.group(1) or "")

    def shape(self, t):
        t = "".join(self.bare(t)[0].split())
        if t == "bool":
            return ("bool",)
        m = re.fullmatch(r"([ui])(8|16|32|64|128|256)", t)
        if m:
            bits = int(m.group(2))
            return ("int", 0, 2 ** bits - 1) if m.group(1) == "u" else ("int", -2 ** (bits - 1), 2 ** (bits - 1) - 1)
        m = re.fullmatch(r"vector<(.+)>", t)
        inner = self.shape(m.group(1)) if m and "&" not in m.group(1) else None
        return inner and ("list", inner, 0, 64)

    def kind(self, t):
        return common.kind_of(self.shape(t))

    # --- clauses and values ----------------------------------------------------------------
    def expr(self, n, params, bound=(), old=False):
        """A clause is checked to be one the exact evaluator knows, and handed on as text."""
        exact.check(n, params, tuple(bound))
        return ast.unparse(n)

    def value(self, v, t):
        t = "".join(self.bare(t)[0].split())
        if isinstance(v, bool):
            return "true" if v else "false"
        if isinstance(v, list):
            inner = t[len("vector<"):-1]
            return "vector<%s>[%s]" % (inner, ", ".join(self.value(x, inner) for x in v))
        return str(v)

    # --- the harness -------------------------------------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        no = lambda why: Unreadable("not run on generated inputs: %s" % why)
        quiet = blank(source)
        home = module(quiet)
        if isinstance(home, str):
            raise no(home)
        if re.search(r"\b(?:ap_\w*|ApRow)\b", quiet):
            raise no("the file uses a name that starts with ap_")
        for a, b in paths(quiet):
            if b not in PURE.get(a, ()) and not (b == home["name"] and a == home["address"]):
                raise no("the file uses the module %s::%s" % (a, b))
        defs = definitions(source)
        structs = re.findall(r"\b(?:struct|enum)\s+(%s)" % IDENT, quiet)
        for d in reach(quiet, defs, fn["name"]):
            body = quiet[d["start"]:d["end"]]
            m = STORAGE.search(body) or (structs and re.search(r"\b(?:%s)\s*(?:<[^<>]*>)?\s*\[" % "|".join(structs), body))
            if m:
                raise no("the function reaches global storage (%s, in %s)" % (m.group(0).strip(), d["name"]))
            if d["body"] is None:
                raise no("the function reaches the native function %s" % d["name"])
        if re.search(r"\b(?:requires|aborts_if|aborts_with|include|pragma)\b", native(quiet, fn["name"])):
            raise no("the function's own spec block has requires or aborts_if conditions, which generated inputs would not respect")
        ret = fn["ret"]
        if ret and self.bare(ret)[1] == "&mut":
            raise no("the function returns a mutable reference")
        params, types = [p for p, _ in fn["params"]], [t for _, t in fn["params"]]
        shapes = [self.shape(t) for t in types]
        kept = common.select(source, cases, shapes, params, requires, 240)
        changed = [(k, p) for k, p in enumerate(params) if self.bare(types[k])[1] == "&mut"]
        shown = self.shape(ret) if ret else None
        rows = [" struct ApRow has drop { ap_mark: u64, ap_case: u64%s%s }" % (
            ", ap_r: %s" % self.bare(ret)[0] if shown else "",
            "".join(", ap_m%d: %s" % (k, self.bare(types[k])[0]) for k, _ in changed))]
        call = "%s(%s)" % (fn["name"], ", ".join(
            {"": "", "&": "&", "&mut": "&mut "}[self.bare(t)[1]] + "ap_a%d" % k for k, t in enumerate(types)))
        if shown:
            call = "let ap_r = %s%s;" % ("*" if self.bare(ret)[1] else "", call)
        else:
            many = len(common.split(ret[1:-1])) if ret and ret.startswith("(") else 0
            call = "let %s = %s;" % ("(%s)" % ", ".join(["_"] * many) if many else "_", call) if ret and ret != "()" else call + ";"
        for i, case in kept:
            rows.append(" #[test] fun ap_t%d() { %s%s aptos_std::debug::print(&std::bcs::to_bytes(&ApRow "
                        "{ ap_mark: %d, ap_case: %d%s%s })); }" % (
                            i, "".join("let ap_a%d: %s = %s; " % (k, self.bare(t)[0], self.value(v, t))
                                       for k, (v, t) in enumerate(zip(case, types))), call, MARK, i, ", ap_r" if shown else "",
                            "".join(", ap_m%d: ap_a%d" % (k, k) for k, _ in changed)))
        at = home["insert"]
        return json.dumps({
            "unit": source[:at] + "".join(rows) + " " + source[at:], "names": [home["address"]] if home["named"] else [],
            "module": home["name"], "params": params, "shapes": shapes, "ret": shown, "changed": [(p, shapes[k]) for k, p in changed],
            "ensures": list(ensures), "cases": kept})

    @staticmethod
    def framework():
        """The folder with the official move-stdlib and aptos-stdlib sources, or None."""
        from ..backends import find_tool
        exe = find_tool("aptos")
        places = [os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(exe))), "framework")] if exe else []
        if os.environ.get("ANYPROOF_TOOLS"):
            places.append(os.path.join(os.environ["ANYPROOF_TOOLS"], "move", "framework"))
        return next((p for p in places if os.path.isfile(os.path.join(p, "aptos-stdlib", "Move.toml"))), None)

    def command(self, path, work):
        from ..backends import find_tool
        return [([sys.executable, "-I", os.path.abspath(__file__), path, os.path.realpath(find_tool("aptos")),
                  self.framework() or "missing"], LIMIT + 20)]


LANGUAGE = Move()
