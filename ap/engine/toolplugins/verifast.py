"""VeriFast: a deductive proof of a C function, modular and with written loop invariants.

VeriFast reads C with annotations in special comments. The plug-in prints them from the AnyProof contract:
`requires` and `ensures` between a function's header and its body, and at each loop an `invariant` taken
from the `// invariant:` comments directly above it (`true` when there is none; an invariant is checked by
VeriFast, never assumed). A function of the file that is called needs a contract of its own, written in
the same way; it is annotated and proved in the same run. A callee without a contract, or one that is
only declared, makes the result inconclusive. Clause terms are VeriFast's ghost integers, which are
mathematical, so a clause means what it says; C integers are checked to stay in range at every
operation, for signed and unsigned types and for conversions, for 64-bit Linux.

The file's own comments never reach VeriFast. This matters: 26.10 accepts `//@ assume(false);` in the source
without the option that is documented to allow it.

Provers. The default, Redux, is asked first. Z3 is asked only when neither the code nor a clause divides:
VeriFast 26.10 hands C's `/` and `%` to Z3 as SMT-LIB's div and mod, which round differently for a negative
dividend, and then proves `result == -4` for `-7 / 2`. Redux computes that correctly.

Termination. The first attempt declares every annotated function `terminates` and gives each loop a measure
read off its condition; VeriFast checks both. When only the second attempt, without them, succeeds, the
proof covers the calls that return.

Not vacuous. The requires clauses must have a solution (found with the z3 module), and VeriFast must fail to
prove `ensures false` for the function and for each callee, so code that never returns is not reported as
proved.
VeriFast gives no input when a proof fails: a failure is `inconclusive`, never a counterexample.
"""
import os
import re
import subprocess
import tempfile

from .. import procs, backends, translate
from . import saw, ultimate

SECONDS = 30        # wall-clock limit of one VeriFast run
HEADERS = re.compile(r"#\s*include\s*<(limits|stdint|stdbool|stddef)\.h>\s*")
REFUSED = re.compile(r"\b(float|double|volatile|_Atomic|asm|__asm|__asm__|_Thread_local|setjmp|longjmp)\b")


class Ghost(translate.Acsl):
    """Clauses as VeriFast ghost expressions: mathematical integers, `/` and `%` truncating as in C."""
    limit = 1 << 30

    def boolean(self, v): return "true" if v else "false"
    def boolvar(self, n): return n
    def intvar(self, n): return n
    def compare(self, op, a, b, kind): return "(%s %s %s)" % (a, op, b)
    def implies(self, a, b): return "(!%s || %s)" % (a, b)


class Invariant(Ghost):
    """The same for a loop invariant, which may also name local variables. A wrong guess about a name
    here is a type error or a failed check in VeriFast, never an assumption."""
    def __init__(self, params, ret, words, bools):
        super().__init__(params, ret)
        self.words, self.bools, self.olds, self.inside = words, bools, set(), False

    def name(self, ident):
        if ident in self.bools and ident not in self.params:
            return ident, "bool", 1
        if self.inside and ident in self.params and self.params[ident].kind == "bv":
            self.olds.add(ident)
            return "ap_old_" + ident, "int", 1
        if ident in self.params or ident not in self.words or ident == "result":
            return super().name(ident)
        return ident, "int", 1

    def go(self, n):
        import ast
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "old" and len(n.args) == 1:
            self.inside, before = True, self.inside
            try:
                return super().go(n.args[0])
            finally:
                self.inside = before
        return super().go(n)


class Z3Text(translate.Target):
    """Clauses as z3 terms, to see that the requires clauses have a solution."""
    def boolean(self, v): return "z3.BoolVal(%s)" % v
    def integer(self, v): return "z3.IntVal(%d)" % v
    def boolvar(self, n): return "v[%r]" % n
    def intvar(self, n): return "v[%r]" % n
    def binary(self, op, a, b): return "(%s %s %s)" % (a, op, b)
    def minus(self, a): return "(-%s)" % a
    def negation(self, a): return "z3.Not(%s)" % a
    def junction(self, conj, parts): return "z3.%s(%s)" % ("And" if conj else "Or", ", ".join(parts))
    def compare(self, op, a, b, kind): return "(%s %s %s)" % (a, op, b)
    def implies(self, a, b): return "z3.Implies(%s, %s)" % (a, b)
    def choice(self, c, a, b, kind): return "z3.If(%s, %s, %s)" % (c, a, b)
    def fdiv(self, a, d): return "(%s / %d)" % (a, d) if d > 0 else "((-%s) / %d)" % (a, -d)
    def fmod(self, a, d): return "(%s - (%d) * %s)" % (a, d, self.fdiv(a, d))

    def quotient(self, a, d, whole):            # z3's own `/` rounds down for a positive divisor; C's rounds toward zero
        q = "z3.If({0} >= 0, {0} / {1}, -((-{0}) / {1}))".format(a, abs(d))
        q = q if d > 0 else "(-%s)" % q
        return q if whole else "(%s - (%d) * %s)" % (a, d, q)


def solvable(f, clauses):
    """True when some input meets the requires clauses, False when none does, None when not known."""
    try:
        import z3
        target = Z3Text(dict(f["params"]), f["ret"])
        v = {n: z3.Bool(n) if t.kind == "bool" else z3.Int(n) for n, t in f["params"]}
        s = z3.Solver()
        s.set("timeout", 5000)
        for n, t in f["params"]:
            if t.kind != "bool":
                low = -2 ** (t.width - 1) if t.signed else 0
                s.add(v[n] >= low, v[n] < low + 2 ** t.width)
        for c in clauses:
            s.add(eval(target.clause(c), {"__builtins__": {}, "z3": z3, "v": v}))    # text made by Z3Text only
        got = s.check()
        return True if got == z3.sat else False if got == z3.unsat else None
    except (ImportError, translate.Untranslatable, TypeError, ValueError, ArithmeticError):
        return None


def closing(code, i):
    """The position after the parenthesis that closes the one at i."""
    depth = 0
    for k in range(i, len(code)):
        depth += {"(": 1, ")": -1}.get(code[k], 0)
        if depth == 0:
            return k + 1
    raise translate.Untranslatable("parentheses that do not match")


def bodies(code):
    """{name: (position of the body's brace, its end)} of the functions defined in blanked code."""
    out, depth, start = {}, 0, 0
    for i, ch in enumerate(code):
        if ch == "{":
            if depth == 0:
                m = re.search(r"([A-Za-z_]\w*)\s*\([^(){};]*\)\s*$", code[start:i])
                begin = (m.group(1), i) if m else None
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                if begin:
                    if begin[0] in out:
                        raise translate.Untranslatable("a function defined twice")
                    out[begin[0]] = (begin[1], i + 1)
                start = i + 1
        elif ch == ";" and depth == 0:
            start = i + 1
    return out


def measure(cond):
    """A term that gets smaller while the condition holds, or None. VeriFast checks it."""
    for part in cond.split("&&"):
        m = re.fullmatch(r"\s*\(*\s*([\w+\- ]+?)\s*(<=|>=|<|>|!=)\s*([\w+\- ]+?)\s*\)*\s*", part)
        if m:
            a, op, b = m.groups()
            if op in ("<", "<=", "!="):
                a, b = b, a
            return "(%s) - (%s)%s" % (a, b, " + 1" if "=" in op and op != "!=" else "")
    return None


class VeriFast(backends.Backend):
    name, langs, method, adapter = "verifast", ("c",), backends.DEDUCTIVE, True
    trust = ("VeriFast's C frontend and its symbolic execution for the Linux64 target, and its prover (Redux, or "
             "Z3 when nothing divides); the C preprocessor; the contract as translated to VeriFast's annotations by "
             "AnyProof")
    install = ("official release from github.com/verifast/verifast/releases, unpacked, with bin/verifast linked into the "
               "tools' bin folder")

    def tool(self):
        exe = backends.find_tool("verifast")
        return exe and os.path.realpath(exe)        # it finds its headers next to itself

    def detect(self):
        if not hasattr(self, "_version"):
            self._version = None
            exe = self.tool()
            if exe:
                head = "int f(int x) /*@ requires true; @*/ /*@ ensures result %s; @*/ { return x / 2; }\n"
                with tempfile.TemporaryDirectory() as d:
                    v = re.search(r"VeriFast ([\w.\-]+)", backends._version([exe]) or "")
                    if v and self.run(d, head % "== x / 2", "Redux")[0] and not self.run(d, head % "* 2 <= x", "Redux")[0]:
                        self._version = "VeriFast " + v.group(1)
        return self._version

    def run(self, d, program, prover):
        """(proved, first error or "")."""
        with open(os.path.join(d, "unit.c"), "w", encoding="utf-8") as fh:
            fh.write(program)
        try:
            r = procs.call([self.tool(), "-c", "-allow_dead_code", "-target", "Linux64", "-prover", prover, "unit.c"],
                               capture_output=True, text=True, timeout=SECONDS, cwd=d, stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired:
            return False, "no answer within %d seconds" % SECONDS
        out = r.stdout + r.stderr
        if r.returncode == 0 and re.search(r"^0 errors found \(\d+ statements verified\)", out, re.M) and "error:" not in out:
            return True, ""
        m = re.search(r"^.*?\((\d+),[\d\-]+\): error: (.*)$", out, re.M)
        if not m:
            return False, "exit code %d: %s" % (r.returncode, " ".join(out.split())[:160])
        line = int(m.group(1)) - program[:program.index("/*ap_start*/")].count("\n") if "/*ap_start*/" in program else 0
        return False, "%s%s" % (m.group(2)[:200], " (line %d)" % line if line > 0 else "")

    def prepare(self, text, func, spec):
        """(a function (terminates, name of a function to give `ensures false`) -> program, the function, requires, ensures), or Untranslatable."""
        from .. import api, project, universal
        blank = ultimate._blank(text)
        if (saw.RESERVED.search(blank) or saw.CONDITIONAL.search(blank.replace("\\\n", "")) or REFUSED.search(blank)
                or re.search(r"[@\"'`$\\]|%:|<%|<:|\?\?", re.sub(r"/\*.*?\*/|//[^\n]*", "", text, flags=re.S))):
            raise translate.Untranslatable("names, literals or directives this adapter does not hand on")
        includes = [x.strip() for x in blank.split("\n") if re.match(r"\s*#\s*include\b", x)]
        if any(not HEADERS.fullmatch(x) for x in includes):
            raise translate.Untranslatable("a header other than limits.h, stdint.h, stdbool.h, stddef.h")
        funcs = api.parse_source(text, "c")
        f = next((x for x in funcs if x["name"] == func), None)
        if f is None or len({x["name"] for x in funcs}) != len(funcs):
            raise translate.Untranslatable("function not found")
        if any(t is None for _, t in f["params"]) or f["ret"] is None:
            raise translate.Untranslatable("a parameter or result that is not an integer or a bool")
        req, ens = translate.contract(spec, dict(f["params"]), f["ret"], Ghost)

        rows, origin = ultimate.Ultimate.preprocess(blank)      # without the file's comments
        own = [""] * len(text.split("\n"))
        for row, at in zip(rows.split("\n"), origin):
            if at and at <= len(own):
                own[at - 1] += row + " "
        code = re.sub(r"\b_Bool\b", "bool", "\n".join(own))     # VeriFast reads only this name of the type
        if "#" in code:
            raise translate.Untranslatable("a directive")
        found = bodies(code)
        if func not in found:
            raise translate.Untranslatable("function not found")
        words = {n: set(re.findall(r"[A-Za-z_]\w*", code[a:b])) for n, (a, b) in found.items()}
        reach, todo = set(), [func]
        while todo:
            n = todo.pop()
            if n not in reach:
                reach.add(n)
                todo += [w for w in words[n] if w in found]

        written = project.source_specs(text, "c")
        contracts = {func: (req, ens)}
        for g in funcs:
            if g["name"] in reach and g["name"] != func and written.get(g["name"]):
                try:
                    contracts[g["name"]] = translate.contract(written[g["name"]], dict(g["params"]), g["ret"], Ghost)
                except (translate.Untranslatable, KeyError, TypeError, AttributeError):
                    pass                                        # VeriFast then says that the callee has no contract

        inserts, olds = [], {}
        starts = [0]
        for row in code.split("\n"):
            starts.append(starts[-1] + len(row) + 1)
        for g in funcs:
            name = g["name"]
            if name not in contracts:
                continue
            a, b = found[name]
            bools = set(re.findall(r"\bbool\s+([A-Za-z_]\w*)", code[a:b]))
            target = Invariant(dict(g["params"]), g["ret"], words[name], bools)
            at_line = {}
            for line, clauses in universal.loop_invariants(text, g, "c").items():
                try:
                    at_line[line] = [target.clause(c) for c in clauses]
                except (translate.Untranslatable, SyntaxError, ValueError):
                    pass
            for m in re.finditer(r"\b(while|for|do)\b", code[a:b]):
                i = a + m.start()
                line = code.count("\n", 0, i) + 1
                inv, size = at_line.get(line, []) if not code[starts[line - 1]:i].strip() else [], None
                if m.group(1) == "do":
                    end = a + m.end()
                else:
                    j = code.index("(", i)
                    end = closing(code, j)
                    if m.group(1) == "while" and code[end:].lstrip()[:1] == ";":
                        continue                                # the end of a do loop
                    cond = code[j + 1:end - 1]
                    size = measure(cond.split(";")[1] if m.group(1) == "for" and cond.count(";") == 2 else cond)
                inserts.append((end, " /*@ invariant %s; @*/ " % " &*& ".join(inv or ["true"]),
                                " /*@ decreases %s; @*/ " % size if size else ""))
            olds[name] = [(n, translate.C.ctype(t)) for n, t in g["params"] if n in target.olds]

        def program(terminates, false=None):
            todo = [(end, inv + (dec if terminates else "")) for end, inv, dec in inserts]
            for name, (r, e) in contracts.items():
                if name == false:
                    e = ["false"]
                if olds.get(name):          # ghost variables for old(x) in an invariant
                    todo.append((found[name][0] + 1, " ".join(" /*@ %s ap_old_%s = %s; @*/ " % (c, n, n) for n, c in olds[name])))
                todo.append((found[name][0], " /*@ requires %s; @*/ /*@ ensures %s; @*/ %s" % (
                    " &*& ".join(r) or "true", " &*& ".join(e) or "true", "/*@ terminates; @*/ " if terminates else "")))
            out = code
            for at, what in sorted(todo, reverse=True):
                out = out[:at] + what + out[at:]
            return "\n".join(["#include <stdbool.h>"] + sorted(set(includes) - {"#include <stdbool.h>"})) + "\n/*ap_start*/" + out + "\n"
        divides = bool(re.search(r"[/%]", re.sub(r"/\*.*?\*/", "", code))
                       or any(re.search(r"[/%]", c) for r, e in contracts.values() for c in r + e)
                       or any(re.search(r"[/%]", inv.replace("/*@", "").replace("@*/", "")) for _, inv, _ in inserts))
        return program, f, req, ens, divides, sorted(set(contracts) - {func})

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        if spec.get("raises") or not (spec.get("requires") or spec.get("ensures")):
            return None
        try:
            program, f, req, ens, divides, callees = self.prepare(text, func, spec)
        except (translate.Untranslatable, KeyError, SyntaxError, ValueError, AttributeError, TypeError):
            return None          # never check a different claim from the one written
        except (OSError, subprocess.TimeoutExpired) as e:
            return {"status": "inconclusive", "reason": "the C preprocessor could not run: %s" % e}
        some = solvable(f, spec.get("requires", []))
        if not some:
            return {"status": "inconclusive", "reason": "no input meets the requires clauses, so a proof would say nothing"
                    if some is False else "no input that meets the requires clauses was found"}
        provers = ["Redux"] if divides else ["Redux", "Z3v4.5"]
        with tempfile.TemporaryDirectory() as d:
            try:
                first = None
                for prover, ends in [(p, e) for e in (True, False) for p in provers]:
                    ok, said = self.run(d, program(ends), prover)
                    if ok:
                        break
                    first = said            # the last attempt, without termination, says what is really missing
                else:
                    return {"status": "inconclusive", "reason": "VeriFast did not accept a proof, which is not a "
                            "counterexample: %s" % first}
                for name in [func] + callees:
                    for p in provers:
                        if self.run(d, program(False, name), p)[0]:
                            return {"status": "inconclusive", "reason": "VeriFast proves any result of %s: it never "
                                    "returns, so the proof says nothing" % ("this function" if name == func else name)}
            except OSError as e:
                return {"status": "inconclusive", "reason": "VeriFast could not run: %s" % e}
        res = {"status": "tool_proved", "prover": prover, "translated_contract": {"requires": req, "ensures": ens},
               "reason": "VeriFast (prover %s) proved the contract as translated to its annotations for %s, with every "
                         "integer operation in range and no division by zero, bad shift or memory error%s; %s"
                         % (prover, "inputs that meet the requires clauses" if req else "all inputs",
                            "; it also proved the contracts of %s, which the proof uses" % ", ".join(callees) if callees else "",
                            "it also proved that every such call returns" if ends else
                            "it did not prove that every call returns")}
        if ends:
            res["terminates"] = True
        return res


BACKEND = VeriFast()
