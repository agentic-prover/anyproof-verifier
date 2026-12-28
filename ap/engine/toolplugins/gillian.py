"""Gillian-C2: a finder of failing inputs for a C function with scalar parameters.

Gillian executes the function symbolically, on the program that CBMC's front end reads. The harness gives it an
unknown value for every parameter, assumes `requires`, calls the function and asserts every `ensures` clause, in
128-bit integers.

It is a FINDER, not a bounded checker, because it prints "Success!" for false claims about C arithmetic. Seen with
the release named in `install`: `-x` for the smallest int, `(a + b) / 2` on long long whose sum overflows, and
`x < 0 ? -x : x` claimed to be non-negative. So its "Success!" is reported as having found nothing. An input it
gives is a proposal: AnyProof runs the real function on it, and only a failing run is reported as a failure. A path
that Gillian ends because it does not know an operation ("unhandled": xor, shifts, narrowing casts, ...) is not a
failure either.
"""
import os
import re
import tempfile

from .. import api, backends, translate, universal
from .jqwik import last_words, open_, run
from .klee import RESERVED

UNKNOWN = re.compile(r"unhandled|not (?:yet )?(?:implemented|supported)", re.I)


class Gillian(backends.Backend):
    name, langs, method, adapter = "gillian", ("c",), backends.FINDER, True
    title = "Gillian"
    trust = ("nothing: a failure counts only after AnyProof ran the real function on the proposed input and it failed. "
             "Gillian misses some failures, so finding none is no evidence")
    install = ("release LAB-2026 of github.com/GillianPlatform/Gillian (gillian-c2), CBMC 6.9 and Z3, behind a starter "
               "script `gillian-c2` that puts CBMC on the PATH and Z3 in Z3_EXEC")
    SECONDS, UNROLL = 40, 30

    def tool(self):
        return backends.find_tool("gillian-c2")

    def detect(self):
        """Only when it finds the one failing input of a small function: it prints no version."""
        if not self.tool():
            return None
        program, f, asserts = self.harness("int f(int n) { return n == 1234567 ? 1 : 0; }\n", "f", {"ensures": ["result == 0"]})
        said, _ = self.launch(program, 60)
        if not any(x["inputs"] == {"n": 1234567} for x in self.read(said or "", f, asserts)[0]):
            return None
        try:
            at = os.path.dirname(os.path.dirname(os.path.realpath(self.tool())))
            with open(os.path.join(at, "gillian", "SOURCE.txt"), encoding="utf-8") as fh:
                m = re.search(r"Gillian-C2, release (\S+)", fh.read())
        except OSError:
            m = None
        return "Gillian-C2 %s" % (m.group(1) if m else "(it does not print its version)")

    @staticmethod
    def harness(text, func, spec):
        """(program, function, {line: the clause asserted there}), or Untranslatable."""
        f = next((x for x in api.parse_source(text, "c") if x["name"] == func), None)
        if f is None or not f["params"] or f["ret"] is None or any(t is None for _, t in f["params"]):
            raise translate.Untranslatable("not a function of integers and bools")
        names = [n for n, _ in f["params"]]
        if any(RESERVED.match(n) or n == func for n in names) or RESERVED.match(func) or re.search(
                r"\bnondet_\w*|\b__CPROVER\w*|\banyproof_\w*", text):
            raise translate.Untranslatable("a name the harness uses itself")
        clauses = {k: [universal.c_ops(c) for c in spec.get(k, [])] for k in ("requires", "ensures")}
        req, ens = translate.contract(dict(spec, **clauses), dict(f["params"]), f["ret"], translate.C)
        rows = ["#define main anyproof_user_main", '#line 1 "unit.c"'] + text.split("\n") + ["#undef main"]
        ctype = translate.C.ctype
        rows += ["%s nondet_anyproof_%d(void);" % (ctype(t), k) for k, (_, t) in enumerate(f["params"])]
        rows += translate.C.HELPERS.rstrip("\n").split("\n") + ['#line 1 "harness.c"', "int main(void) {"]
        rows += ["    %s %s = nondet_anyproof_%d();" % (ctype(t), n, k) for k, (n, t) in enumerate(f["params"])]
        rows += ["    __CPROVER_assume(%s);" % c for c in req]
        call = "%s(%s);" % (func, ", ".join(names))
        rows.append("    " + (call if f["ret"].kind == "void" else "%s result = %s" % (ctype(f["ret"]), call)))
        first = len(rows) - rows.index("int main(void) {") + 1
        rows += ['    __CPROVER_assert(%s, "anyproof ensures %d");' % (c, k) for k, c in enumerate(ens)]
        return "\n".join(rows + ["    return 0;", "}"]) + "\n", f, {first + k: c for k, c in enumerate(spec.get("ensures", []))}

    def launch(self, program, seconds):
        """(output, None), or (None, why)."""
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            with open(os.path.join(d, "unit.c"), "w", encoding="utf-8") as fh:
                fh.write(program)
            r, why = run([self.tool(), "wpst", "unit.c", "-l", "normal", "--unroll=%d" % self.UNROLL], seconds, d,
                         dict(os.environ, HOME=d, TMPDIR=d, XDG_CACHE_HOME=os.path.join(d, "cache")))
        if r is None:
            return None, why
        if r.returncode not in (0, 1):
            return None, "it could not read the file: %s" % last_words(r)
        return r.stdout + r.stderr, None

    @staticmethod
    def read(said, f, asserts):
        """(proposed failures, operations it does not know). Every report has its input and its error."""
        failures, unknown = [], []
        for part in re.split(r"^\d+\. Here's a counterexample: ", said, flags=re.M)[1:]:
            error = re.search(r"Errors: (.*)", part)
            error = " ".join(error.group(1).split())[:200] if error else ""
            if not error or UNKNOWN.search(error):
                unknown.append((re.search(r'"([^"]*)"', error) or [None, error or "no reason given"])[1])
                continue
            model = {int(k): int(v) for k, v in re.findall(r"\(#gen__(\d+): (-?\d+)i\)", part.split("\n")[0])}
            inputs = {}
            for k, (n, t) in enumerate(f["params"]):
                v = model.get(k, 0)             # a value the report does not name may be anything
                lo, hi = (0, 1) if t.kind == "bool" else (-2 ** (t.width - 1), 2 ** (t.width - 1) - 1) if t.signed else (0, 2 ** t.width - 1)
                if not lo <= v <= hi:
                    inputs = None
                    break
                inputs[n] = v
            at = re.search(r"TERMINATION: Procedure (\w+), Command \d+ \[(?:\S*/)?(unit|harness)\.c (\d+):", part)
            clause = at and at.group(2) == "harness" and asserts.get(int(at.group(3)))
            failures.append({"status": "potential_counterexample", "inputs": inputs,
                             "line": int(at.group(3)) if at and at.group(2) == "unit" else None,
                             "what": "ensures clause violated: " + clause if clause else "the function may fail: " + error,
                             "reason": "reported by Gillian, which is sometimes wrong; not replayed by AnyProof"})
        return failures, unknown

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        if lang != "c" or not self.tool() or spec.get("raises") or not (spec.get("requires") or spec.get("ensures")):
            return None
        try:
            program, f, asserts = self.harness(text, func, spec)
        except (translate.Untranslatable, KeyError, SyntaxError, ValueError, AttributeError, TypeError):
            return None                 # never check a different claim from the one written
        said, why = self.launch(program, options.get("seconds", self.SECONDS))
        if said is None:
            return open_("Gillian gave no answer: %s" % why)
        failures, unknown = self.read(said, f, asserts)
        failures = [x for x in failures if x["inputs"] is not None]
        if failures:
            return {"status": "potential_counterexample", "failures": failures[:12]}
        if unknown:
            return backends.nothing_found(self.title, "it does not know %s and left out the paths that use it" % ", ".join(
                sorted(set(unknown)))[:200])
        if "Success!" not in said:
            return open_("Gillian ended without a result: %s" % " ".join(said.split())[-200:])
        return backends.nothing_found(self.title)


BACKEND = Gillian()
