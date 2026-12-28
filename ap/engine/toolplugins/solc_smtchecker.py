"""solc's SMTChecker (CHC engine): the Solidity compiler's own model checker, on pure functions.

What is checked. One `external pure` function is added to the source: in the function's own
contract (as one line before its closing brace, so no line of the file moves), or in a new
contract at the end of the file for a free function or an internal library function. It takes the
function's parameters and does

    require(<each requires clause>);  T result = f(a, b);  assert(<each ensures clause>);  assert(false);

with one assert per ensures clause, so the violated one is known. The clauses are printed by
langplugins/solidity.py (see there: every integer is first widened to 256 bits of its own
signedness, and the model checker's own overflow, underflow and division targets inside the
printed clause say whether the clause was the mathematical one). The last `assert(false)` must be
reported as violated: that shows some input meets the requires clauses and returns, so a proof is
not an empty one (this also covers a contract whose constructor can never succeed).

solc is run with `--standard-json`, which is the same analysis as
`solc --model-checker-engine chc --model-checker-targets assert,overflow,underflow,divByZero,outOfBounds,popEmptyArray
--model-checker-timeout MS --model-checker-show-unproved --model-checker-show-proved-safe
--model-checker-show-unsupported --model-checker-contracts unit.sol:C --model-checker-solvers z3`
with the diagnostics as data (byte offsets, not text to be parsed). Only the CHC engine is used:
it is unbounded (solc 0.9 has no BMC engine any more; a bounded result would never be a proof).

Results.
  tool_proved               every ensures assert is listed by solc as "check is safe", the last
                            assert is reached, and no target and no model-checker warning is left
                            open in the function, in code it may call, or in a clause.
  potential_counterexample  solc gave a counterexample to an ensures assert, or to one of its own
                            targets (overflow, underflow, division by zero, index out of bounds,
                            pop of an empty array, assert) in the function for a call through the
                            added function. The inputs are the arguments of that call in solc's
                            transaction trace. It is confirmed by a run in Foundry's EVM
                            where forge is installed; otherwise it stays "may fail".
  inconclusive              anything else, with the reason.

A revert. Solidity declines an input by reverting. An explicit `require`/`revert` in the function
is the function declining the input, as in the other languages: such a run does not return and
nothing is claimed about it. A revert that the language raises itself (Panic: checked arithmetic
overflow, division by zero, index out of bounds, a failed assert) is a target of the checker and is
reported as a possible failure; a contract with a `raises` clause is not checked at all (None).

What solc 0.9.0 does not report, found while writing this plug-in: the overflow of unary minus
(`-x` of the smallest value) and a conversion to an enum of a value out of range are modelled as a
run that silently stops, with the overflow target listed as "safe"; the memory a `new` asks for is
not limited; a call through a function-typed variable that was never assigned returns some value
instead of failing. A function whose code (or code it may call, by name) uses one of these, or inline
assembly, or an operator the checker does not implement, is not reported as proved.

Other entry points. In a contract every public function is analysed too, and solc gives one
verdict and one counterexample per target, whatever the call. A target that solc reports in code
the function cannot reach by name is not about this function and is left out. A target in code
the function may reach, but reported for a call through another public function, is not
attributed: the result is inconclusive. A public function is such an entry point itself; when
its contract has requires clauses, the copy given to solc has the one word `public` of its
header replaced by `internal` (the body is untouched), so that every analysed call of it comes
after the requires clauses. Without requires clauses a direct call is the same claim.
"""
import json
import os
import re
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import solidity as plug

QUERY_MS = 10000        # solc's limit for one query to the Horn solver
TARGETS = ["assert", "overflow", "underflow", "divByZero", "outOfBounds", "popEmptyArray"]
ENTRY = "ap_check"
# a diagnostic of the model checker (every other warning is the compiler's: unused variable, shadowing, ...)
CHECKER = re.compile(r"\bCHC\b|\bBMC\b|SMTChecker|Assertion checker|SMT solver|\b[Ss]olver\b|model checker|Horn")
SAFE = re.compile(r"^CHC: (.+?) check is safe!")
HAPPENS = re.compile(r"^CHC: (.+?) happens here\.")
MIGHT = re.compile(r"^CHC: (.+?) might happen here\.")
# a unary minus in front of something that is not a number literal
MINUS = re.compile(r"(?:^|[(\[{,;=?:<>!&|+*/%^~]|(?<!-)-\s|\breturn\b|\bemit\b)\s*-(?![-=])\s*(?![\d.\s])")


def value(text):
    """A value as solc prints it in a transaction trace: an integer, (- n), true or false."""
    t = text.strip()
    if t in ("true", "false"):
        return t == "true"
    m = re.fullmatch(r"\(-\s*(\d+)\)", t)
    if m:
        return -int(m.group(1))
    if re.fullmatch(r"\d+", t):
        return int(t)
    raise ValueError(t)


def last_call(message):
    """(function, [argument texts]) of the last transaction of solc's trace, or None."""
    if "Transaction trace:" not in message:
        return None
    rows = [r for r in message.split("Transaction trace:", 1)[1].split("\n")
            if r and not r[0].isspace() and not r.startswith("State:")]
    m = rows and re.fullmatch(r"[\w$.:/-]*?([A-Za-z_$][\w$]*)\((.*)\)", rows[-1].strip())
    if not m:
        return None
    return m.group(1), (plug.pieces(m.group(2)) if m.group(2).strip() else [])


class SolcSmtChecker(backends.Backend):
    on_request = False      # the only method this language has: asked without being named
    name, langs, method, adapter = "solc-smtchecker", ("solidity",), backends.DEDUCTIVE, True
    trust = ("the Solidity compiler's encoding of the source as Horn clauses (SMTChecker, CHC engine) and the z3 "
             "Horn solver, whose answers are accepted without a certificate; the contract as translated to "
             "Solidity by AnyProof in an added external function; pure functions only. A run that reverts by "
             "require or revert is the function declining the input. Not covered: gas, termination, and the "
             "reverts solc 0.9.0 does not report (unary minus overflow, enum conversion, memory allocation, a call of "
             "an unassigned function value), "
             "whose use keeps a function from being reported as proved")
    install = ("the static solc binary from github.com/argotorg/solidity/releases (macOS: brew install solidity) "
               "and a z3 binary on the PATH")

    def tool(self):
        return backends.find_tool("solc")

    def solver(self):
        return backends.find_tool("z3")

    def detect(self):
        exe, z3 = self.tool(), self.solver()
        if not exe or not z3:
            return None
        v, s = backends._version([exe, "--version"], 1), backends._version([z3, "--version"])
        return v and s and ("solc %s; %s" % (v.replace("Version:", "").strip(), s))[:80]

    # --- the added function ----------------------------------------------------------------
    def harness(self, text, func, spec):
        """(unit text, plan) or a dict (the result to return), or None when a clause cannot be
        stated exactly."""
        no = lambda why: {"status": "inconclusive", "reason": why}
        L = plug.LANGUAGE
        try:
            found = [f for f in L.functions(text) if f["name"] == func]
        except Exception as e:
            return no("the file could not be read: %s" % str(e)[:80])
        if not found:
            return None
        if len(found) > 1:
            return no("%s is defined more than once (overloads are not told apart)" % func)
        fn, quiet = found[0], plug.blank(text)
        sol = fn["solidity"]
        unit = sol["unit"]
        if sol["mutability"] != "pure":
            return no("only pure functions are checked: this one is %s, so its result depends on the contract's "
                      "state or the chain, which the contract comments cannot speak about"
                      % ("declared " + sol["mutability"] if sol["mutability"] else "not declared pure or view"))
        if re.search(r"\bap_\w*", quiet):
            return no("the file uses a name that starts with ap_")
        if re.search(r"^\s*import\b", quiet, re.M):
            return no("files with imports are not checked yet")
        if unit and unit["kind"] == "contract" and unit["abstract"]:
            return no("solc does not analyse an abstract contract on its own")
        if unit and unit["kind"] == "contract" and sol["visibility"] == "external":
            return no("an external function cannot be called from inside its contract; declare it public")
        if unit and unit["kind"] == "library" and sol["visibility"] != "internal":
            return no("only internal functions of a library are checked")
        params = fn["params"]
        if any(t is None or p in ("_", "result", "this", "super") for p, t in params) or len(
                {p for p, _ in params}) != len(params):
            return no("a parameter without a name, or named result")
        bad = [p for p, t in params if L.kind(t) is None]
        if bad:
            return no("the type of %s: only integer and bool parameters are checked" % ", ".join(bad))
        rets = sol["returns"]
        if len(rets) > 1 or (rets and L.kind(rets[0][0]) is None):
            return no("the result: only one integer or bool result is checked")
        ret = rets[0][0] if rets else None
        types = dict(params)
        try:
            req = [L.clause(c, types, None) for c in spec.get("requires", [])]
            ens = [L.clause(c, types, ret) for c in spec.get("ensures", [])]
        except (langtest.Unreadable, SyntaxError, ValueError, RecursionError):
            return None          # never check a different claim from the one written
        # the statements, with where each is in the added text
        added, marks = "", []

        def put(what, k, code):
            nonlocal added
            marks.append((what, k, len(added), len(added) + len(code)))
            added += code + " "
        added += " function %s(%s) external pure { " % (ENTRY, ", ".join("%s %s" % (t, p) for p, t in params))
        for k, c in enumerate(req):
            put("requires", k, "require(%s);" % c)
        call = "%s(%s);" % (sol["plain"] if not unit or unit["kind"] == "contract" else "%s.%s" % (
            unit["name"], sol["plain"]), ", ".join(p for p, _ in params))
        put("call", 0, call if ret is None else "%s result = %s" % (ret, call))
        for k, c in enumerate(ens):
            put("ensures", k, "assert(%s);" % c)
        put("reach", 0, "assert(false);")
        added += "} "
        swap = None
        if unit and unit["kind"] == "contract":
            at, contract = unit["close"], unit["name"]
            if req and sol["visibility"] == "public":
                # A public function is an entry point of its own: solc then also analyses calls that
                # do not meet the requires clauses, and reports one counterexample per target, for
                # any call. In the copy given to solc the function is internal (the same body, the
                # same meaning for a pure function called from inside), so every analysed call of
                # it comes after the requires clauses.
                head = quiet[sol["start"]:quiet.index("{", sol["start"])]
                swap = sol["start"] + re.search(r"\bpublic\b", head).start()
                text = text[:swap] + "internal" + text[swap + 6:]
                at += 2
        else:
            lead = "\ncontract ap_Harness {"
            at, contract = len(text), "ap_Harness"
            marks = [(w, k, a + len(lead), b + len(lead)) for w, k, a, b in marks]
            added = lead + added + "}\n"
        return text[:at] + added + text[at:], {
            "fn": fn, "at": at, "size": len(added), "marks": marks, "contract": contract, "requires": req,
            "ensures": ens, "only_entry": contract == "ap_Harness", "params": params, "quiet": quiet, "swap": swap}

    @staticmethod
    def reach(text, quiet, fn):
        """(spans, other, why not): the spans of the function and of every function or modifier it
        may call, found by name (a name that occurs in reachable code makes every definition of
        that name reachable: more than the calls, never fewer); the spans of the definitions that
        are not reachable; and the constructs in reachable code whose failure solc does not report."""
        defs = plug.definitions(text)
        sol = fn["solidity"]
        if re.search(r"\busing\s*\{[^}]*\bas\b", quiet):
            spans = [(0, len(text))]        # operators bound to functions: a call needs no name
        else:
            spans, todo = [(sol["start"], sol["end"])], [d for d in defs if d["name"]]
            grew = True
            while grew:
                grew = False
                code = "\n".join(quiet[a:b] for a, b in spans)
                for d in list(todo):
                    if (d["start"], d["end"]) in spans:
                        todo.remove(d)
                    elif re.search(r"(?<![\w$])%s(?![\w$])" % re.escape(d["name"]), code):
                        spans.append((d["start"], d["end"]))
                        todo.remove(d)
                        grew = True
        code = "\n".join(quiet[a:b] for a, b in spans)
        why = []
        if MINUS.search(code):
            why.append("a unary minus (its overflow on the smallest value)")
        if re.search(r"\bnew\b", code):
            why.append("new (the memory it asks for)")
        enums = plug.ENUM.findall(quiet)
        if any(re.search(r"(?<![\w$.])%s\s*\(" % re.escape(e), code) for e in enums):
            why.append("a conversion to an enum (a value out of range)")
        if re.search(r"\bassembly\b", code):
            why.append("inline assembly")
        if re.search(r"\bfunction\s*\(", code):
            why.append("a value of a function type (a call of one that was never assigned)")
        # code in a definition that is not reachable is not about this function
        other = [(d["start"], d["end"]) for d in defs if (d["start"], d["end"]) not in spans
                 and not any(a <= d["start"] and d["end"] <= b for a, b in spans)]
        return spans, other, why

    def run(self, unit, contract, seconds, query_ms):
        ask = {"language": "Solidity", "sources": {"unit.sol": {"content": unit}},
               "settings": {"modelChecker": {
                   "engine": "chc", "targets": TARGETS, "timeout": query_ms, "showUnproved": True,
                   "showProvedSafe": True, "showUnsupported": True, "solvers": ["z3"],
                   "contracts": {"unit.sol": [contract]}}}}
        env = dict(os.environ)
        env["PATH"] = os.path.dirname(self.solver()) + os.pathsep + env.get("PATH", "")
        with tempfile.TemporaryDirectory() as d:
            # nothing is read from disk (the source is in the request) and nothing is executed
            return procs.call([self.tool(), "--standard-json"], input=json.dumps(ask), capture_output=True,
                                  text=True, timeout=seconds, cwd=d, env=env)

    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        if spec.get("raises"):
            return None          # what a revert means is then part of the contract: not stated here
        made = self.harness(text, func, spec)
        if made is None or isinstance(made, dict):
            return made
        unit, plan = made
        query_ms = int(options.get("query_ms", QUERY_MS))
        try:
            r = self.run(unit, plan["contract"], options.get("timeout", 180), query_ms)
        except subprocess.TimeoutExpired:
            return {"status": "inconclusive", "reason": "solc timed out"}
        except OSError as e:
            return {"status": "inconclusive", "reason": "solc could not run: %s" % e}
        try:
            diags = json.loads(r.stdout).get("errors", [])
        except (ValueError, AttributeError):
            return {"status": "inconclusive", "reason": "solc's output was not understood (exit %d)" % r.returncode}
        return self.judge(text, unit, plan, spec, diags, query_ms)

    def judge(self, text, unit, plan, spec, diags, query_ms):
        fn, at, size, swap = plan["fn"], plan["at"], plan["size"], plan["swap"]
        raw = unit.encode("utf-8")
        spans, other, quiet_why = self.reach(text, plan["quiet"], fn)
        scope = "inputs that meet the requires clauses" if plan["requires"] else "every input"
        names = [p for p, _ in plan["params"]]

        def place(d):
            """("added", mark) | ("code", line) | ("apart", line) | ("nowhere", None) for a diagnostic."""
            loc = d.get("sourceLocation") or {}
            start = loc.get("start", -1)
            if loc.get("file") != "unit.sol" or start is None or start < 0:
                return "nowhere", None
            u = len(raw[:start].decode("utf-8", "ignore"))
            if at <= u < at + size:
                rel = u - at
                return "added", next(((w, k) for w, k, a, b in plan["marks"] if a <= rel < b), ("call", 0))
            o = u if u < at else u - size
            if swap is not None and o >= swap:      # back to the offsets of the file as written
                o = max(swap, o - 2)
            line = text.count("\n", 0, o) + 1
            if any(a <= o < b for a, b in spans):
                return "code", line
            return ("apart" if any(a <= o < b for a, b in other) else "code"), line

        def inputs(message):
            # the call that fails: through the added function, or, when no requires clause limits
            # the inputs, a direct call of the function itself (a public function)
            call = last_call(message)
            direct = () if plan["requires"] else (fn["solidity"]["plain"],)
            if not call or call[0] not in (ENTRY,) + direct or len(call[1]) != len(names):
                return None
            try:
                return dict(zip(names, [value(x) for x in call[1]]))
            except ValueError:
                return None

        errors = [d for d in diags if d.get("severity") == "error"]
        if errors:
            where, _ = place(errors[0])
            return {"status": "inconclusive", "reason": "solc could not compile %s: %s" % (
                "the contract as written for it (a clause may not fit Solidity's types)" if where == "added"
                else "the copy of this file in which the function is internal" if swap is not None
                else "this file", " ".join(errors[0].get("message", "").split())[:160])}
        failures, opened, safe, reached, vacuous = [], [], set(), False, False
        for d in diags:
            msg = d.get("message", "")
            if not CHECKER.search(msg):
                continue
            first = msg.split("\n", 1)[0].strip()
            where, item = place(d)
            if where == "apart":
                continue
            ok, bad, maybe = SAFE.match(first), HAPPENS.match(first), MIGHT.match(first)
            if ok:
                if where == "added" and item[0] == "ensures" and ok.group(1) == "Assertion violation":
                    safe.add(item[1])
                elif where == "added" and item[0] == "reach":
                    vacuous = True
                continue
            if where == "added" and item[0] == "reach":
                if bad:
                    reached = True
                else:
                    opened.append("solc could not decide whether any input meets the requires clauses and returns")
                continue
            if where == "added":
                clause = "the call" if item[0] == "call" else "%s clause '%s'" % (item[0], spec[item[0]][item[1]])
                if bad and item[0] == "ensures" and bad.group(1) == "Assertion violation":
                    failures.append({"status": "potential_counterexample", "line": None, "inputs": inputs(msg),
                                     "what": "ensures clause violated: " + spec["ensures"][item[1]],
                                     "reason": "counterexample of solc's CHC engine for %s; not replayed by "
                                               "AnyProof" % scope})
                elif maybe and item[0] == "ensures" and maybe.group(1) == "Assertion violation":
                    opened.append("solc could not prove or refute %s within %d ms" % (clause, query_ms))
                elif bad or maybe:
                    kind = (bad or maybe).group(1).split(" (")[0].lower()
                    got = inputs(msg) if bad else None
                    opened.append("%s cannot be evaluated in 256 bits for every input (%s%s), so it was not "
                                  "checked as written" % (clause, kind, " with %s" % json.dumps(got) if got else ""))
                else:
                    opened.append("%s: %s" % (clause, first[:120]))
                continue
            # in the function, or in code it may reach
            line = item
            if bad:
                got, call = inputs(msg), last_call(msg)
                if got is not None or (plan["only_entry"] and where == "code"):
                    what = bad.group(1).split(" (")[0]
                    failures.append({"status": "potential_counterexample", "line": line, "inputs": got,
                                     "what": "%s%s" % (what[0].lower() + what[1:], "" if what.startswith("Assert")
                                                       else ": the call reverts (Panic)"),
                                     "reason": "counterexample of solc's CHC engine for %s; not replayed by "
                                               "AnyProof" % scope})
                else:
                    opened.append("solc reports %s at line %s for a call through %s, and does not say whether a "
                                  "call of this function can reach it" % (
                                      bad.group(1).split(" (")[0].lower(), line,
                                      call[0] if call else "another function"))
            elif maybe:
                opened.append("solc could not prove or refute %s at line %s within %d ms" % (
                    maybe.group(1).split(" (")[0].lower(), line, query_ms))
            else:
                opened.append("%s%s" % (first[:140], " (line %s)" % line if line else ""))
        if failures:
            failures.sort(key=lambda f: f["inputs"] is None)
            return {"status": "potential_counterexample", "failures": failures[:12]}
        translated = {"requires": plan["requires"], "ensures": plan["ensures"]}
        if opened:
            return {"status": "inconclusive", "translated_contract": translated,
                    "reason": "; ".join(dict.fromkeys(opened))[:600]}
        if not reached:
            return {"status": "inconclusive", "translated_contract": translated, "reason": (
                "solc found no input that meets the requires clauses and returns" if vacuous else
                "solc did not report that any input meets the requires clauses and returns")}
        missing = [c for k, c in enumerate(spec.get("ensures", [])) if k not in safe]
        if missing:
            return {"status": "inconclusive", "translated_contract": translated,
                    "reason": "solc did not report as proved: %s" % "; ".join(missing)[:300]}
        if quiet_why:
            return {"status": "inconclusive", "translated_contract": translated, "reason": (
                "solc proved every ensures clause for every run that returns, but the code uses %s, whose "
                "failure solc 0.9 does not report: freedom from a revert of the language is not established, "
                "so this is not reported as proved" % ", ".join(quiet_why))}
        n = len(plan["ensures"])
        return {"status": "tool_proved", "goals": n, "translated_contract": translated,
                "claim": "for %s on which the function returns, every ensures clause holds; and no checked "
                         "arithmetic overflow or underflow, division by zero, index out of bounds, pop of an "
                         "empty array or failed assert can occur. A revert by require or revert is the function "
                         "declining the input; gas and termination are not covered" % scope,
                "reason": "solc's CHC engine proved %s and every overflow, underflow, division, bounds and assert "
                          "target of the function, for %s (unbounded; clauses evaluated on 256-bit integers with "
                          "their own overflow targets proved safe)%s" % (
                              "the ensures clause" if n == 1 else "all %d ensures clauses" % n if n
                              else "the absence of a language-raised revert", scope,
                              "; in the copy given to solc the function was internal instead of public, so that "
                              "only calls that meet the requires clauses were analysed" if swap is not None else "")}


BACKEND = SolcSmtChecker()
