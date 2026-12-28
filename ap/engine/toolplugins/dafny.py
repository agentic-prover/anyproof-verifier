"""Dafny: the Dafny verifier (Boogie and Z3) on one method, function or predicate of a .dfy file.

What is checked. The declaration's own (native) `requires` / `ensures` / `decreases` clauses and
its loops' `invariant` clauses are the contract; Dafny proves them, together with its own checks
(termination, index in range, division by zero, subset-type, newtype and bv ranges, definite
assignment, reads and modifies frames). AnyProof comment clauses above the declaration are
printed as native clauses by langplugins/dafny.py and added to the declaration's own, in front of
the opening brace of its body, on the same line, so no line of the file moves. A clause that
cannot be printed exactly makes the tool not apply (None). A declaration with no clause at all is
still checked for Dafny's own conditions, and the result says that nothing else was claimed.

The whole file is verified once (`dafny verify --cores 2 --verification-time-limit S
--json-output --log-format "csv;LogFileName=..." unit.dfy`) and the run is kept for the other
declarations of the same text. Diagnostics are read as data (line and column), outcomes per
declaration from the CSV log. `--allow-warnings` is never given.

What a proof rests on, and what is refused. Dafny verifies each declaration against the CONTRACTS
of what it calls, so a proof of the target says nothing unless those are proved too. The
declarations the target can reach are found by name: a name that occurs in reached code makes
every declaration of that name reached (more than the calls, never fewer). The result is
`tool_proved` only if
  - Dafny verified the target and every reached declaration with no error;
  - no warning of Dafny lies in them (a warning in a declaration that is not reached is not about
    this target);
  - nothing in them is assumed: no `assume`, no `expect` (its condition is assumed by the
    verifier and checked only when the program runs), no `{:axiom}`, `{:verify false}`,
    `{:extern}`, `{:termination false}`, no declaration without a body; and `dafny audit`, which
    lists the assumptions Dafny knows of, has no finding in them;
  - the file has no `include`, `refines`, `{:only}` or `{:options}` (they change what is verified
    in ways this reading does not follow);
  - the contract is not empty: the same declaration with `ensures false` added must NOT verify.
    If it does, no input meets the requires clauses (or no run returns), and nothing is claimed.
`decreases *` (termination not proved) in reached code is allowed and stated in the notes; the
claim is then about runs that return.

A failed proof. Dafny's message and line are returned as `inconclusive`. With
`--extract-counterexample` Dafny prints values for the parameters, but warns itself that they
"may be inconsistent or invalid" (seen here: values for which the method in fact meets its
contract, for nonlinear arithmetic, and for a correct loop without an invariant). So they are
returned as `potential_counterexample` only when the body has no loop and calls no method, lemma
or recursive function, every parameter is an int, nat or bool with a printed value, and Dafny
still cannot prove the declaration with the parameters fixed to these values. AnyProof cannot
run Dafny code, so even then it stays "may fail (not reproduced)".
"""
import concurrent.futures
import csv
import json
import os
import re
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import dafny as plug

LIMIT = 20              # seconds Dafny may spend on one assertion batch
WORD = re.compile(r"[A-Za-z_?'][\w?']*")
FILE_WIDE = ((re.compile(r"(?m)^\s*include\b"), "an include of another file (not verified with this one)"),
             (re.compile(r"\brefines\b"), "a module refinement"),
             (re.compile(r"\{:\s*only\b|@VerifyOnly\b"), "{:only}, which keeps Dafny from verifying everything else"),
             (re.compile(r"\{:\s*options\b|@Options\b"), "{:options}, which changes the verifier's options"))
ASSUMED = ((re.compile(r"\bassume\b"), "an assume statement"),
           (re.compile(r"\bexpect\b"), "an expect statement (the verifier assumes its condition; it is checked "
                                       "only when the program runs)"),
           (re.compile(r"\{:\s*axiom\b|@Axiom\b"), "{:axiom}"),
           (re.compile(r"\{:\s*verify\s+false|@Verify\s*\(\s*false"), "{:verify false}"),
           (re.compile(r"\{:\s*extern\b|@Extern\b"), "{:extern}"),
           (re.compile(r"\{:\s*termination\s+false|@AssumeCrossModuleTermination\b"), "{:termination false}"),
           (re.compile(r"\{:\s*(?:trusted|assume_concurrent|concurrent)\b"), "an attribute that states a property "
                                                                          "without proof"))
NONTERM = re.compile(r"\bdecreases\s*\*")
LOOP = re.compile(r"\b(?:while|for|forall|label|break|continue|modify)\b")
_runs = {}


def literal(v):
    if type(v) is bool:
        return "true" if v else "false"
    return str(v) if v >= 0 else "(%d)" % v


class DafnyVerifier(backends.Backend):
    on_request = False      # the only method this language has: asked without being named
    name, langs, method, adapter = "dafny", ("dafny",), backends.DEDUCTIVE, True
    trust = ("the Dafny verifier: its translation of the program to Boogie and Z3's answers, accepted without a "
             "certificate; the declaration's own clauses, and the comment clauses as printed in Dafny by AnyProof. "
             "Every declaration the target can reach by name must be verified too, with no warning and nothing "
             "assumed (assume, expect, {:axiom}, {:verify false}, {:extern}, no body; dafny audit must be silent on "
             "them). What a compiler makes of the code, and code behind {:extern}, are outside the proof")
    install = ("the official release zip of github.com/dafny-lang/dafny (it carries its own .NET runtime and Z3), "
               "unpacked, with `dafny` linked into $ANYPROOF_TOOLS/bin or on the PATH")

    def tool(self):
        return backends.find_tool("dafny")

    def detect(self):
        exe = self.tool()
        v = exe and backends._version([exe, "--version"])
        return v and ("dafny " + v.split("+")[0])[:80]

    # --- running Dafny ---------------------------------------------------------------------
    def environment(self, work):
        env = dict(os.environ)
        home = work
        exe = self.tool()
        if exe:                 # a folder next to the unpacked release, when it can be written
            cand = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(exe))), "dotnet-home")
            try:
                os.makedirs(cand, exist_ok=True)
                if os.access(cand, os.W_OK):
                    home = cand
            except OSError:
                pass
        env.update(DOTNET_CLI_HOME=home, DOTNET_CLI_TELEMETRY_OPTOUT="1", DOTNET_NOLOGO="1",
                   DOTNET_SKIP_FIRST_TIME_EXPERIENCE="1")
        return env

    def run(self, unit, options, only=None, mode="verify"):
        """One run of Dafny on the text `unit`. mode: verify (diagnostics as data and the CSV log),
        audit, or example (plain text with --extract-counterexample). Nothing of the file is run."""
        limit = int(options.get("verify_seconds", LIMIT))
        key = (unit, only, mode, limit)
        if key in _runs:
            return _runs[key]
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "unit.dfy")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(unit)
            log = os.path.join(d, "log.csv")
            if mode == "audit":
                cmd = [self.tool(), "audit", "unit.dfy"]
            else:
                cmd = [self.tool(), "verify", "--cores", "2", "--verification-time-limit", str(limit)]
                cmd += ["--extract-counterexample"] if mode == "example" else [
                    "--json-output", "--log-format", "csv;LogFileName=" + log]
                cmd += (["--filter-symbol", only + "."] if only else []) + ["unit.dfy"]
            try:
                r = procs.call(cmd, capture_output=True, text=True, cwd=d, env=self.environment(d),
                                   stdin=subprocess.DEVNULL, timeout=options.get("timeout", 300))
            except subprocess.TimeoutExpired:
                return {"error": "dafny did not finish in %d seconds" % options.get("timeout", 300)}
            except OSError as e:
                return {"error": "dafny could not run: %s" % e}
            got = {"raw": r.stdout, "diags": [], "rows": [], "finished": False, "said": "", "code": r.returncode}
            if mode == "verify":
                for row in r.stdout.split("\n"):
                    if not row.startswith("{"):
                        continue
                    try:
                        item = json.loads(row)
                    except ValueError:
                        continue
                    v = item.get("value")
                    if item.get("type") == "status" and isinstance(v, str):
                        got["said"] += " " + " ".join(v.split())
                        got["finished"] = got["finished"] or "program verifier finished with" in v
                    elif item.get("type") == "diagnostic" and isinstance(v, dict):
                        at = ((v.get("location") or {}).get("range") or {}).get("start") or {}
                        got["diags"].append({
                            "severity": v.get("severity"), "line": at.get("line"), "char": at.get("character"),
                            "source": v.get("source"), "message": " ".join(str(v.get("defaultFormatMessage", "")).split()),
                            "related": [((((x.get("location") or {}).get("range") or {}).get("start") or {}).get("line"),
                                         (((x.get("location") or {}).get("range") or {}).get("start") or {}).get("character"),
                                         " ".join(str(x.get("defaultFormatMessage", "")).split()))
                                        for x in v.get("relatedInformation") or []]})
                try:
                    with open(log, encoding="utf-8") as fh:
                        for row in list(csv.reader(fh))[1:]:
                            m = len(row) >= 2 and re.fullmatch(r"(.*) \(([^()]*)\)", row[0])
                            if m:
                                got["rows"].append((m.group(1), m.group(2), row[1]))
                except OSError:
                    pass
            elif mode == "audit":
                got["finished"] = "Dafny auditor completed" in r.stdout
                for m in re.finditer(r"(?m)^[^\n(]*\((\d+),(\d+)\): Warning: (.*)$", r.stdout):
                    got["diags"].append({"severity": 2, "line": int(m.group(1)), "char": int(m.group(2)),
                                         "message": " ".join(m.group(3).split()), "related": []})
        if len(_runs) > 24:
            _runs.clear()
        _runs[key] = got
        return got

    # --- what the target rests on ------------------------------------------------------------
    @staticmethod
    def reach(quiet, decls, target):
        """The declarations the target can reach by name, the target first."""
        reached, todo = [target], [d for d in decls if d is not target and d["name"]]
        grew = True
        while grew:
            grew = False
            words = set()
            for d in reached:
                words.update(WORD.findall(quiet[d["start"]:d["end"]]))
            for d in list(todo):
                if any(r["start"] <= d["start"] and d["end"] <= r["end"] for r in reached):
                    todo.remove(d)          # inside a reached container
                elif d["name"] in words:
                    reached.append(d)
                    todo.remove(d)
                    grew = True
        return reached

    def plan(self, text, func, spec):
        """The plan for one target, or a result dict, or None when the tool does not apply."""
        no = lambda why: {"status": "inconclusive", "reason": why}
        L = plug.LANGUAGE
        try:
            decls = plug.declarations(text)
        except langtest.Unreadable as e:
            return no("the file could not be read: %s" % str(e)[:120])
        found = [d for d in decls if plug.entry(d) and d["qual"] == func]
        if not found:
            return None
        if len(found) > 1:
            return no("%s is declared more than once" % func)
        target, quiet = found[0], plug.blank(text)
        for pattern, what in FILE_WIDE:
            if pattern.search(quiet):
                return no("not checked: the file uses %s" % what)
        if re.search(r"\bap_\w*", quiet):
            return no("the file uses a name that starts with ap_")
        if target["body"] is None:
            return no("%s has no body: there is nothing to prove, and its clauses would be assumptions" % func)
        reached = self.reach(quiet, decls, target)
        inner = [d for d in decls if any(r["start"] <= d["start"] and d["end"] <= r["end"] for r in reached)]
        why = []
        for d in inner:
            if d["kind"] in plug.CALLABLE and d["body"] is None:
                why.append("%s, which has no body (its clauses are assumed)" % d["qual"])
        for d in reached:
            code = quiet[d["start"]:d["end"]]
            for pattern, what in ASSUMED:
                m = pattern.search(code)
                if m:
                    why.append("%s at line %d%s" % (what, quiet.count("\n", 0, d["start"] + m.start()) + 1,
                                                   "" if d is target else " (in %s, which %s can reach)" % (d["qual"], func)))
        if why:
            return no("not checked: a proof would rest on %s" % "; ".join(dict.fromkeys(why))[:500])
        added, marks = "", []
        if spec.get("requires") or spec.get("ensures"):
            try:
                req, ens = L.contract(target, spec)
            except (langtest.Unreadable, SyntaxError, ValueError, RecursionError):
                return None          # never check a different claim from the one written
            for kind, items in (("requires", req), ("ensures", ens)):
                for k, c in enumerate(items):
                    piece = " %s %s" % (kind, c)
                    marks.append((kind, k, len(added), len(added) + len(piece)))
                    added += piece
            added += " "
        else:
            req, ens = [], []
        return {"text": text, "quiet": quiet, "decls": decls, "target": target, "reached": reached, "func": func,
                "added": added, "marks": marks, "requires": req, "ensures": ens, "spec": spec,
                "native": plug.clauses(text, quiet, target),
                "nonterm": sorted({d["qual"] for d in reached if NONTERM.search(quiet[d["start"]:d["end"]])})}

    @staticmethod
    def unit(plan, extra=""):
        """(text given to Dafny, offset of what was added, its size)."""
        at, more = plan["target"]["insert"], plan["added"] + extra
        return plan["text"][:at] + more + plan["text"][at:], at, len(more)

    @staticmethod
    def place(plan, unit, at, size, line, char):
        """Where a diagnostic of a run on `unit` lies: ("added", mark or None), ("target", None),
        ("reach", declaration), ("apart", declaration) or ("open", None)."""
        rows = unit.split("\n")
        if not isinstance(line, int) or not 1 <= line <= len(rows):
            return "open", None
        off = sum(len(r) + 1 for r in rows[:line - 1]) + (char if isinstance(char, int) else 0)
        if at <= off < at + size:
            rel = off - at
            return "added", next(((w, k) for w, k, a, b in plan["marks"] if a <= rel < b), None)
        if off >= at + size:
            off -= size
        t = plan["target"]
        if t["start"] <= off < t["end"]:
            return "target", None
        for d in plan["reached"]:
            if d["start"] <= off < d["end"]:
                return "reach", d
        held = [d for d in plan["decls"] if d["start"] <= off < d["end"]]
        if not held:
            return "open", None
        innermost = max(held, key=lambda d: d["start"])
        if innermost["start"] <= t["start"] and t["end"] <= innermost["end"]:
            return "open", None         # the header of a container of the target
        return "apart", innermost

    def target_failed(self, plan, unit, at, size, got):
        """[(message, line, clause or None)] of the errors of a run that are about the target, or
        None when the run did not verify anything."""
        if got.get("error") or not got["finished"]:
            return None
        out = []
        for d in got["diags"]:
            where, item = self.place(plan, unit, at, size, d["line"], d["char"])
            if d["severity"] == 1 and where in ("added", "target"):
                clause = item
                for line, char, _ in d["related"]:
                    w, it = self.place(plan, unit, at, size, line, char)
                    if w == "added" and it:
                        clause = it
                out.append((d, clause))
        if not out and any(n == plan["target"]["qual"] and outcome != "Passed" for n, _, outcome in got["rows"]):
            out.append(({"message": "Dafny did not verify %s" % plan["func"], "line": plan["target"]["line"],
                         "related": []}, None))
        return out

    # --- the result ------------------------------------------------------------------------
    def check(self, text, lang, func, spec, options):
        spec = spec or {}
        if spec.get("raises"):
            return None          # Dafny has no exceptions: a raises clause cannot be stated
        plan = self.plan(text, func, spec)
        if plan is None or "status" in plan:
            return plan
        unit, at, size = self.unit(plan)
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            first = pool.submit(self.run, unit, options)
            second = pool.submit(self.run, text, options, None, "audit")
            got, audit = first.result(), second.result()
        return self.judge(plan, unit, at, size, got, audit, options)

    def judge(self, plan, unit, at, size, got, audit, options):
        func, target, spec = plan["func"], plan["target"], plan["spec"]
        translated = {"requires": plan["requires"], "ensures": plan["ensures"]} if plan["added"] else None
        base = {"native_contract": {k: v for k, v in plan["native"].items() if k in ("requires", "ensures", "decreases")}}
        if translated:
            base["translated_contract"] = translated
        no = lambda why: dict(base, status="inconclusive", reason=why[:700])
        if got.get("error"):
            return no(got["error"])
        if not got["finished"]:
            first = next((d for d in got["diags"] if d["severity"] == 1), None)
            if first is None:
                return no("Dafny did not verify the file: %s" % (got["said"].strip() or "exit %s" % got["code"])[:200])
            where, _ = self.place(plan, unit, at, size, first["line"], first["char"])
            return no("%s: %s (line %s)" % (
                "Dafny does not accept the comment clauses as printed for it" if where == "added"
                else "Dafny could not read or resolve the file", first["message"][:240], first["line"]))

        def clause_text(item):
            return "%s clause '%s'" % (item[0], spec[item[0]][item[1]]) if item else "the added clauses"

        failed = self.target_failed(plan, unit, at, size, got)
        if failed:
            return self.failure(plan, failed, base, options)
        blocks = []
        for d in got["diags"]:
            where, item = self.place(plan, unit, at, size, d["line"], d["char"])
            if where == "apart" or d["severity"] not in (1, 2):
                continue
            kind = "error" if d["severity"] == 1 else "warning"
            spot = "in " + clause_text(item) if where == "added" else "at line %s%s" % (
                d["line"], " in %s, which %s can reach" % (item["qual"], func) if where == "reach" else "")
            blocks.append("Dafny %s %s: %s" % (kind, spot, d["message"][:200]))
        names = {d["qual"] for d in plan["decls"]
                 if any(r["start"] <= d["start"] and d["end"] <= r["end"] for r in plan["reached"])}
        known = {d["qual"] for d in plan["decls"]}
        for name, part, outcome in got["rows"]:
            if outcome != "Passed" and (name in names or name not in known):
                blocks.append("Dafny did not verify %s (%s)" % (name, part))
        if blocks:
            return no("not proved: %s" % "; ".join(dict.fromkeys(blocks)))
        # nothing assumed: Dafny's own list of assumptions must be silent on what the target reaches
        if audit.get("error") or not audit["finished"]:
            return no("Dafny verified %s, but dafny audit, which lists what is assumed, did not run: %s" % (
                func, audit.get("error") or "exit %s" % audit.get("code")))
        notes = []
        for d in audit["diags"]:
            where, item = self.place(plan, plan["text"], 0, 0, d["line"], d["char"])
            if where == "apart":
                continue
            if "decreases *" in d["message"]:
                continue
            blocks.append("dafny audit, line %s: %s" % (d["line"], d["message"][:200]))
        if blocks:
            return no("Dafny verified %s, but something it rests on is assumed: %s" % (func, "; ".join(dict.fromkeys(blocks))))
        if plan["nonterm"]:
            notes.append("termination is not proved (decreases * in %s): the claim is about runs that return"
                         % ", ".join(plan["nonterm"]))
        # the contract must not be empty: with `ensures false` added the target must not verify
        absurd, a2, s2 = self.unit(plan, " ensures false ")
        again = self.run(absurd, options, target["qual"])
        still = self.target_failed(plan, absurd, a2, s2, again)
        if still is None:
            return no("Dafny verified %s, but the check that its contract is not empty did not run: %s" % (
                func, again.get("error") or again.get("said", "").strip()[:160]))
        if not still:
            return no("Dafny also proves `ensures false` for %s: no input meets its requires clauses and types%s, so "
                      "the proof says nothing about the code" % (
                          func, ", or no run returns" if plan["nonterm"] else ""))
        parts = sorted({part for name, part, outcome in got["rows"] if name == target["qual"]})
        rest = sorted(names - {target["qual"]})
        native = base["native_contract"]
        stated = len(native.get("requires", [])) + len(native.get("ensures", [])) + len(plan["requires"]) + len(plan["ensures"])
        claim = "for every input that meets the requires clauses%s: %s; Dafny's own conditions hold (index in range, no " \
                "division by zero, subset-type, newtype and bv ranges, definite assignment, frames)%s" % (
                    " (native and added)" if plan["added"] else "",
                    "every ensures clause holds when it returns" if native.get("ensures") or plan["ensures"]
                    else "nothing is promised about the result (no ensures clause)",
                    "; termination is not proved, so this is about runs that return" if plan["nonterm"]
                    else "; and it terminates")
        reason = "Dafny verified %s%s with no error, no warning and nothing assumed (dafny audit has no finding in " \
                 "them)%s; with `ensures false` added it does not verify, so the contract is not empty%s" % (
                     func, " and the %d declaration%s it can reach (%s)" % (
                         len(rest), "" if len(rest) == 1 else "s", ", ".join(rest)[:160]) if rest else "",
                     "; the comment clauses were added to its own as native clauses" if plan["added"] else "",
                     "" if stated else ". The declaration has no clause: only Dafny's own conditions were proved")
        if notes:
            reason += ". Note: " + "; ".join(notes)
        return dict(base, status="tool_proved", terminates=not plan["nonterm"], goals=len(parts) or 1, notes=notes, claim=claim, reason=reason,
                    relies_on=rest)

    def failure(self, plan, failed, base, options):
        func, target, spec, quiet = plan["func"], plan["target"], plan["spec"], plan["quiet"]
        rows = plan["text"].split("\n")
        told = []
        for d, item in failed:
            msg = d["message"]
            if item:
                msg += " [%s clause '%s']" % (item[0], spec[item[0]][item[1]])
            else:
                for line, _, what in d["related"]:
                    if isinstance(line, int) and 1 <= line <= len(rows):
                        msg += " [%s, line %d: %s]" % (what, line, rows[line - 1].strip()[:80])
            told.append((msg, d.get("line")))
        reason = "Dafny could not prove %s: %s. A failed proof is not a counterexample" % (func, "; ".join(
            "%s (line %s)" % t for t in dict.fromkeys(told))[:500])
        out = dict(base, status="inconclusive", reason=reason)
        if any(re.search(r"timed out|time limit|out of resource|resource limit", m) for m, _ in told):
            return out
        inputs = self.example(plan, options)
        if inputs is None:
            return out
        return dict(base, status="potential_counterexample", failures=[{
            "status": "potential_counterexample", "what": told[0][0], "line": told[0][1], "inputs": inputs,
            "reason": "values from Dafny's counterexample extraction; Dafny still cannot prove %s with its "
                      "parameters fixed to them (its body has no loop and calls no method); not replayed by AnyProof"
                      % func}])

    def example(self, plan, options):
        """{parameter: value} from Dafny's counterexample, or None when it is not good enough to show."""
        target, quiet, decls = plan["target"], plan["quiet"], plan["decls"]
        params = target["params"]
        if not params or any(t not in ("int", "nat", "bool") for _, t in params):
            return None
        body = quiet[target["body"][0]:target["body"][1]]
        words = set(WORD.findall(body))
        if LOOP.search(body):
            return None
        for d in plan["reached"] + [target]:
            if d["kind"] in plug.CALLABLE and d["name"] in words and (
                    d["kind"] not in ("function", "predicate") or d.get("body") is None
                    or d["name"] in WORD.findall(quiet[d["body"][0]:d["body"][1]])):
                return None         # a method or lemma (known by its contract only), or a recursive function
        unit, at, size = self.unit(plan)
        got = self.run(unit, options, target["qual"], "example")
        if got.get("error"):
            return None
        m = re.search(r"initial state:\s*\n\s*assume ([^;\n]*);", got["raw"])
        if not m:
            return None
        values = {}
        for part in m.group(1).split("&&"):
            eq = re.fullmatch(r"\s*\(?\s*(-?\s*\d+|\(-\s*\d+\)|true|false)\s*==\s*([A-Za-z_?'][\w?']*)\s*\)?\s*", part)
            if eq:
                v = eq.group(1).replace(" ", "").strip("()")
                values[eq.group(2)] = (v == "true") if v in ("true", "false") else int(v)
        inputs = {}
        for p, t in params:
            if p not in values or (type(values[p]) is bool) != (t == "bool"):
                return None
            inputs[p] = values[p]
        fixed = " requires %s " % " && ".join("%s == %s" % (p, literal(v)) for p, v in inputs.items())
        pinned, a2, s2 = self.unit(plan, fixed)
        again = self.run(pinned, options, target["qual"])
        still = self.target_failed(plan, pinned, a2, s2, again)
        return inputs if still else None


BACKEND = DafnyVerifier()
