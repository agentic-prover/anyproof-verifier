"""External verifiers behind one interface.

AnyProof is the front door: one contract language in, one set of statuses out.
A backend is an existing verifier for one language. It is optional, detected
at run time, and bound by three rules:

1. It reports through AnyProof's statuses and can never claim more than its
   method establishes. A bounded tool yields ``bounded_no_violation`` (``bounded_proof`` when it covered all inside its limits) unless the run itself showed that nothing was
   left out (every loop ended within the bound, no input was limited, no code was missing; or an induction step
   succeeded): then its result holds for every input and is ``tool_proved``. Otherwise never a
   proof. A deductive tool yields ``tool_proved``, which names the tool as the
   thing trusted and stays distinct from ``model_proved`` and from any
   kernel-checked result.
2. Its inputs are the source bytes and the AnyProof contract. A contract that
   cannot be translated faithfully to the tool's language is not sent.
3. Its name, version, options and trust assumptions are stored with the result.

The built-in engine runs first. A backend is consulted for functions the
engine could not decide, and as an independent second opinion.
"""
import contextlib
import copy
import json
import os
import re
import shutil

from . import procs, state, translate  # noqa: E402  (kept beside the standard imports for readability)
import subprocess
import tempfile

BOUNDED, DEDUCTIVE = "bounded", "deductive"
TESTING = "testing"          # runs generated inputs: a test, never a proof
FINDER = "finder"            # known to miss failures: it proposes inputs, and its finding nothing says nothing


def nothing_found(title, more=""):
    """The one answer of a finder that found nothing."""
    return {"status": "inconclusive", "reason": "%s found nothing; this tool misses some failures, so that is no evidence%s" % (
        title, " (%s)" % more if more else "")}


def _version(cmd, pick=0):
    try:
        r = procs.call(cmd, capture_output=True, text=True, timeout=20)
    except (OSError, subprocess.TimeoutExpired):
        return None
    out = (r.stdout or r.stderr).strip().split("\n")
    return out[pick].strip()[:80] if r.returncode == 0 and out and out[0] else None


class Backend:
    name = ""
    langs = ()
    method = BOUNDED
    compiles_project = ()        # languages whose files it compiles as their project does
    executes_code = False        # True: runs the project's code, so it is opt-in only
    adapter = False              # True once check() is implemented and tested
    trust = ""
    install = ""

    def detect(self):
        return None

    def check(self, text, lang, func, spec, options):
        """Result for one function, or None when this backend does not apply."""
        return None

    def in_project(self, lang, path):
        """Whether it would compile this file where it stands in its project."""
        return bool(lang in self.compiles_project and path and os.path.isfile(path))


UNWINDING = re.compile(r"\.(unwind|recursion)\b")
CBMC_TRUST = ("CBMC's C frontend, its bit-precise encoding and its SAT solver, for the data sizes of this machine; the "
              "contract as translated by AnyProof")
CLAIM = "%sno overflow, division by zero, invalid shift or invalid memory access, for every input"


LIMIT = re.compile(r"at most \d+|up to \d+|has 1 to \d+ elements|^arguments are non-null$|^the fields of objects hold any values")


def within(unwind, assumed=()):
    """The limits inside which a bounded run covered everything, in words; None when it also rests on something that is not
    a limit on sizes (or on null), which is then no bounded proof. `unwind` is the number given to the tool. A `while` loop unwound
    N times is followed to its end for at most N - 1 rounds, since the last copy only tests the condition: N - 1 is what is said."""
    if any(not LIMIT.search(a) for a in assumed):
        return None
    return "; ".join((["loops and recursion up to %d rounds" % (unwind - 1)] if unwind else []) + list(assumed))


def named(res):
    """A bounded result by what its run covered: `within` is set by an adapter only when the tool covered every input and
    every path inside the limits it names. Without it, the search may have stopped anywhere."""
    if res.get("status") != "bounded_no_violation" or not res.get("within"):
        return res
    why = re.sub(r"[;,]? ?(so )?this is not a proof|\.? This is not a proof", "", res.get("reason") or "").rstrip(". ")
    return dict(res, status="bounded_proof", reason="%s. Nothing is claimed beyond these limits" % why)


def nothing_left_out(cmd, cwd, seconds, reach):
    """"all" when a run of CBMC shows its result for every input, "cut" when only for the runs within the loop bound, else
    None. For every input: no failure at all, among them no loop or recursion that
    goes on past the bound and no called function without code, whatever the variables outside functions hold
    (--nondet-static in the command) and with memory that may run out. With `reach`, the marker after the call is the
    one check that must fail."""
    try:
        r = procs.call(cmd, capture_output=True, text=True, timeout=seconds, cwd=cwd)
        items = json.loads(r.stdout)
    except (subprocess.TimeoutExpired, OSError, ValueError):
        return None
    results = next((x["result"] for x in items if isinstance(x, dict) and "result" in x), None)
    said = " ".join(str(x.get("messageText", "")) for x in items if isinstance(x, dict))
    if results is None or r.returncode not in (0, 10) or "no body for" in said:
        return None
    left = [p for p in results if p.get("status") != "SUCCESS"]
    loops = [p for p in left if p.get("status") == "FAILURE" and UNWINDING.search(p.get("property", ""))]
    if [p.get("description") for p in left if p not in loops] != (["anyproof reachable"] if reach else []):
        return None
    return "cut" if loops else "all"


class Cbmc(Backend):
    name, langs, method, adapter = "cbmc", ("c",), BOUNDED, True
    compiles_project = ("c",)
    any_state = ("c",)          # a pass holds for every value of the variables that outlive a call
    trust = ("CBMC's C frontend, its bit-precise encoding and its SAT solver; loops unwound to a fixed bound, "
             "so absence of a violation is not a proof; inputs unconstrained")
    install = "brew install cbmc"
    FLAGS = ["--signed-overflow-check", "--div-by-zero-check", "--bounds-check", "--pointer-check",
             "--undefined-shift-check", "--no-malloc-may-fail", "--json-ui"]
    # CBMC 6 reports a called function without code only with its standard checks on and unwinding assertions not
    # switched off; a loop that goes on past the bound is sorted out below.

    def detect(self):
        return shutil.which("cbmc") and _version(["cbmc", "--version"])

    def harness(self, text, lang, func, spec):
        """A harness that states the written contract exactly, or Untranslatable."""
        from . import api
        f = next((x for x in api.parse_source(text, lang) if x["name"] == func), None)
        if f is None or spec.get("raises"):
            raise translate.Untranslatable("not a plain requires/ensures contract")
        req, ens = translate.contract(spec, dict(f["params"]), f["ret"], translate.C)
        rows = ["%s nondet_anyproof_%d(void);" % (translate.C.ctype(t), k) for k, (_, t) in enumerate(f["params"])]
        rows.append("void anyproof_harness(void) {")
        rows += ["    %s %s = nondet_anyproof_%d();" % (translate.C.ctype(t), n, k)
                 for k, (n, t) in enumerate(f["params"])]
        rows += ["    __CPROVER_assume(%s);" % c for c in req]
        call = "%s(%s);" % (func, ", ".join(n for n, _ in f["params"]))
        rows.append("    " + (call if f["ret"].kind == "void" else "%s result = %s" % (translate.C.ctype(f["ret"]), call)))
        rows += ['    __CPROVER_assert(%s, "anyproof ensures %d");' % (c, k) for k, c in enumerate(ens)]
        rows += ['    __CPROVER_assert(0, "anyproof reachable");', "}"]
        return "\n" + translate.C.HELPERS + "\n".join(rows) + "\n", req, ens

    def check(self, text, lang, func, spec, options):
        """The function as the file stands; where that is not possible, where it stands in its project."""
        path = options.get("path")
        real = lang == "c" and path and os.path.isfile(path)
        first = None if real and (options.get("in_project") or "#include" in text) else self.alone(text, lang, func, spec, options)
        if first is not None and first["status"] != "inconclusive" or not real:
            return first
        from . import cbmc_project
        return cbmc_project.check(path, func, spec, options) or first

    def alone(self, text, lang, func, spec, options):
        from . import api
        made = None
        if spec and (spec.get("requires") or spec.get("ensures") or spec.get("raises")):
            try:
                made = self.harness(text, lang, func, spec)
            except (translate.Untranslatable, KeyError, SyntaxError, ValueError):
                return None      # never check a different claim from the one written
        unwind = int(options.get("unwind", 8))
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "unit.c")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(text + (made[0] if made else ""))
            cmd = ["cbmc", path, "--function", "anyproof_harness" if made else func, "--unwind", str(unwind),
                   "--trace"] + self.FLAGS
            whole = None
            try:
                r = procs.call(cmd, capture_output=True, text=True, timeout=options.get("timeout", 30), cwd=d)
                f = next((x for x in api.parse_source(text, lang) if x["name"] == func), None)
                if f and all(getattr(t, "kind", None) in ("bv", "bool", "float") for _, t in f["params"]):
                    whole = nothing_left_out([x for x in cmd if x not in ("--trace", "--no-malloc-may-fail")] + ["--nondet-static"],
                                             d, options.get("timeout", 30), bool(made))
                from . import cbmc_project
                gb = procs.call([cbmc_project.tool("goto-cc") or "goto-cc", "-c", path, "-o", "unit.gb"], capture_output=True, text=True, timeout=60, cwd=d)
                models = ["the library"] if gb.returncode else cbmc_project.library("unit.gb", d, cbmc_project.words_of(text, func))
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "CBMC timed out"}
            except OSError as e:
                return {"status": "inconclusive", "reason": "CBMC could not run: %s" % e}
        try:
            items = json.loads(r.stdout)
        except ValueError:
            return {"status": "inconclusive", "reason": "CBMC output not understood (exit %d)" % r.returncode}
        results = next((x["result"] for x in items if isinstance(x, dict) and "result" in x), None)
        if results is None or r.returncode not in (0, 10):
            msgs = [x.get("messageText", "") for x in items if isinstance(x, dict) and x.get("messageType") == "ERROR"]
            return {"status": "inconclusive", "reason": "CBMC could not analyse this file: %s" % "; ".join(msgs)[:160]}
        failures, reached, last = [], False, len(text.split("\n"))
        outside = sorted({p["property"].split(".no-body.")[1] for p in results if ".no-body." in p.get("property", "")})
        scope = "inputs that meet the requires clauses" if made and made[1] else "unconstrained inputs"
        for p in results:
            if p.get("status") != "FAILURE" or ".no-body." in p.get("property", "") or UNWINDING.search(p.get("property", "")):
                continue
            loc = p.get("sourceLocation") or {}
            if not loc.get("file", "").endswith("unit.c"):
                continue
            what = p.get("description", p.get("property", ""))
            if what == "anyproof reachable":
                reached = True
                continue
            line = int(loc["line"]) if str(loc.get("line", "")).isdigit() else None
            if what.startswith("anyproof ensures "):
                what, line = "ensures clause violated: " + spec["ensures"][int(what.split()[-1])], None
            failures.append({"status": "potential_counterexample", "what": what,
                             "line": line if line is None or line <= last else None,
                             "inputs": self.inputs(p.get("trace") or [], text, lang, func),
                             "reason": "reported by CBMC for %s; not replayed by AnyProof" % scope})
        if outside and not failures:
            return {"status": "inconclusive", "reason": "CBMC found nothing wrong, but the code of %s is not in the file, so that says "
                                                        "little" % ", ".join(outside[:5])}
        if models and not failures:
            return {"status": "inconclusive", "reason": cbmc_project.MODEL % ", ".join(models[:5])}
        if not failures and cbmc_project.octal(text):
            return {"status": "inconclusive", "reason": cbmc_project.OCTAL}
        if whole == "all" and not failures and (reached or not made):
            return {"status": "tool_proved", "bound": unwind, "trust": CBMC_TRUST, "claim": CLAIM % (
                        "the contract, translated to C, and " if made else ""),
                    "reason": "CBMC checked every input, and every loop ends within %d rounds" % unwind,
                    **({"translated_contract": {"requires": made[1], "ensures": made[2]}} if made else {})}
        if made:
            res = self.judge_contract(made, failures, reached, unwind)
            if whole == "cut" and res["status"] == "bounded_no_violation":
                res["within"] = within(unwind)
            res["trust"] = self.trust.replace("inputs unconstrained", "inputs limited to those meeting the "
                                              "requires clauses, as translated to C by AnyProof")
            return res
        if failures:
            return {"status": "potential_counterexample", "failures": failures[:12]}
        return {"status": "bounded_no_violation", "bound": unwind, "within": within(unwind) if whole == "cut" else None,
                "reason": "CBMC found no violation with loops unwound %d times; this is not a proof" % unwind}

    @staticmethod
    def inputs(trace, text, lang, func):
        """The argument values of CBMC's counterexample, or None when any is not a plain number."""
        from . import api
        f = next((x for x in api.parse_source(text, lang) if x["name"] == func), None)
        if f is None:
            return None
        out = {}
        for name, _ in f["params"]:
            for step in trace:
                # the entry's argument as CBMC chose it: an input step, or the first visible
                # assignment (a hidden one before it is only the zero the variable starts with)
                if step.get("stepType") == "input" and step.get("inputID") == name and step.get("values"):
                    data = step["values"][0].get("data")
                elif step.get("stepType") == "assignment" and step.get("lhs") == name and not step.get("hidden"):
                    data = (step.get("value") or {}).get("data")
                else:
                    continue
                if data is not None:
                    try:
                        out[name] = {"TRUE": 1, "FALSE": 0}[data] if data in ("TRUE", "FALSE") else int(re.sub(r"(?<=\d)[uUlL]+$", "", data))
                    except ValueError:
                        return None
                    break
            if name not in out:
                return None
        return out

    def judge_contract(self, made, failures, reached, unwind):
        if failures:
            return {"status": "potential_counterexample", "failures": failures[:12]}
        if made and not reached:
            return {"status": "inconclusive", "reason": "CBMC found no input that meets the requires clauses and "
                                                        "returns within %d loop iterations" % unwind}
        if made:
            return {"status": "bounded_no_violation", "bound": unwind,
                    "translated_contract": {"requires": made[1], "ensures": made[2]},
                    "reason": "CBMC found no violation of the contract, translated to C, with loops unwound %d "
                              "times; this is not a proof" % unwind}



def find_tool(name, extra=()):
    """A tool on PATH, or in the usual per-user install locations."""
    hit = shutil.which(name)
    if hit:
        return hit
    home = os.path.expanduser("~")
    places = [os.path.join(home, ".cargo", "bin")] + list(extra)
    # verifiers unpacked from their official release: $ANYPROOF_TOOLS/<tool>/**/bin
    for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(home, ".anyproof", "tools")]):
        places.append(os.path.join(base, "bin"))          # links to every tool unpacked there
        for sub in ("bin", os.path.join("release", "bin")):
            places.append(os.path.join(base, name, sub))
    opam = os.path.join(home, ".opam")
    if os.path.isdir(opam):
        places += sorted(os.path.join(opam, d, "bin") for d in os.listdir(opam) if not d.startswith("."))
    for d in places:
        cand = os.path.join(d, name)
        if os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    return None


C_WORDS = {"if", "while", "for", "switch", "return", "sizeof", "do", "else", "case", "defined"}


def acsl_contract(text, line):
    """True when an ACSL function contract sits directly above the given line."""
    lines = text.split("\n")
    i = line - 2
    block = []
    while i >= 0:
        cur = lines[i].strip()
        if not cur:
            i -= 1
            continue
        if cur.startswith("//"):
            block.append(cur)
            i -= 1
            continue
        if cur.endswith("*/"):
            part = []
            while i >= 0:
                part.append(lines[i])
                if "/*" in lines[i]:
                    break
                i -= 1
            if any("/*@" in x for x in part):
                block += part
            i -= 1
            continue
        break
    body = "\n".join(block)
    return ("/*@" in body or "//@" in body) and re.search(r"\b(requires|ensures|assigns|behavior)\b", body) is not None


class FramaC(Backend):
    name, langs, method, adapter = "frama-c-wp", ("c",), DEDUCTIVE, True
    whole_file = True
    trust = ("Frama-C's C frontend, WP's typed memory model (which assumes the separation hypotheses it prints), "
             "the RTE plug-in's list of runtime errors, and the Alt-Ergo prover; alignment and function-pointer "
             "validity are not checked")
    install = "opam install frama-c alt-ergo"
    BAD = re.compile(r"\[wp\] \[(Timeout|Failed|Unknown|Stepout|NoResult|Unsuccess)\] (\S+)")

    def detect(self):
        self.exe = find_tool("frama-c")
        return self.exe and _version([self.exe, "-version"])

    def prove(self, path, func, timeout, unset=True):
        env = dict(os.environ)
        env["PATH"] = os.path.dirname(self.exe) + os.pathsep + env.get("PATH", "")
        cmd = [self.exe, "-wp", "-wp-rte", "-wp-fct", func, "-wp-timeout", "6", "-wp-prover", "alt-ergo",
               "-wp-cache", "none"] + (["-rte-initialized=@all"] if unset else []) + [path]
        try:
            r = procs.call(cmd, capture_output=True, text=True, timeout=timeout, env=env,
                               cwd=os.path.dirname(path))
        except subprocess.TimeoutExpired:
            return {"status": "inconclusive", "reason": "Frama-C timed out"}
        except OSError as e:
            return {"status": "inconclusive", "reason": "Frama-C could not run: %s" % e}
        out = r.stdout
        m = re.search(r"Proved goals:\s+(\d+)\s*/\s*(\d+)", out)
        if r.returncode != 0 or not m:
            err = re.search(r"\[kernel\].*(?:error|failure).*", out)
            return {"status": "inconclusive",
                    "reason": "Frama-C could not analyse this file" + (": " + err.group(0)[:120] if err else "")}
        proved, total = int(m.group(1)), int(m.group(2))
        open_goals = [g for _, g in self.BAD.findall(out)]
        notes = sorted(set(re.findall(r"Warning: (Skipped RTE guards[^\n]*)", out)))
        if "Memory model hypotheses" in out:
            notes.append("WP's memory model hypotheses for this function must hold at every call")
        if total == 0:
            return {"status": "inconclusive", "reason": "Frama-C generated no proof goal for this function"}
        if proved == total and not open_goals:
            return {"status": "tool_proved", "goals": total, "notes": notes,
                    "claim": "the ACSL contract in the source and absence of the runtime errors RTE checks",
                    "reason": "all %d goals proved by Frama-C/WP" % total}
        return {"status": "inconclusive", "goals": total, "proved_goals": proved, "open_goals": open_goals[:12],
                "notes": notes, "reason": "Frama-C/WP proved %d of %d goals; an open goal is not a counterexample"
                                          % (proved, total)}

    @staticmethod
    def unset(text, func):
        """May the function read a variable before it has a value? WP gives such a read some fixed value, so that `x - x` is 0;
        then RTE's own check is asked for. It also asks this of memory the caller hands over, which no contract here states, so
        it is left out where every local variable has a value from the start."""
        from . import front_ts
        todo = [n for n in front_ts.parser("c").parse(text.encode()).root_node.children if n.type == "function_definition"
                and (d := n.child_by_field_name("declarator")) is not None and re.search(r"\b%s\s*\(" % re.escape(func), d.text.decode())]
        if len(todo) != 1 or todo[0].has_error or re.search(r"^[ \t]*#[ \t]*define\b", text, re.M):     # a macro can hide a declaration
            return True
        while todo:
            n = todo.pop()
            if n.type in ("goto_statement", "switch_statement") or n.type == "declaration" and (
                    not n.children_by_field_name("declarator")
                    or any(c.type != "init_declarator" for c in n.children_by_field_name("declarator"))):
                return True
            if n.type == "call_expression" and "alloc" in n.child_by_field_name("function").text.decode():
                return True
            todo += n.children
        return False

    # int b : 3 = 178 holds 2, and WP (33.0) proves that it does not
    BITS = re.compile(r"(?:\b\w+\s+\w+|\b(?:int|unsigned|signed|char|short|long|_Bool|bool))\s*:\s*\w+\s*[;,]")

    @staticmethod
    def strings(text, func):
        """Does the function reach a string literal? WP (33.0) takes each of its characters for 0, used directly, through a
        pointer or as the first value of an array, so that `"abc"[1] == 0` is proved."""
        from . import cbmc_project
        from .toolplugins.cpachecker import plain
        code = plain(text)
        return any('"' in line and not re.match(r"\s*#\s*include\b", line) for line in re.findall(r"^[ \t]*#(?:[^\n]*\\\n)*[^\n]*", code, re.M)) or any(
            '"' in x for x in cbmc_project.used(code, func) or [code])

    def assist_file(self, text, lang, report, version, options):
        from . import api
        from .toolplugins.cpachecker import plain
        try:
            funcs = {f["name"]: f for f in api.parse_source(text, lang)}
        except (SyntaxError, ValueError, RecursionError):
            return
        specs = report.get("specs") or {}
        original = text
        todo, inserted = [], {}
        for entry in report["functions"]:
            f = funcs.get(entry["name"])
            if f is None:
                continue
            has = acsl_contract(text, f["line"])
            spec = specs.get(entry["name"])
            if spec:
                # An AnyProof contract goes to Frama-C only as an exact ACSL translation.
                if has or entry["status"] not in UNDECIDED:
                    continue
                try:
                    req, ens = translate.contract(spec, dict(f["params"]), f["ret"], translate.Acsl)
                except translate.Untranslatable:
                    continue
                inserted[f["line"]] = "/*@ %s */ " % " ".join(
                    ["requires %s;" % c for c in req] + ["ensures %s;" % c for c in ens])
                todo.append((entry, f, False))
            elif has or entry["status"] in UNDECIDED:
                todo.append((entry, f, has))
        if not todo:
            return
        if inserted:
            rows = text.split("\n")
            for line, block in inserted.items():
                rows[line - 1] = block + rows[line - 1]
            text = "\n".join(rows)
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "unit.c")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(text)
            results = {}
            for entry, f, has in todo[:int(options.get("max_functions", 40))]:
                results[entry["name"]] = self.prove(path, entry["name"], options.get("timeout", 90), self.unset(text, entry["name"]))
        names = set(funcs)
        for entry, f, has in todo:
            res = results.get(entry["name"])
            if res is None:
                continue
            if res["status"] == "tool_proved" and self.strings(original, entry["name"]):
                res = {"status": "inconclusive", "reason": "Frama-C/WP proved all goals, but it takes the characters of a string literal for 0, and the function uses one"}
            if res["status"] == "tool_proved" and self.BITS.search(plain(original)):
                res = {"status": "inconclusive", "reason": "Frama-C/WP proved all goals, but it reads the first value of a signed bit-field differently, and the file declares bit-fields"}
            called = set(re.findall(r"\b([A-Za-z_]\w*)\s*\(", f.get("source", ""))) - C_WORDS - {entry["name"]}
            outside = sorted(c for c in called if c not in names and not c.startswith("__"))
            res["acsl_contract"] = has
            if f["line"] in inserted:
                res["translated_contract"] = inserted[f["line"]].strip()
                if res["status"] == "tool_proved":
                    res["claim"] = "the contract, translated to ACSL, and absence of the runtime errors RTE checks"
            res["calls"] = sorted(called & names)
            res["external_calls"] = outside
            entry["backend"] = {"tool": self.name, "version": version, "method": self.method, "trust": self.trust,
                                **res}
            if res["status"] == "inconclusive" and not has:
                continue
            entry["engine_status"], entry["engine_reason"] = entry["status"], entry.get("reason")
            if has:
                entry["engine_note"] = "the built-in engine does not read ACSL; its verdict ignores this contract"
            entry["status"], entry["reason"] = res["status"], res["reason"]
        # A proof that used another function's contract holds only if that contract is proved too.
        status = {e["name"]: e["status"] for e in report["functions"]}
        changed = True
        while changed:
            changed = False
            for entry in report["functions"]:
                b = entry.get("backend") or {}
                if entry["status"] != "tool_proved" or b.get("tool") != self.name:
                    continue
                weak = [c for c in b.get("calls", []) if status.get(c) not in ("tool_proved", "model_proved")]
                if weak or b.get("external_calls"):
                    entry["status"] = status[entry["name"]] = "conditional"
                    entry["reason"] = "proved by Frama-C/WP assuming the contracts of %s" % ", ".join(
                        weak + b.get("external_calls", []))
                    changed = True


class Kani(Backend):
    name, langs, method, adapter = "kani", ("rust",), BOUNDED, True
    trust = ("Kani's translation of Rust MIR and CBMC's bit-precise encoding; exhaustive over all inputs only when "
             "every loop is fully unwound within the bound, which Kani checks")
    install = "cargo install --locked kani-verifier, then cargo kani setup"
    compiles_project = ("rust",)
    CUT = ("this version of Kani turns a floating-point number that is out of range into a wrong whole number, where Rust takes "
           "the nearest one; 0.69 does not")

    @staticmethod
    def cuts_floats(version):
        """Versions before 0.69 (seen in 0.67) compute `3e10 as i32` as C might, not as Rust does."""
        m = re.search(r"(\d+)\.(\d+)", version or "")
        return not m or (int(m[1]), int(m[2])) < (0, 69)

    def in_project(self, lang, path):
        from . import kani_project
        return bool(lang == "rust" and path and os.path.isfile(path) and find_tool("cargo-kani") and kani_project.in_crate(path))

    def assist_crate(self, text, report, version, options):
        """Every open function of the file where it stands in its crate; methods and functions of inner modules, which
        AnyProof's own method does not list, are added to the report."""
        from . import kani_project, project, universal
        specs, entries, wanted, lines = report.get("specs") or {}, {}, {}, text.split("\n")
        mine = {(e["name"].replace("::", "."), e.get("line")): e for e in report["functions"]}
        for f in kani_project.listed(text):
            entry = mine.get((f["name"].replace("::", "."), f["line"]))
            if entry is None:
                if any(n == f["name"].replace("::", ".") for n, _ in mine):
                    continue            # two of one name: which one is meant is not plain
                read = set()
                spec = project.spec_above(lines, f["line"], "rust", read=read)
                spec = {k: [universal.c_ops(c) for c in v] if isinstance(v, list) else v for k, v in spec.items()}
                entry = {"name": f["name"], "line": f["line"], "status": "unsupported", "properties": [],
                         "reason": "a method or a function of an inner module, which AnyProof's own method does not read", "contract_lines": sorted(read)}
                report["functions"].append(entry)
            else:
                spec = specs.get(entry["name"])
            if entry["status"] in UNDECIDED and not entry.get("engine_note"):
                entries[f["name"]], wanted[f["name"]] = entry, spec or None
        for name, res in (kani_project.check_many(options["path"], wanted, options) if wanted else {}).items():
            entry = entries[name]
            entry["backend"] = {"tool": self.name, "version": version, "method": self.method, "trust": self.trust, **res}
            if res["status"] != "inconclusive":
                entry["engine_status"], entry["engine_reason"] = entry["status"], entry.get("reason")
                entry["status"], entry["reason"] = res["status"], res["reason"]
    RUST = {("bv", 8, True): "i8", ("bv", 16, True): "i16", ("bv", 32, True): "i32", ("bv", 64, True): "i64",
            ("bv", 8, False): "u8", ("bv", 16, False): "u16", ("bv", 32, False): "u32", ("bv", 64, False): "u64"}

    def detect(self):
        self.exe = find_tool("kani")
        return self.exe and _version([self.exe, "--version"])

    def assist_file(self, text, lang, report, version, options):
        from . import api
        if self.in_project(lang, options.get("path")):
            return self.assist_crate(text, report, version, options)
        try:
            funcs = {f["name"]: f for f in api.parse_source(text, lang)}
        except (SyntaxError, ValueError, RecursionError):
            return
        specs = report.get("specs") or {}
        for entry in report["functions"]:
            f = funcs.get(entry["name"])
            if f is None or entry["status"] not in UNDECIDED:
                continue
            spec, req, ens = specs.get(entry["name"]), [], []
            if spec:
                try:
                    req, ens = translate.contract(spec, dict(f["params"]), f["ret"], translate.Rust)
                except translate.Untranslatable:
                    continue    # never check a different claim from the one written
            made = self.inputs(f)
            if made is None or (made[2] and (req or ens)):
                continue        # an input the harness cannot build, or a contract over a sequence
            res = self.run(text, entry["name"], made, options, req, ens,
                           (spec or {}).get("ensures", []), f["ret"] is not None and f["ret"].kind != "void")
            if res["status"] in ("tool_proved", "bounded_no_violation") and self.cuts_floats(version) and re.search(
                    r"\bf(?:32|64)\b|\d\.\d|\d[eE][-+]?\d", text) and re.search(r"\bas\b", text):
                res = {"status": "inconclusive", "reason": "Kani found nothing wrong, but " + self.CUT}
            entry["backend"] = {"tool": self.name, "version": version, "method": self.method, "trust": self.trust,
                                **res}
            if res["status"] != "inconclusive":
                entry["engine_status"], entry["engine_reason"] = entry["status"], entry.get("reason")
                entry["status"], entry["reason"] = res["status"], res["reason"]

    PRIM = r"(?:i8|i16|i32|i64|u8|u16|u32|u64|usize|isize|bool)"
    SLICE = 4       # the longest slice or vector the harness builds

    def inputs(self, f):
        """Harness rows that build every argument, the argument list, and whether
        sequences were bounded. None when a parameter's type is not handled."""
        src = f.get("source", "")
        start = src.find("(")
        depth, end = 0, -1
        for i in range(start, len(src)):
            depth += src[i] in "([<" 
            depth -= src[i] in ")]>"
            if depth == 0:
                end = i
                break
        if start < 0 or end < 0:
            return None
        parts, depth, cur = [], 0, ""
        for ch in src[start + 1:end]:
            depth += ch in "([<"
            depth -= ch in ")]>"
            if ch == "," and depth == 0:
                parts.append(cur)
                cur = ""
            else:
                cur += ch
        parts = [p.strip() for p in parts + [cur] if p.strip()]
        if len(parts) != len(f["params"]):
            return None
        rows, args, bounded = [], [], False
        for (name, _), part in zip(f["params"], parts):
            if ":" not in part:
                return None
            ty = part.split(":", 1)[1].strip()
            if re.fullmatch(self.PRIM, ty) or re.fullmatch(r"\[\s*%s\s*;\s*\d+\s*\]" % self.PRIM, ty):
                rows.append("    let %s: %s = kani::any();" % (name, ty))
                args.append(name)
                continue
            m = re.fullmatch(r"(&\s*(?:mut\s+)?)?(?:\[\s*(%s)\s*\]|Vec\s*<\s*(%s)\s*>)" % (self.PRIM, self.PRIM), ty)
            if not m or (m.group(2) and not m.group(1)):
                return None
            borrow, vec = (m.group(1) or "").replace(" ", ""), bool(m.group(3))
            bounded = True
            rows.append("    let %s_all: [%s; %d] = kani::any();" % (name, m.group(2) or m.group(3), self.SLICE))
            rows.append("    let %s_len: usize = kani::any();" % name)
            rows.append("    kani::assume(%s_len <= %d);" % (name, self.SLICE))
            if vec or borrow == "&mut":
                rows.append("    let mut %s_own = %s_all[..%s_len].to_vec();" % (name, name, name))
                args.append({"": "%s_own", "&": "&%s_own", "&mut": "&mut %s_own"}[borrow] % name if vec else
                            "&mut %s_own[..]" % name)
            else:
                args.append("&%s_all[..%s_len]" % (name, name))
        return rows, args, bounded

    def run(self, text, func, made, options, req=(), ens=(), clauses=(), has_result=True):
        unwind = int(options.get("unwind", 12))
        setup, args, bounded = made
        rows = list(setup) + ["    kani::assume(%s);" % c for c in req]
        rows.append("    %s%s(%s);" % ("let result = " if has_result else "", func, ", ".join(args)))
        if req or ens:
            rows.append('    kani::cover!(true, "anyproof reachable");')
            rows += ['    assert!(%s, "anyproof ensures %d");' % (c, k) for k, c in enumerate(ens)]
        harness = ("\n" + translate.Rust.HELPERS + "#[cfg(kani)]\n#[kani::proof]\nfn anyproof_harness() {\n"
                   + "\n".join(rows) + "\n}\n")
        env = dict(os.environ)
        env["PATH"] = os.pathsep.join([os.path.dirname(self.exe), "/opt/homebrew/opt/rustup/bin",
                                       env.get("PATH", "")])
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "unit.rs")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write("#![allow(dead_code, unused)]\n" + text + harness)
            cmd = [self.exe, path, "--harness", "anyproof_harness", "--default-unwind", str(unwind)]
            try:
                r = procs.call(cmd, capture_output=True, text=True, timeout=options.get("timeout", 120),
                                   cwd=d, env=env)
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "Kani timed out"}
            except OSError as e:
                return {"status": "inconclusive", "reason": "Kani could not run: %s" % e}
        out = r.stdout + r.stderr
        if "VERIFICATION:- SUCCESSFUL" in out and (req or ens):
            if not re.search(r"cover\.\d+\s*\n\s*- Status: SATISFIED", out):
                return {"status": "vacuous", "reason": "Kani found no input that satisfies the requires clauses"}
            return {"status": "tool_proved", "bound": unwind, "translated_contract": {"requires": list(req),
                                                                                     "ensures": list(ens)},
                    "claim": "the contract, translated to Rust, and no panic or overflow for any input that "
                             "meets the requires clauses",
                    "reason": "Kani checked every input with all loops fully unwound (bound %d)" % unwind}
        if "VERIFICATION:- SUCCESSFUL" in out and bounded:
            return {"status": "bounded_no_violation", "bound": unwind,
                    "bounds": "slices and vectors up to %d elements" % self.SLICE,
                    "within": "slices and vectors up to %d elements" % self.SLICE,
                    "reason": "Kani found no panic, overflow or out-of-bounds access for slices and vectors up to "
                              "%d elements, with every loop fully unwound; longer inputs were not explored"
                              % self.SLICE}
        if "VERIFICATION:- SUCCESSFUL" in out:
            return {"status": "tool_proved", "bound": unwind,
                    "claim": "no panic, overflow or out-of-bounds access for any input",
                    "reason": "Kani checked every input with all loops fully unwound (bound %d)" % unwind}
        if "VERIFICATION:- FAILED" in out:
            failed = re.findall(r"Failed Checks: ([^\n]+)", out)
            if failed and all("unwinding assertion" in x for x in failed):
                return {"status": "inconclusive",
                        "reason": "Kani could not finish the loops within %d iterations" % unwind}
            real = [x for x in failed if "unwinding assertion" not in x]
            for k, c in enumerate(clauses):
                real = [x.replace('"anyproof ensures %d"' % k, "ensures clause violated: " + c) for x in real]
            return {"status": "potential_counterexample",
                    "failures": [{"status": "potential_counterexample", "what": x.strip()[:160], "line": None,
                                  "reason": "reported by Kani%s; not replayed by AnyProof" % (
                                      " for inputs up to %d elements" % self.SLICE if bounded else "")}
                                 for x in real[:12]],
                    "reason": ""}
        return {"status": "inconclusive", "reason": "Kani could not analyse this file"}


def java_layout(text):
    """(package, {(method name, line): binary class name}) for a Java source."""
    from . import front_ts
    root = front_ts.parser("java").parse(text.encode()).root_node
    package, where = "", {}

    def walk(node, chain):
        nonlocal package
        for c in node.children:
            if c.type == "package_declaration":
                package = "".join(x.text.decode() for x in c.children if x.type in ("scoped_identifier", "identifier"))
            if c.type in ("class_declaration", "interface_declaration", "enum_declaration", "record_declaration"):
                name = c.child_by_field_name("name").text.decode()
                walk(c, chain + [name])
            elif c.type == "method_declaration" and chain:
                where[(c.child_by_field_name("name").text.decode(), c.start_point[0] + 1)] = "$".join(chain)
            else:
                walk(c, chain)
    walk(root, [])
    return package, where


class Jbmc(Backend):
    """JBMC on the compiled classes of the project: see jbmc_project."""
    name, langs, method, adapter = "jbmc", ("java",), BOUNDED, True
    compiles_project = ("java",)        # it reads every name as the compiler does in the project
    sees_state = True                   # and looks for state itself, in the compiled code (java_steady)
    trust = ("javac's bytecode, JBMC's model of the Java library and CBMC's encoding; inputs are assumed non-null, "
             "arrays, strings and object graphs are bounded in size, loops in iterations")
    install = "brew install cbmc"

    def detect(self):
        self.exe = find_tool("jbmc")
        return self.exe and shutil.which("javac") and _version([self.exe, "--version"])

    def assist_file(self, text, lang, report, version, options):
        from . import jbmc_project
        specs = report.get("specs") or {}
        todo = [e for e in report["functions"] if e["status"] in UNDECIDED and not e.get("engine_note")]
        count = {}
        for e in report["functions"]:
            count[e["name"]] = count.get(e["name"], 0) + 1
        with tempfile.TemporaryDirectory() as d:
            path = options.get("path")
            if not path or not os.path.isfile(path):
                path = os.path.join(d, "ApText.java")
                with open(path, "w", encoding="utf-8") as fh:
                    fh.write(text)
            for e in todo[:int(options.get("max_functions", 40))]:
                spec = specs.get(e["name"])
                if spec and count[e["name"]] > 1:
                    continue            # clauses are kept by name, so it is not known which of the methods they describe
                res = jbmc_project.check(path, text, e["name"], e.get("line"), spec, options)
                if res is None:
                    continue
                e["backend"] = {"tool": self.name, "version": version, "method": self.method, "trust": self.trust, **res}
                if res["status"] != "inconclusive":
                    e["engine_status"], e["engine_reason"] = e["status"], e.get("reason")
                    e["status"], e["reason"] = res["status"], res["reason"]


class Esbmc(Backend):
    """ESBMC on C++ that uses the standard library. The harness states the written contract over
    nondeterministic inputs; a list parameter gets a nondeterministic length up to a bound."""
    name, langs, method, adapter = "esbmc", ("cpp",), BOUNDED, True
    trust = ("ESBMC's C++ frontend, its models of the standard library and its SMT solver; loops unwound to a "
             "fixed bound and lists limited to a fixed length, so absence of a violation is not a proof; the "
             "contract as translated to C++ by AnyProof")
    install = "release from github.com/esbmc/esbmc, unpacked under ~/.anyproof/tools/esbmc"
    UNWIND, LENGTH = 8, 4

    def tool(self):
        return find_tool("esbmc")

    def detect(self):
        exe = self.tool()
        return exe and _version([exe, "--version"])

    def harness(self, text, func, spec, reach):
        from . import langtest
        from .langplugins import cpp as plug
        L = plug.LANGUAGE
        if any(re.search(pat, text, re.M) for pat in L.refuse):
            raise translate.Untranslatable("the file reaches outside the function")
        fn = next((f for f in L.functions(text) if f["name"] == func), None)
        if fn is None or spec.get("raises"):
            raise translate.Untranslatable("not a plain requires/ensures contract")
        kinds = [L.kind(t) if t else None for _, t in fn["params"]]
        if any(k not in ("int", "bool", "list:int") for k in kinds):
            raise translate.Untranslatable("a parameter that is not an integer, a bool or a list of integers")
        void = L.bare(fn["ret"]) == "void"
        if not void and L.kind(fn["ret"]) is None:
            raise translate.Untranslatable("the result type")
        params = [p for p, _ in fn["params"]]
        try:
            req = [L.expr(langtest.clause_tree(c), params) for c in spec.get("requires", [])
                   if not re.match(r"^\s*separate\(", c)]
            ens = [L.expr(langtest.clause_tree(c), params) for c in spec.get("ensures", [])]
        except langtest.Unreadable as e:
            raise translate.Untranslatable(str(e))
        glob, body = [], []
        for (p, t), k in zip(fn["params"], kinds):
            ct = L.ctype(t)
            if k == "list:int":
                inner = L.bare(re.match(r"^(?:std::)?vector<\s*(.+?)\s*>$", ct).group(1))
                glob.append("unsigned ap_in_%s_n; %s" % (p, " ".join("%s ap_in_%s_%d;" % (inner, p, i) for i in range(self.LENGTH))))
                body.append("    %s %s; ap_in_%s_n = nondet_uint(); __ESBMC_assume(ap_in_%s_n <= %d);" % (ct, p, p, p, self.LENGTH))
                for i in range(self.LENGTH):
                    body.append("    if (ap_in_%s_n > %d) { ap_in_%s_%d = (%s)%s; %s.push_back(ap_in_%s_%d); }" % (
                        p, i, p, i, inner, "nondet_long()" if inner in L.WIDE else "nondet_int()", p, p, i))
            elif k == "bool":
                glob.append("int ap_in_%s;" % p)
                body.append("    ap_in_%s = nondet_bool() ? 1 : 0; bool %s = ap_in_%s != 0;" % (p, p, p))
            else:
                glob.append("%s ap_in_%s;" % (ct, p))
                body.append("    ap_in_%s = (%s)%s; %s %s = ap_in_%s;" % (
                    p, ct, "nondet_long()" if ct in L.WIDE else "nondet_int()", ct, p, p))
        body += ["    __ESBMC_assume(%s);" % c for c in req]
        body += ["    auto %s = %s;" % (L.old_name(p), p) for p in params]
        call = "%s(%s);" % (func, ", ".join(params))
        body.append("    " + (call if void else "auto result = " + call))
        body += ['    __ESBMC_assert(%s, "anyproof ensures %d");' % (c, j) for j, c in enumerate(ens)]
        if reach:
            body = [b for b in body if "anyproof ensures" not in b] + ['    __ESBMC_assert(0, "anyproof reachable");']
        pre = r"""
#include <type_traits>
#include <vector>
struct ap_noclause {};
template <class T> auto ap_v(const T& x) {
    if constexpr (std::is_integral_v<T> && !std::is_same_v<T, bool>) return (long long)x; else return x; }
template <class C> auto ap_at(const C& c, long long i) { __ESBMC_assume(i >= 0 && i < (long long)c.size()); return ap_v(c[(size_t)i]); }
template <class F> bool ap_all(long long lo, long long hi, F f) { for (long long k = lo; k < hi; k++) if (!f(k)) return false; return true; }
template <class F> bool ap_any(long long lo, long long hi, F f) { for (long long k = lo; k < hi; k++) if (f(k)) return true; return false; }
template <class C, class F> bool ap_each(bool every, const C& c, F f) { for (const auto& e : c) { if (f(e) != every) return !every; } return every; }
static long long ap_abs(long long a) { return a < 0 ? -a : a; }
static long long ap_min(long long a, long long b) { return a < b ? a : b; }
static long long ap_max(long long a, long long b) { return a > b ? a : b; }
static long long ap_tdiv(long long a, long long b) { __ESBMC_assume(b != 0); return a / b; }
static long long ap_rem(long long a, long long b) { __ESBMC_assume(b != 0); return a % b; }
static long long ap_fdiv(long long a, long long b) { __ESBMC_assume(b != 0); long long q = a / b; return (a % b != 0 && ((a < 0) != (b < 0))) ? q - 1 : q; }
static long long ap_fmod(long long a, long long b) { return a - b * ap_fdiv(a, b); }
int nondet_int(); long nondet_long(); unsigned nondet_uint(); bool nondet_bool();
"""
        return (text + pre + "\n".join(glob) + "\nint main() {\n" + "\n".join(body) + "\n    return 0;\n}\n",
                fn, kinds)

    def run(self, program, d, seconds, how=None):
        path = os.path.join(d, "unit.cpp")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(program)
        return procs.call([self.tool(), path, "--std", "c++17", "--overflow-check"] + (how or [
                               "--unwind", str(self.UNWIND), "--no-unwinding-assertions"]),
                              capture_output=True, text=True, timeout=seconds, cwd=d)

    def check(self, text, lang, func, spec, options):
        if not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        try:
            program, fn, kinds = self.harness(text, func, spec, False)
            reach = self.harness(text, func, spec, True)[0]
        except (translate.Untranslatable, KeyError, SyntaxError, ValueError, AttributeError):
            return None          # never check a different claim from the one written
        limit = options.get("timeout", 60)
        with tempfile.TemporaryDirectory() as d:
            try:
                r = self.run(program, d, limit)
                out = r.stdout + r.stderr
                if "VERIFICATION SUCCESSFUL" in out:
                    r2 = self.run(reach, d, limit)
                    if "VERIFICATION FAILED" not in r2.stdout + r2.stderr:
                        return {"status": "inconclusive", "reason": "ESBMC found no input that meets the requires "
                                "clauses and returns within %d loop iterations" % self.UNWIND}
                    clauses = " ".join(spec.get("requires", []) + spec.get("ensures", []))
                    if "list:int" not in kinds and not re.search(r"[/%\[]", clauses) and "no body for" not in out:
                        try:        # lists are limited in length, and a clause that divides assumes its divisor: no proof then
                            r3 = self.run(program, d, min(limit, 30), ["--k-induction", "--max-k-step", "8"])
                        except subprocess.TimeoutExpired:
                            r3 = None
                        got = r3.stdout + r3.stderr if r3 else ""
                        step = re.search(r"Solution found by the (inductive step|forward condition) \(k = (\d+)\)", got)
                        if "VERIFICATION SUCCESSFUL" in got and step and "no body for" not in got:
                            return {"status": "tool_proved", "bound": int(step[2]), "trust": "ESBMC's C++ frontend, its k-induction and "
                                    "its SMT solver; the contract as translated to C++ by AnyProof",
                                    "claim": "the contract, translated to C++, and no overflow or invalid memory access, for every input",
                                    "reason": "ESBMC proved it %s (k = %s)" % ("by induction over the loops" if step[1] == "inductive step"
                                              else "with every loop followed to its end", step[2])}
            except subprocess.TimeoutExpired:
                return {"status": "inconclusive", "reason": "ESBMC timed out"}
            except OSError as e:
                return {"status": "inconclusive", "reason": "ESBMC could not run: %s" % e}
        bound = "loops unwound %d times and lists of at most %d elements" % (self.UNWIND, self.LENGTH)
        if "VERIFICATION SUCCESSFUL" in out:
            from . import state
            clean = "no body for" not in out and not re.search(r"[/%\[]", clauses) and not state.reason(text, "cpp", func)
            return {"status": "bounded_no_violation", "bound": self.UNWIND, "within": within(self.UNWIND, [
                    "lists of at most %d elements" % self.LENGTH] if "list:int" in kinds else []) if clean else None, "reason":
                    "ESBMC found no violation of the contract or runtime failure, with %s; this is not a proof" % bound}
        if "VERIFICATION FAILED" not in out:
            tail = [x for x in out.strip().split("\n") if "error" in x.lower()]
            return {"status": "inconclusive", "reason": "ESBMC could not analyse this file: %s" % (tail[0][:140] if tail else "")}
        # the violated property, and the inputs ESBMC chose
        m = re.search(r"Violated property:\s*\n(?:\s*file .*\n)?\s*(.+)", out)
        what = (m.group(1).strip() if m else "a property")
        k = re.match(r"anyproof ensures (\d+)", what)
        if k:
            what = "ensures clause violated: " + spec["ensures"][int(k.group(1))]
        seen = {}
        for name, value in re.findall(r"^\s*ap_in_(\w+) = (-?\d+)\b", out, re.M):
            seen[name] = int(value)
        inputs = {}
        for (p, _), kind in zip(fn["params"], kinds):
            if kind == "list:int":
                n = seen.get(p + "_n", 0)
                inputs[p] = [seen.get("%s_%d" % (p, i), 0) for i in range(min(n, self.LENGTH))]
            elif kind == "bool":
                inputs[p] = bool(seen.get(p, 0))
            else:
                inputs[p] = seen.get(p, 0)
        return {"status": "potential_counterexample", "failures": [{
            "status": "potential_counterexample", "what": what, "line": None, "inputs": inputs,
            "reason": "reported by ESBMC within %s; not replayed by AnyProof" % bound}]}


class Planned(Backend):
    """A verifier AnyProof knows about whose adapter is not written or not yet validated here."""
    def __init__(self, name, langs, method, probe, install, trust, executes_code=False):
        self.name, self.langs, self.method, self.probe = name, langs, method, probe
        self.install, self.trust, self.executes_code = install, trust, executes_code

    def detect(self):
        return shutil.which(self.probe[0]) and _version(self.probe)


REGISTRY = [
    Cbmc(),
    FramaC(),
    Kani(),
    Planned("verus", ("rust",), DEDUCTIVE, ["verus", "--version"], "release from github.com/verus-lang/verus",
            "Verus's encoding of Rust and Z3; needs code written in Verus's dialect"),
    Planned("openjml", ("java",), DEDUCTIVE, ["openjml", "-version"], "release from github.com/OpenJML/OpenJML",
            "OpenJML's translation of Java and JML, and its SMT solver"),
    Jbmc(),
    Esbmc(),
    Planned("crosshair", ("python",), BOUNDED, ["crosshair", "--version"], "pip install crosshair-tool",
            "symbolic execution of the real code; bounded; runs the project's code", executes_code=True),
] + [Planned(*row) for row in (
    # Every tool AnyProof knows for a language is listed, installed or not, so that an agent or a
    # person can see what exists and choose. One without an adapter is shown as such and never used.
    # --- proof tools
    ("cpachecker", ("c",), DEDUCTIVE, ["cpachecker", "--version"], "release from cpachecker.sosy-lab.org (needs Java)",
     "CPAchecker's C frontend and its analyses; a proof holds for the configuration it ran"),
    ("ultimate", ("c",), DEDUCTIVE, ["Ultimate", "--version"], "release from github.com/ultimate-pa/ultimate (needs Java)",
     "Ultimate Automizer's C translation and its trace-abstraction proof"),
    ("seahorn", ("c", "cpp"), DEDUCTIVE, ["sea", "--version"], "container or source build, github.com/seahorn/seahorn",
     "SeaHorn's LLVM translation and its Horn-clause solver"),
    ("symbiotic", ("c",), BOUNDED, ["symbiotic", "--version"], "release from github.com/staticafi/symbiotic (Linux)",
     "slicing and KLEE's symbolic execution; bounded unless it explores every path"),
    ("klee", ("c", "cpp"), BOUNDED, ["klee", "--version"], "brew install klee, or the container from klee-se.org",
     "symbolic execution of LLVM bitcode; bounded by time and path count"),
    ("verifast", ("c", "java", "rust"), DEDUCTIVE, ["verifast", "-help"], "release from github.com/verifast/verifast",
     "VeriFast's separation-logic proof; needs its own annotations in the source"),
    ("creusot", ("rust",), DEDUCTIVE, ["cargo-creusot", "--version"], "source build, github.com/creusot-rs/creusot (needs Why3)",
     "Creusot's translation of Rust to Why3 and the SMT solvers behind it"),
    ("prusti", ("rust",), DEDUCTIVE, ["cargo-prusti", "--version"], "release from github.com/viperproject/prusti-dev",
     "Prusti's translation of Rust to Viper"),
    ("flux", ("rust",), DEDUCTIVE, ["cargo-flux", "--version"], "source build, github.com/flux-rs/flux",
     "Flux's refinement types for Rust"),
    ("key", ("java",), DEDUCTIVE, ["key", "--version"], "release from key-project.org (needs Java)",
     "KeY's Java dynamic logic proof of JML contracts"),
    ("nagini", ("python",), DEDUCTIVE, ["nagini", "--help"], "pip install nagini (needs Java and its own environment)",
     "Nagini's translation of typed Python to Viper; needs its own annotations"),
    ("gobra", ("go",), DEDUCTIVE, ["gobra", "--version"], "source build, github.com/viperproject/gobra (needs Java and sbt)",
     "Gobra's translation of Go to Viper; needs its own annotations"),
    ("dafny", ("dafny",), DEDUCTIVE, ["dafny", "--version"], "brew install dafny",
     "Dafny's verifier; for code written in Dafny"),
    ("stainless", ("scala",), DEDUCTIVE, ["stainless", "--version"], "release from github.com/epfl-lara/stainless",
     "Stainless's verification of a functional subset of Scala"),
    ("liquidhaskell", ("haskell",), DEDUCTIVE, ["liquid", "--version"], "cabal package liquidhaskell",
     "LiquidHaskell's refinement types"),
    ("gnatprove", ("ada",), DEDUCTIVE, ["gnatprove", "--version"], "alr get gnatprove",
     "SPARK's proof of Ada contracts"),
    ("why3", ("ocaml",), DEDUCTIVE, ["why3", "--version"], "opam install why3 cameleer",
     "Cameleer's translation of annotated OCaml to Why3"),
    ("solc-smtchecker", ("solidity",), DEDUCTIVE, ["solc", "--version"], "brew install solidity",
     "the Solidity compiler's own model checker (CHC engine) for assert and require"),
    ("move-prover", ("move",), DEDUCTIVE, ["aptos", "--version"], "the Aptos or Sui command line tools",
     "the Move Prover's translation to Boogie"),
    # --- bounded and symbolic tools
    ("jpf", ("java",), BOUNDED, ["jpf", "-version"], "source build, github.com/javapathfinder/jpf-core",
     "Java PathFinder's execution of JVM bytecode; bounded by depth and state count"),
    ("halmos", ("solidity",), BOUNDED, ["halmos", "--version"], "pip install halmos (needs Foundry)",
     "symbolic execution of Foundry tests; loops bounded"),
    ("hevm", ("solidity",), BOUNDED, ["hevm", "version"], "release from github.com/ethereum/hevm",
     "symbolic execution of EVM bytecode; bounded"),
    ("esbmc-kotlin", ("kotlin",), BOUNDED, ["esbmc", "--version"], "ESBMC with its Jimple frontend (needs Soot)",
     "ESBMC on the bytecode of a Kotlin file, translated through Jimple"),
    ("owi", ("wasm",), BOUNDED, ["owi", "--version"], "opam install owi",
     "symbolic execution of WebAssembly"),
    # --- each language's own test tools, reused for the tested level
    ("hypothesis", ("python",), TESTING, ["hypothesis", "--version"], "pip install hypothesis",
     "property-based tests with shrinking; runs the project's code", True),
    ("go-fuzz", ("go",), TESTING, ["go", "version"], "comes with Go",
     "Go's built-in coverage-guided fuzzing; runs the project's code", True),
    ("libfuzzer", ("c", "cpp"), TESTING, ["clang", "--version"], "an LLVM clang that ships libFuzzer (brew install llvm)",
     "coverage-guided fuzzing with sanitizers; runs the project's code", True),
    ("proptest", ("rust",), TESTING, ["cargo", "--version"], "cargo add --dev proptest",
     "property-based tests with shrinking; runs the project's code", True),
    ("cargo-fuzz", ("rust",), TESTING, ["cargo-fuzz", "--version"], "cargo install cargo-fuzz (nightly Rust)",
     "coverage-guided fuzzing; runs the project's code", True),
    ("jqwik", ("java", "kotlin"), TESTING, ["jqwik", "--version"], "the jqwik jar from Maven Central",
     "property-based tests on the JVM; runs the project's code", True),
    ("fast-check", ("typescript", "javascript"), TESTING, ["fast-check", "--version"], "npm install fast-check",
     "property-based tests with shrinking; runs the project's code", True),
    ("fscheck", ("csharp", "fsharp"), TESTING, ["dotnet", "--version"], "dotnet add package FsCheck",
     "property-based tests for .NET; runs the project's code", True),
    ("scalacheck", ("scala",), TESTING, ["scala", "-version"], "the scalacheck library",
     "property-based tests for Scala; runs the project's code", True),
    ("quickcheck", ("haskell",), TESTING, ["ghc", "--version"], "cabal package QuickCheck",
     "property-based tests for Haskell; runs the project's code", True),
    ("foundry-fuzz", ("solidity",), TESTING, ["forge", "--version"], "foundryup, from getfoundry.sh",
     "fuzz and invariant tests of contracts; runs the project's code", True),
    ("echidna", ("solidity",), TESTING, ["echidna", "--version"], "brew install echidna",
     "property-based fuzzing of contracts", True),
)]


def _plugins():
    import importlib
    import pkgutil
    from . import toolplugins
    for info in pkgutil.iter_modules(toolplugins.__path__):
        try:
            b = importlib.import_module("%s.%s" % (toolplugins.__name__, info.name)).BACKEND
        except Exception:
            continue        # also a plug-in that is itself in the middle of being imported: taken on a later call
        if any(old is b for old in REGISTRY):
            continue
        if not hasattr(b, "on_request"):
            b.on_request = True     # with many tools installed, "ask every tool" is neither fast nor a choice
        for i, old in enumerate(REGISTRY):
            if old.name == b.name:
                REGISTRY[i] = b
                break
        else:
            REGISTRY.append(b)


_plugins()


def doctor():
    _plugins()
    rows = []
    for b in REGISTRY:
        v = b.detect()
        rows.append({"backend": b.name, "languages": list(b.langs), "method": b.method,
                     "installed": bool(v), "version": v or None,
                     "used": bool(v) and b.adapter and not b.executes_code,
                     "state": ("in use" if v and b.adapter else "installed; adapter not yet available" if v
                               else "not installed (%s)" % b.install),
                     "trust": b.trust})
    return rows


_cache = {}


# The installed verifiers that answer within seconds: the ones asked right after an edit (ANYPROOF_QUICK).
QUICK = ("cbmc", "jbmc", "kani", "esbmc")


# Verifiers that prove, asked by default but after all others and only about what those leave open (or cover only inside
# limits), with the seconds each may take for one function. Each was given hundreds of false contracts first and proved none
# (docs/engineering/attacks/provers.py and other_languages.py); the other installed provers added nothing to these and run when they are named.
LAST = {"flux": 30, "verus": 30, "creusot": 40, "openjml": 10, "esbmc-k-induction": 20, "cpachecker": 20, "ultimate": 30,
        "gobra": 40, "stainless": 60, "liquidhaskell": 20, "gnatprove": 30}


def active(lang, chosen=None):
    """Backends that may be consulted for this language, strongest method first."""
    _plugins()
    out = []
    for b in REGISTRY:
        if lang not in b.langs or not b.adapter or b.executes_code and chosen != b.name and not getattr(b, "same_gate", False):
            continue
        if getattr(b, "on_request", False) and b.name not in LAST and chosen != b.name:
            continue        # a plug-in tool runs when the agent or the project's configuration names it

        if chosen not in (None, "auto", b.name):
            continue
        if chosen != b.name and os.environ.get("ANYPROOF_QUICK") and b.name not in QUICK and (
                getattr(b, "on_request", None) is not False or b.name in LAST):
            continue
        if b.name not in _cache:
            _cache[b.name] = b.detect()
        if _cache[b.name]:
            out.append((b, _cache[b.name]))
    return sorted(out, key=lambda x: (DEDUCTIVE, BOUNDED, TESTING, FINDER).index(x[0].method))


UNDECIDED = {"unsupported", "inconclusive"}


NOT_ASKED = object()
AHEAD = {}      # answers being worked out side by side while one file is checked: {question: future}


def limited(lang, res):
    """A proof for some inputs only. For Python the other tools are asked as well: a failure may lie outside its limits."""
    return lang == "python" and res["status"] == "bounded_no_violation" and bool(res.get("within"))


def comes_last(b, chosen):
    return b.name in LAST and chosen != b.name


def _question_for(b, chosen, options, line):
    """The options of one question: a verifier that comes last has its own limit of time."""
    return dict({"timeout": LAST[b.name]} if comes_last(b, chosen) else {}, **dict(options or {}, line=line))


def _question(b, name, spec, asked):
    return b.name, name, repr(spec), repr(sorted(asked.items(), key=repr))


def _answer(b, text, lang, name, spec, asked):
    ahead = AHEAD.get(_question(b, name, spec, asked))
    got = ahead.result() if ahead else NOT_ASKED
    return b.check(text, lang, name, spec, asked) if got is NOT_ASKED else copy.deepcopy(got)


@contextlib.contextmanager
def side_by_side(text, lang, report, specs, chosen, options, jobs, last=False):
    """While this holds, `assist` finds the answers of the installed tools about this file already asked for, `jobs` at a time.
    It only saves waiting: the questions are the ones `assist` asks, and it alone decides what an answer means."""
    from concurrent.futures import Future, ThreadPoolExecutor
    from . import names
    tools = sorted((b for b, _ in active(lang, chosen) if not hasattr(b, "assist_file") and not getattr(b, "whole_file", False)
                    and comes_last(b, chosen) == last), key=lambda b: list(LAST).index(b.name) if last else getattr(b, "turn", 1))
    mine = []

    def in_turn(name, spec, line, waiting):
        """An open function: the first tool with an answer is enough, as in `assist`."""
        for b, future in waiting:
            try:
                got = b.check(text, lang, name, spec, _question_for(b, chosen, options, line))
            except Exception as e:
                future.set_exception(e)
                continue
            future.set_result(got)
            got = compared(b, text, lang, name, got, options.get("path"))
            if got is not None and got["status"] != "inconclusive" and not limited(lang, got):
                break
        for _, future in waiting:
            if not future.done():
                future.set_result(NOT_ASKED)
    if os.environ.get("ANYPROOF_QUICK"):
        options = dict({"timeout": 10}, **options)
    if report.get("error") or not tools or names.reason(text, lang, options.get("path")):
        yield
        return
    pool = ThreadPoolExecutor(max(1, jobs))
    try:
        for e in report["functions"]:
            if e["status"] == "counterexample_confirmed" or e.get("engine_note") or state.reason(text, lang, e["name"]):
                continue
            asked = dict(options, line=e.get("line"))
            spec = specs.get(e["name"])
            if last and not (e["status"] in UNDECIDED or within_limits(e)):
                continue
            if e["status"] in ("paths_proved", "partly_proved"):        # a proof of our own is put to every tool
                for b in tools:
                    mine.append(_question(b, e["name"], spec, asked))
                    AHEAD[mine[-1]] = pool.submit(b.check, text, lang, e["name"], spec, asked)
                continue
            waiting = [(b, Future()) for b in tools]
            for b, future in waiting:
                mine.append(_question(b, e["name"], spec, _question_for(b, chosen, options, e.get("line"))))
                AHEAD[mine[-1]] = future
            pool.submit(in_turn, e["name"], spec, e.get("line"), waiting)
        yield
    finally:                # nothing waits any more, so what has not begun need not begin
        for q in mine:
            AHEAD.pop(q, None)
        pool.shutdown(wait=True, cancel_futures=True)


def within_limits(entry):
    """True for a proof that holds inside named limits only."""
    b = entry.get("backend") or {}
    return entry["status"] in ("bounded_no_violation", "bounded_proof") and b.get("status") == entry["status"] and bool(b.get("within"))


def compared(b, text, lang, name, res, path):
    """The answer of a tool; a proof, with limits or without, only for code on the list in fence.py. Asked for every answer when it
    comes in, so that the next tool is still asked, which may have a full list of its own or find a failure."""
    if lang not in ("c", "java", "rust") or not res or lang in getattr(b, "own_list", ()) or not (
            res["status"] in ("tool_proved", "bounded_proof") or res["status"] == "bounded_no_violation" and res.get("within")):
        return res
    from . import fence
    why = fence.reason(lang, text, name, path)
    if not why:
        return res
    found = "proved it as it reads the function" if b.method != BOUNDED else "found nothing wrong" + (" for " + res["within"] if res.get("within") else "")
    return {"status": "inconclusive", "searched": b.method == BOUNDED, "reason":
            "%s %s, but that is no proof here: %s, and proofs of tools are taken only for constructs that were compared" % (b.name, found, why)}


def _in_turn(text, lang, report, specs, tools, chosen, options):
    """The tools in their order, for every function that is open. After a proof inside limits those that come last are asked
    for a proof without them; nothing less than that replaces it."""
    for entry in report["functions"]:
        covered = bool(tools) and comes_last(tools[0][0], chosen) and within_limits(entry)
        if entry["status"] not in UNDECIDED and not covered or entry.get("engine_note"):
            continue        # a contract written for another tool is never checked without it
        kept, bounded, searched = state.reason(text, lang, entry["name"]), covered, None
        for b, version in tools:
            asked = _question_for(b, chosen, options, entry.get("line"))
            if kept and b.method != TESTING:
                # it would prove what the first call does, unless its run in the project gives such variables every value
                if lang not in getattr(b, "any_state", ()) or not asked.get("path") or state.reason(
                        text, lang, entry["name"], kept=False):
                    continue
                asked = dict(asked, in_project=True)
            res = _answer(b, text, lang, entry["name"], specs.get(entry["name"]), asked)
            if res is None:
                continue
            if b.method == FINDER and res["status"] not in ("potential_counterexample", "inconclusive"):
                res = nothing_found(b.name)         # whatever the adapter says: a finder never gives a positive result
            spec = specs.get(entry["name"]) or {}
            whole = ("tool_proved", "bounded_no_violation") if lang == "python" and res.get("within") else ("tool_proved",)
            if res["status"] in whole and spec.get("requires"):
                # a proof under requires clauses that no input meets says nothing about the code: ask the
                # same tool to prove an impossible result; if it can, the contract is never exercised
                absurd = b.check(text, lang, entry["name"], dict(spec, ensures=["1 == 0"]), asked)
                if absurd and absurd.get("status") in whole:
                    res = {"status": "inconclusive", "reason":
                           "%s proves any result under these requires clauses: no input meets them (or the "
                           "function never returns), so the proof says nothing about the code" % b.name}
            if res["status"] in ("tool_proved", "bounded_no_violation") and not getattr(b, "sees_unset", False):
                why = state.unset(text, lang, entry["name"])
                if why:
                    res = {"status": "inconclusive", "reason": "%s found nothing wrong, but %s" % (b.name, why)}
            res = compared(b, text, lang, entry["name"], res, (options or {}).get("path"))
            if res.pop("searched", False) and not searched:
                searched = {"tool": b.name, "version": version, "method": b.method, "trust": b.trust, **res, "status": "bounded_no_violation"}
            if bounded and res["status"] not in ("tool_proved",) + (() if covered else ("potential_counterexample",)):
                continue
            entry["backend"] = {"tool": b.name, "version": version, "method": b.method, "trust": b.trust, **res}
            if res["status"] != "inconclusive":
                if not bounded:
                    entry["engine_status"] = entry["status"]
                    entry["engine_reason"] = entry.get("reason")
                entry["status"] = res["status"]
                entry["reason"] = res.get("reason", "")
                bounded = limited(lang, res)
                if not bounded:
                    break
        if searched and entry["status"] in UNDECIDED:       # nobody decided it: say at least that a search found nothing
            entry["engine_status"], entry["engine_reason"] = entry["status"], entry.get("reason")
            entry["backend"], entry["status"], entry["reason"] = searched, searched["status"], searched["reason"]


def assist(text, lang, report, chosen="auto", options=None):
    """Consult backends for every function the engine left undecided. The
    engine's own verdict is kept in ``engine_status``; nothing is upgraded to
    model_proved here."""
    if chosen == "engine" or report.get("error"):
        return report
    tools = active(lang, chosen)
    if not tools:
        return report
    if os.environ.get("ANYPROOF_QUICK"):
        options = dict({"timeout": 10}, **(options or {}))
    from . import names
    why = names.reason(text, lang, (options or {}).get("path"))
    if why:                 # a tool that reads a type by its name would prove something else
        report["backend_note"] = "no installed verifier was asked: %s" % why
        # one that compiles the file as the project does reads every name as the compiler does
        tools = [(b, v) for b, v in tools if b.in_project(lang, options.get("path") if options else None)]
        options = dict(options or {}, in_project=True)
        if not tools or names.spelling(text, lang) or not options.get("path"):
            return report
    specs = report.get("specs") or {}
    for b, version in tools:
        if getattr(b, "whole_file", False) or hasattr(b, "assist_file"):
            # functions whose result can be another one at the next call are not shown to it, but for one that looks at this itself
            itself = getattr(b, "sees_state", False) or lang == "rust" and b.in_project(lang, (options or {}).get("path"))
            shown = dict(report, functions=[f for f in report["functions"] if itself or not state.reason(text, lang, f["name"])])
            had = len(shown["functions"])
            b.assist_file(text, lang, shown, version, options or {})
            report.update((k, v) for k, v in shown.items() if k != "functions")
            report["functions"] += shown["functions"][had:]
    # the first answer counts, so one that can prove is asked before one that can only search
    rest = [(b, v) for b, v in tools if not hasattr(b, "assist_file")]
    _in_turn(text, lang, report, specs, sorted((t for t in rest if not comes_last(t[0], chosen)), key=lambda t: getattr(t[0], "turn", 1)), chosen, options)
    late = sorted((t for t in rest if comes_last(t[0], chosen)), key=lambda t: list(LAST).index(t[0].name))
    if late and not report.get("agreed"):       # what is proved already does not need them
        with side_by_side(text, lang, report, specs, chosen, dict(options or {}), 3, last=True):
            _in_turn(text, lang, report, specs, late, chosen, options)
    for entry in report["functions"]:       # one place for every route by which a tool's result comes in
        b = entry.get("backend") or {}
        if entry["status"] == b.get("status") == "bounded_no_violation" and b.get("within"):
            entry["backend"] = b = named(b)
            entry["status"], entry["reason"] = b["status"], b["reason"]
    return report
