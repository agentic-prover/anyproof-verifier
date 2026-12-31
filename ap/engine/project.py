"""Everyday use of the general engine: contracts written next to the code,
results stored per file and reused until the source, the contracts or the
engine change.

Contracts are comment lines directly above a function, in any language (in Python also lines of its docstring):

    # requires: 0 <= lo and lo <= hi
    # ensures: result >= lo
    # raises ValueError: lo > hi
    // requires: n >= 0

A function with no contract is still checked for runtime failures and
termination. A stored result is only ever reused for byte-identical input.
"""
import concurrent.futures
import contextlib
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import unicodedata
from pathlib import Path

from . import procs, api, backends, left_out, unread

SKIP = {".git", ".hg", ".svn", ".venv", "venv", "__pycache__", "node_modules", ".anyproof", ".tox", ".cache",
        "target", "build", "dist", ".gradle", ".idea", ".mypy_cache", ".pytest_cache", "site-packages"}
CLAUSE = re.compile(r"^\s*(?:#'?|//+!?|--+|;+|%+|\(\*+|\*|/\*+)\s*(?:anyproof\s*:?\s*)?(requires|ensures)\s*:\s*(.+?)\s*(?:\*/|\*+\))?\s*$")
RAISES = re.compile(r"^\s*(?:#'?|//+!?|--+|;+|%+|\(\*+|\*|/\*+)\s*(?:anyproof\s*:?\s*)?raises\s+([A-Za-z_][\w:.-]*)\s*:\s*(.+?)\s*(?:\*/|\*+\))?\s*$")
LEAD = re.compile(r"^\s*(#|//|--|;|%|\(\*|/\*|\*|@|#\[|\[|template\b)")
FAILURE = {"python": "raise:", "java": "throw:", "rust": "panic:", "c": "", "cpp": "throw:"}
PROVED = "model_proved"
MAX_BYTES = 400_000


INFIX = re.compile(r"(?<!\band)(?<!\bor)(?<!\bnot)(?<![(,=<>+*/&|!-])\s+implies\s+")


# `result in (-1, 0, 1)`: a plain value and a written list of constants or names, standing as a condition of its own
ONE = r"""(?:-?\d+(?:\.\d+)?|"[^"\\]*"|'[^'\\]*'|[A-Za-z_]\w*)"""
MEMBER = re.compile(r"""(^|[(,!]|&&|\|\||==>|\band|\bor|\bnot|\bimplies)(\s*)((?:(?:len|old|abs)\(\s*[A-Za-z_]\w*\s*\)|[A-Za-z_]\w*)(?:\.[A-Za-z_]\w*|\[\s*\w+\s*\])*)
    \s+(not\s+)?in\s*(?:\(\s*(ONE(?:\s*,\s*ONE)+)\s*,?\s*\)|\[\s*(ONE(?:\s*,\s*ONE)*)\s*,?\s*\]|\{\s*(ONE(?:\s*,\s*ONE)*)\s*,?\s*\})
    (?=\s*(?:$|[),]|&&|\|\||==>|and\b|or\b|implies\b|for\b))""".replace("ONE", ONE), re.X)


def member(m):
    if any(m.string[:m.start()].count(q) % 2 for q in "\"'") or m[3] in ("not", "and", "or", "in"):
        return m[0]                     # inside a text
    same = " or ".join("%s == %s" % (m[3], x) for x in re.findall(ONE, m[5] or m[6] or m[7]))
    return "%s%s%s(%s)" % (m[1], m[2], "not " if m[4] else "", same)


def said(clause):
    """`a implies b` is `a ==> b`, and `x in (1, 2)` is `x == 1 or x == 2`, which every method reads."""
    clause = MEMBER.sub(member, clause)
    return clause if "'" in clause or '"' in clause else INFIX.sub(" ==> ", clause)


def spec_above(lines, line, lang, inside=(), read=None):
    """The contract in the comment lines directly above the function that starts at `line`, and then in the lines `inside`
    its docstring. The numbers of the lines that were read are added to `read`."""
    spec = {}
    read = set() if read is None else read
    i = line - 2
    while i >= 0 and LEAD.match(lines[i]):
        known = []
        for part in reversed(unread.pieces(lines[i])):          # the lines are read upwards
            m, other, error = CLAUSE.match(part), unread.loose(part), RAISES.match(part)
            known.append(bool(m or other or error))
            if m or other:
                kind, clause = m.groups() if m else other
                spec.setdefault(kind, []).insert(0, clause)
            elif error:
                kind = error.group(1) if ":" in error.group(1) else FAILURE.get(lang, "") + error.group(1)
                # several lines for one exception type are alternatives
                raises = spec.setdefault("raises", {})
                raises[kind] = error.group(2) if kind not in raises else "(%s) or (%s)" % (error.group(2), raises[kind])
        if all(known):          # a line of which one part was not understood is named as not read
            read.add(i + 1)
        i -= 1
    for i, kind, clause in unread.in_docstring(inside):
        read.add(i)
        if kind.startswith("raises "):
            kind, known = FAILURE.get(lang, "") + kind[7:], spec.setdefault("raises", {})
            known[kind] = clause if kind not in known else "(%s) or (%s)" % (known[kind], clause)
        elif clause not in spec.setdefault(kind, []):
            spec[kind].append(clause)
    for kind in ("requires", "ensures"):
        if kind in spec:
            spec[kind] = [said(c) for c in spec[kind]]
    return spec


def source_specs(text, lang, read=None):
    """Contracts written as comments above each function, in Python also in its docstring. Returns name -> spec."""
    try:
        funcs = api.parse_source(text, lang)
    except (SyntaxError, RecursionError, ValueError):
        return {}
    lines = text.split("\n")
    out, inside = {}, unread.docstrings(text) if lang == "python" else {}
    for f in funcs:
        spec = spec_above(lines, f["line"], lang, inside.get(f["line"], ()), read)
        if spec:
            out[f["name"]] = spec
    if lang == "rust":              # methods are tested although the reader of traced execution does not list them
        for f in rust_methods(text):
            spec = spec_above(lines, f["line"], lang, (), read)
            if spec:
                out.setdefault(f["name"], spec)
    return out


def rust_methods(text):
    try:
        return [f for f in api.langtest.EXTRA["rust"].functions(text) if "::" in f["name"]]
    except (ValueError, RecursionError, AttributeError):
        return []


_ENGINE = []


def engine_digest():
    """A digest of AnyProof's own code and of the interpreter. A saved result is used only by the code that made it: an update
    that closes a false proof must not go on showing that proof."""
    if not _ENGINE:
        h, here = hashlib.sha256(sys.version.encode() + sys.platform.encode()), Path(__file__).resolve().parent
        for f in sorted(p for p in here.rglob("*") if p.is_file() and p.suffix != ".pyc" and "__pycache__" not in p.parts):
            h.update(str(f.relative_to(here)).encode() + b"\0" + hashlib.sha256(f.read_bytes()).digest())
        _ENGINE.append(h.hexdigest())
    return _ENGINE[0]


COMPILERS = {"c": ("clang",), "cpp": ("clang++",), "rust": ("rustc",), "java": ("javac", "java")}


def compilers(lang):
    """The compilers of a language, by place, size and time: another one can give another result."""
    out = []
    for name in COMPILERS.get(lang, getattr(api.langtest.LANGUAGES.get(lang), "needs", None) or ()):
        exe = backends.find_tool(name) if isinstance(name, str) else None
        if exe:
            st = os.stat(os.path.realpath(exe))
            out.append([name, os.path.realpath(exe), st.st_size, st.st_mtime_ns])
    return out


def crates(lang, path):
    """The files of the crate a Rust file is part of, where a tool compiles the crate."""
    if lang != "rust" or not any(b.in_project(lang, path) for b, _ in backends.active(lang, "kani")):
        return []
    from . import kani_project
    return kani_project.inputs(path)


def packages(text, lang, path):
    """[(name, digest)] of the other files of a Go file's package: a function is run with what it uses from them."""
    if lang != "go":
        return []
    from .langplugins import go
    return [(name, hashlib.sha256(body.encode()).hexdigest()) for name, body in go.neighbours(text, path)]


def headers(text, path, seen=None):
    """[(name, digest)] of the files a C or C++ file includes with quotes, and of those they include."""
    seen = {} if seen is None else seen
    for m in re.finditer(r'(?m)^[ \t]*#[ \t]*(?:include|import)[ \t]*"([^"\n]+)"', text):
        file = os.path.normpath(os.path.join(os.path.dirname(str(path)), m.group(1)))
        if file in seen or len(seen) > 400:
            continue
        try:
            raw = Path(file).read_bytes()
        except OSError:
            seen[file] = "not beside the file"
            continue
        seen[file] = hashlib.sha256(raw).hexdigest()
        headers(raw.decode("utf-8", "replace"), file, seen)
    return sorted(seen.items())


NOT_NULL = re.compile(r"\s*(?:(\w+)\s*!=\s*(?:NULL|nullptr|0)|(?:NULL|nullptr)\s*!=\s*(\w+))\s*")


def not_null(text, name, spec):
    """The contract without what always holds here: a pointer parameter is never null in a check of a C or C++ function, so
    `p != NULL`, alone or as one side of an `or`, asks for nothing more. Only in requires, and only for a pointer parameter."""
    if not spec or not any(re.search(r"!=", c) for c in spec.get("requires", [])):
        return spec
    m = re.search(r"\b%s\s*\(([^()]*)\)\s*(?:const\s*)?(?:noexcept\s*)?\{" % re.escape(name.split("::")[-1].split(".")[-1]), re.sub(
        r"//[^\n]*|/\*.*?\*/", " ", text, flags=re.S))
    pointers = {x[1] or x[2] for x in (re.search(r"\*[\s\w]*?\b(\w+)\s*$|\b(\w+)\s*\[[^\]]*\]\s*$", p) for p in m[1].split(",")) if x} if m else set()

    def holds(part):
        part = part.strip()
        while part.startswith("(") and part.endswith(")") and "(" not in part[1:-1] and ")" not in part[1:-1]:
            part = part[1:-1].strip()
        q = NOT_NULL.fullmatch(unicodedata.normalize("NFKC", part))
        return bool(q) and (q[1] or q[2]) in pointers or "(" not in part and any(
            x != part and holds(x) for x in re.split(r"\|\||\bor\b", part)) and "==>" not in part and "&&" not in part
    keep = []
    for c in spec["requires"]:
        if "==>" in c or "'" in c or '"' in c:
            keep.append(c)
            continue
        parts, depth, last = [], 0, 0
        for x in re.finditer(r"[()\[\]]|&&|\band\b", c):
            if x[0] in "([":
                depth += 1
            elif x[0] in ")]":
                depth -= 1
            elif not depth:
                parts.append(c[last:x.start()])
                last = x.end()
        parts.append(c[last:])
        rest = [p for p in parts if not holds(p)]
        if len(rest) == len(parts) or re.search(r"\|\||\bor\b", c) and len(parts) > 1 and any(
                re.search(r"\|\||\bor\b", re.sub(r"\([^()]*\)", "", p)) for p in parts):
            keep.append(c)              # `a || b && c`: left as it is written
        elif rest:
            keep.append(" && ".join(p.strip() for p in rest))
    return dict(spec, requires=keep)


def key(text, specs, timeout_ms):
    blob = json.dumps([engine_digest(), api.ENGINE_VERSION, api.ir.SEMANTICS_VERSION, timeout_ms, specs, text], sort_keys=True)
    return hashlib.sha256(blob.encode()).hexdigest()


def store(root, name):
    return Path(root) / ".anyproof" / "engine" / (hashlib.sha256(name.encode()).hexdigest()[:24] + ".json")


def check_text(text, lang, extra=None, timeout_ms=4000):
    specs = source_specs(text, lang)
    for name, s in (extra or {}).items():
        specs[name] = s
    report = api.verify_source(text, lang, specs, None, timeout_ms)
    report["specs"] = specs
    return report


def function_jobs():
    """How many functions of one file are checked at once: none in parallel inside a worker of
    the file pool, which already uses the processors."""
    if os.environ.get("ANYPROOF_IN_POOL"):
        return 1
    try:
        return max(1, int(os.environ.get("ANYPROOF_FUNCTION_JOBS", min(6, (os.cpu_count() or 2) - 1))))
    except ValueError:
        return 1


def lengths(text, lang, name, spec):
    """requires clauses that say how long the arrays of a C function are, where its contract is silent: at least the
    number that follows the array among the parameters, or as many elements as the code reads at fixed places."""
    fn = next((f for f in api.parse_source(text, lang) if f["name"] == name), None)
    if fn is None:
        return []
    said = " ".join(c for k in ("requires", "ensures") for c in (spec or {}).get(k, []))
    params, src, out = fn["params"], re.sub(r"//[^\n]*|/\*.*?\*/", " ", fn.get("source") or "", flags=re.S), []
    for k, (p, ty) in enumerate(params):
        array = ty is not None and ty.kind == "ref" or ty is None and re.search(       # char pointers have no type of their own here
            r"\bchar\b[\s\w]*\*[\s\w]*\b%s\s*[,)]" % re.escape(p), src.split("{", 1)[0])
        if not array or re.search(r"\blen\(\s*%s\s*\)" % re.escape(p), said):
            continue
        after = params[k + 1:k + 2]
        if after and after[0][1] is not None and after[0][1].kind == "bv":
            out.append("len(%s) >= %s" % (p, after[0][0]))
            continue
        fixed = [int(x) for x in re.findall(r"(?<!\w)%s\s*\[\s*(\d{1,4})\s*\]" % re.escape(p), src.split("{", 1)[-1])]
        if fixed:
            out.append("len(%s) >= %d" % (p, max(fixed) + 1))
    return out


def _one_function(a):
    """The check of one function. Where a C function reads outside an array whose length its contract leaves open, it is
    checked once more with that length stated. The verdict stays the failure: only the people who call the function can
    say whether the longer array is always given. What would follow is told beside it."""
    from . import weak
    res = _check_function(a)
    text, lang, name, spec = a[:4]
    try:
        said = weak.note(_proof_alone, a, res)
        if said:
            res["weak_contract"] = said
    except Exception:           # a note beside the verdict: without it the verdict is the same
        pass
    fails = res.get("failures") or []
    if lang != "c" or res.get("status") != "counterexample_confirmed" or not fails or any(
            x.get("outcome") != "ub:out-of-bounds" for x in fails) or os.environ.get("ANYPROOF_TESTED_ONLY"):
        return res
    try:
        more = lengths(text, lang, name, spec)
        if more:
            then = _check_function(a[:3] + (dict(spec or {}, requires=list((spec or {}).get("requires", [])) + more),) + a[4:])
            if then.get("status") in WORDS and then["status"] not in ("invalid_specification", "vacuous", "unsupported") and not any(
                    x.get("outcome") == "ub:out-of-bounds" for x in then.get("failures") or []):
                res["if_added"] = {"requires": more, "status": then["status"], "reason": then.get("reason", ""),
                                   "failures": (then.get("failures") or [])[:3]}
    except Exception:           # the verdict does not depend on this
        pass
    return res


def _proof_alone(a):
    """The proof step of `_check_function` on the text as it is given, for at most three seconds (one after an edit).
    A cut out of the file is made by the caller: `slices` reads the file on disk, not this text."""
    from . import universal
    text, lang, name, spec, max_paths, _, source = a[:7]
    kept, end = os.environ.get("ANYPROOF_FUNCTION_SECONDS"), 1 if os.environ.get("ANYPROOF_QUICK") else 3
    os.environ["ANYPROOF_FUNCTION_SECONDS"] = str(end)
    universal.SOURCE[0] = source
    try:
        return universal.check(text, lang, name, spec, max_paths, 1000)
    finally:
        if kept is None:
            os.environ.pop("ANYPROOF_FUNCTION_SECONDS", None)
        else:
            os.environ["ANYPROOF_FUNCTION_SECONDS"] = kept


def _check_function(a):
    from . import slices, testing, universal
    text, lang, name, spec, max_paths, timeout_ms, source, line, path, unread = a
    universal.SOURCE[0] = source
    try:
        if lang == "java":
            from . import names
            why = names.java(text, path or source)
            if why:         # neither traced nor tested without its project
                return {"function": name, "status": "unsupported", "reason": why}
        only = os.environ.get("ANYPROOF_TESTED_ONLY")
        res = ({"status": "unsupported", "reason": "proof was not attempted: testing was chosen by %s" % only}
               if only else {"function": name, "status": "unsupported", "reason": unread} if unread else universal.check(text, lang, name, spec, max_paths, timeout_ms))
        if lang == "rust" and res["status"] == "invalid_specification" and res.get("clauses") and all(
                re.search(r"not available in clauses: \w+(?:\.\w+|\[[^\]]*\])*\.\w+$", b["problem"]) for b in res["clauses"]):
            res = {"function": name, "status": "unsupported", "reason": "the contract speaks about the fields of a value, which AnyProof's own method does not read"}
        if not only and path and line and res["status"] == "unsupported" and lang in slices.MODULES:
            # something else in the file may be the reason: the function is cut out with what it uses
            res, alone = slices.check(text, lang, name, line, path, spec, max_paths, timeout_ms, res)
            if alone is not None:
                return testing.add(res, alone, lang, name, spec, None)
        if lang == "python" and res["status"] == "unsupported" and "." not in name and (
                res.get("reason", "").startswith("parameter ") and res["reason"].endswith(" has no declared type")):
            from . import guess
            return guess.tested(res, text, name, spec, source)
        if not only:
            from . import limits
            res = limits.bounded(res, text, lang, name, spec, timeout_ms)
        # what proof left open is tested on generated inputs, and reported as tested
        return testing.add(res, text, lang, name, spec, source)
    except Exception as e:      # a fault never looks like a verdict
        return {"status": "inconclusive", "reason": "internal error: %s: %s" % (type(e).__name__, str(e)[:160])}


def traced_report(text, lang, specs, timeout_ms, max_paths=60, path=None):
    """One verdict per function, all from the same method: the real function is run under a
    tracer, each run is replayed in the solver, and exploration continues until every branch
    outcome was executed or shown impossible."""
    from . import slices, universal
    universal.SOURCE[0] = str(path) if path and lang in ("python", "c", "cpp") else None
    unread = None
    try:
        found = api.parse_source(text, lang)
    except Exception as e:
        unread = "could not read the source: %s" % str(e)[:200]
        found = slices.listed(text, lang, path)
        if not found:
            return {"error": unread, "functions": []}
    out = []
    args = [(text, lang, f["name"], specs.get(f["name"]), max_paths, timeout_ms, universal.SOURCE[0],
             f.get("line"), str(path) if path else None, unread) for f in found]
    workers = min(len(args), function_jobs())
    results = None
    if workers > 1 and (lang in universal.TRACERS or lang == "cpp"):
        # The functions of one file are independent: each is checked in its own process, so a
        # file takes about as long as its slowest function.
        try:
            os.environ["ANYPROOF_IN_POOL"] = "1"
            with concurrent.futures.ProcessPoolExecutor(max_workers=workers, initializer=procs.follow_parent) as pool:
                results = list(pool.map(_one_function, args))
        except Exception:
            results = None      # no pool here: one after another, as before
        finally:
            os.environ.pop("ANYPROOF_IN_POOL", None)
    if lang in universal.TRACERS or lang == "cpp":
        results = results if results is not None else [_one_function(a) for a in args]
        # One answer per function. A helper's own check can run out of time while the check of
        # a caller, which proves the helper before relying on it, succeeds: that proof is the
        # helper's proof, and is shown for it.
        nested = {}
        for r in results:
            if r.get("status") == "paths_proved":
                nested.update(r.get("callee_proofs") or {})
        for k, f in enumerate(found):
            if results[k].get("status") in ("inconclusive", "bounded_no_violation", "bounded_proof") and f["name"] in nested:
                results[k] = nested[f["name"]]
    for k, f in enumerate(found):
        if lang not in universal.TRACERS and lang != "cpp":
            from . import testing
            if lang == "go" and k == 0:
                from .langplugins import go
                text = go.package(text, path)
            known = [b.name for b in backends.REGISTRY if lang in b.langs and b.method == backends.DEDUCTIVE]
            why = ("there is no proof method of AnyProof's own for %s; a proof can come from %s" % (lang, " or ".join(known)) if known
                   else "there is no proof method for %s in this version" % lang)
            res = testing.add({"status": "unsupported", "reason": why},
                              text, lang, f["name"], specs.get(f["name"]))
        else:
            res = results[k]
        res = {k: v for k, v in res.items() if k not in ("function", "callee_proofs")}
        out.append({"name": f["name"], "line": f.get("line"), "status": res["status"],
                    "reason": res.get("reason", ""), "universal": res, "properties": []})
    tested = {(f["name"], f["line"]) for f in rust_methods(text)} if lang == "rust" else ()
    for f in left_out.missing(text, lang, out):
        if lang == "rust" and "::" not in f["name"]:        # `Type::method`, as Rust and Kani write it
            f = dict(f, name=f["name"].replace(".", "::", 1))
        res = {"status": "unsupported", "reason": f["why"]}
        if (f["name"], f["line"]) in tested:
            from . import testing
            res = testing.add({"status": "unsupported", "reason": "a method, which AnyProof's own method does not read"}, text, lang, f["name"], specs.get(f["name"]))
        out.append({"name": f["name"], "line": f["line"], "status": res["status"], "reason": res["reason"], "universal": res, "properties": []})
    out.sort(key=lambda e: e.get("line") or 0)
    return {"functions": out, "method": "traced execution (%s)" % universal.VERSION}


def others(text, path, depth=3):
    """The project files this file imports, with their contents' digests: a stored result is
    reused only while none of them changed."""
    import ast
    import hashlib
    from . import universal
    seen, todo = {}, [(text, str(path), 0)]
    while todo:
        body, where, level = todo.pop()
        try:
            found = universal.local_imports(ast.parse(body), where)
        except (SyntaxError, ValueError, RecursionError):
            continue
        for entry in found.values():
            file = entry[3] if entry[0] == "from" else entry[2]
            if file in seen or len(seen) > 40:
                continue
            try:
                with open(file, encoding="utf-8") as fh:
                    inner = fh.read()
            except (OSError, UnicodeDecodeError):
                continue
            seen[file] = hashlib.sha256(inner.encode()).hexdigest()[:16]
            if level < depth:
                todo.append((inner, file, level + 1))
    return sorted((os.path.basename(f), h) for f, h in seen.items())


FINAL = ("paths_proved", "counterexample_confirmed", "invalid_specification", "vacuous")


LOOPS_CUT = "every path between loop heads"        # how a proof by loop invariants is worded


def second_opinion(text, lang, report, path, specs, chosen="auto", every=False):
    """AnyProof's own proofs, put to the installed verifiers. A tool that finds a failure stops the proof from being
    reported: as a failure when the real function fails on that input, otherwise as not decided, with both answers.
    Agreement changes nothing in the verdict; it is recorded. Without `every`, only proofs that rest on loop
    invariants are put to them, the part of the method with the most to go wrong."""
    mine = [e for e in report.get("functions", []) if e["status"] in ("paths_proved", "partly_proved")
            and (every or str(e.get("reason") or "").startswith(LOOPS_CUT))]
    # Python has no compiler to ask, so there each tool is asked, a tester too: it finds in half a second what 0.9.2 had "proved"
    each = lang == "python"
    tools = [b for b, _ in backends.active(lang, chosen) if each or b.method != backends.TESTING] if mine else []
    if not tools or report.get("error"):
        return report
    pairs = []
    for name in [b.name for b in tools] if each else [chosen]:
        asked = {"agreed": True, "functions": [dict({k: v for k, v in e.items() if k in ("name", "function", "line")},
                                    status="unsupported", reason="") for e in mine]}
        hybrid(text, lang, asked, path, specs, name)
        if asked.get("backend_error"):
            report["second_opinion_error"] = asked["backend_error"]
        pairs += zip(mine, asked["functions"])
    for e, other in pairs:
        b = other.get("backend") or {}
        if not b or b.get("method") == backends.TESTING and not each or e["status"] == "counterexample_confirmed":
            continue
        said = {"tool": b.get("tool"), "version": b.get("version"), "status": b.get("status") if other["status"] in ("unsupported", "inconclusive") else other["status"]}
        e.setdefault("second_opinion", said)
        if each:
            e.setdefault("second_opinions", []).append(said)
        if other["status"] == "counterexample_confirmed":
            e.update({k: v for k, v in other.items() if k not in ("name", "function", "line")})
            e["disagreement"] = ("AnyProof's own method had called this proved; %s found an input on which the real function "
                                 "fails. This is a fault in AnyProof: please report it" % b.get("tool"))
        elif other["status"] == "bounded_proof" and e["status"] == "partly_proved" and b.get("within"):
            e["reason"] = "%s. All clauses together have a BOUNDED proof by %s, only for: %s" % (str(e.get("reason") or "").rstrip("."), b.get("tool"), b["within"])
        elif other["status"] == "potential_counterexample":
            e["disagreement"] = "%s reports a possible failure" % b.get("tool")
            e["status"], e["own_reason"] = "inconclusive", e.get("reason")
            e["reason"] = ("AnyProof's own method found a proof, but %s reports a possible failure that was not reproduced; "
                           "with two answers nothing is claimed" % b.get("tool"))
    return report


def _further(text, lang, name, spec, paths=400, seconds=20):
    """The search of traced execution once more with room for more paths, for at most `seconds`."""
    from . import universal
    kept = os.environ.get("ANYPROOF_FUNCTION_SECONDS")
    os.environ["ANYPROOF_FUNCTION_SECONDS"] = str(seconds)
    try:
        return universal.check(text, lang, name, spec, paths, 2000)
    except Exception:           # the verdict so far stands
        return {}
    finally:
        if kept is None:
            os.environ.pop("ANYPROOF_FUNCTION_SECONDS", None)
        else:
            os.environ["ANYPROOF_FUNCTION_SECONDS"] = kept


def asked(text, lang, report, chosen, path):
    """backends.assist, without the passes of tools that read a C file as it stands where the project's switches make another function of it."""
    changed = {}
    if lang in ("c", "cpp") and path and os.path.isfile(str(path)):
        from . import slice_c
        changed = {e["name"]: why for e in report["functions"] for why in [slice_c.switched(str(path), e["name"])] if why}
    try:
        backends.assist(text, lang, report, chosen, dict({"path": str(path)}, **({"in_project": True} if changed else {})))
    finally:
        for e in report["functions"]:
            b = e.get("backend") or {}
            if e["name"] in changed and e["status"] in ("tool_proved", "bounded_proof", "bounded_no_violation") and b and "in the compiled project code" not in str(b.get("reason")):
                b["status"] = e["status"] = "inconclusive"
                b["reason"] = e["reason"] = "%s found nothing wrong, but it read the file without the project's switches, and %s" % (b.get("tool"), changed[e["name"]])
                b.pop("within", None)
            fenced(text, lang, e, path)


def fenced(text, lang, e, path):
    """The last word for every route by which a tool's proof comes in: it counts only for code on the list in fence.py (`backends.compared`)."""
    b = e.get("backend") or {}
    tool = next((t for t in backends.REGISTRY if t.name == b.get("tool")), None)
    if tool is None or e["status"] != b.get("status"):
        return
    now = backends.compared(tool, text, lang, e["name"], b, path)
    if now is not b:
        b["status"] = e["status"] = "bounded_no_violation" if now["searched"] else "inconclusive"
        b["reason"] = e["reason"] = now["reason"]
        b.pop("within", None)
        e.pop("within", None)


def hybrid(text, lang, report, path, specs, chosen="auto"):
    """Installed verifiers, consulted for what traced execution left open, under one evidence rule:

    - a failure is reported as a failure only when the real function was rerun and failed, which
      only traced execution does; a tool's counterexample stays "may fail (not reproduced)";
    - a tool's proof is reported as that tool's proof, with the tool and its trust named, and
      only from a tool whose method is a proof and not a bounded search;
    - a bounded tool result is bounded;
    - where traced execution reached a proof or a reproduced failure, that result stands. A tool
      that says otherwise is recorded as a disagreement and never changes the verdict."""
    from . import langtest, universal
    tools = backends.active(lang, chosen)
    if not tools or report.get("error"):
        return report
    traced = {e["name"]: (e["status"], e.get("reason")) for e in report["functions"]}
    for e in report["functions"]:
        if e["status"] in ("bounded_no_violation", "bounded_proof", "tested_no_violation"):
            e["status"] = "inconclusive"         # open to a stronger method; restored below otherwise
    read = universal.c_ops if lang in langtest.LIKE_C else universal.c_operators
    shown = {name: dict(spec, requires=[read(c) for c in spec.get("requires", [])],
                        ensures=[read(c) for c in spec.get("ensures", [])])
             for name, spec in specs.items()} if lang != "python" else specs
    report["specs"] = shown
    try:
        asked(text, lang, report, chosen, path)
    except Exception as e:      # a tool fault leaves every traced verdict as it was
        report["backend_error"] = "%s: %s" % (type(e).__name__, str(e)[:160])
    report["specs"] = specs
    # A tool's counterexample is a proposed input. Where the function can be run, it is run:
    # the real run decides whether this is a failure.
    for e in report["functions"]:
        items = [i for i in (e.get("backend") or {}).get("failures", []) if i.get("inputs")]
        if e["status"] != "potential_counterexample" or not items:
            continue
        real = next((i for i in items if i.get("reran")), None)
        if real:            # the adapter ran the real method itself, in a process of its own, and it failed
            e["universal"] = {"status": "counterexample_confirmed", "reason": "", "failures": [dict(
                {k: real.get(k) for k in ("inputs", "outcome", "line", "clause", "what")},
                evidence="proposed by %s; the real method was run on this input" % e["backend"]["tool"])]}
            e["found_by"] = e["backend"]["tool"]
            traced[e["name"]] = ("counterexample_confirmed", "")
            continue
        seeds = [{"tool": e["backend"]["tool"], "inputs": i["inputs"]} for i in items]
        universal.SEEDS[e["name"]] = seeds
        try:
            res = universal.check_once(text, lang, e["name"], specs.get(e["name"]), 1, 4000)
        except Exception:
            res = {}
        finally:
            universal.SEEDS.pop(e["name"], None)
        for i, s in zip(items, seeds):
            i["replay"] = s.get("replay", "not replayable")
            i["reason"] = i["reason"].replace("not replayed by AnyProof", "run on the real function: " + i["replay"])
        if res.get("status") != "counterexample_confirmed":
            # no tracer runs this function: the test runner of the language runs the real function
            # on the proposed input, and only a failing run makes it a failure
            from . import testing
            passed, big = [], []
            for i in items:
                if lang == "go":
                    from .langplugins import go
                got = testing.confirm(go.package(text, path) if lang == "go" else text, lang, e["name"], specs.get(e["name"]), i["inputs"], passed, big)
                if got:
                    res = {"status": "counterexample_confirmed", "reason": "", "failures": [dict(
                        got, evidence="proposed by %s; the real function was run on this input" % e["backend"]["tool"])]}
                    i["replay"] = "failed"
                    i["reason"] = i["reason"].replace("not replayable", "it failed")
                    break
            every = [i for i in (e.get("backend") or {}).get("failures", [])]
            if every and res.get("status") != "counterexample_confirmed" and all(
                    i.get("inputs") in big or i.get("replay") == "the run asked for more memory than there is" for i in every):
                # says something about the size of a number and hardly anything about the function: what was known before stands
                was, why = traced[e["name"]]
                e["status"] = was
                traced[e["name"]] = (was, "%s. On an input that %s named (%s) it asked for more memory than there is; that is not counted as a failure" % (
                    (why or "").rstrip(". "), e["backend"]["tool"], ", ".join("%s=%s" % x for x in every[0]["inputs"].items())))
            if traced[e["name"]][0] == "tested_no_violation" and every and len(passed) == len(every) and backends.comes_last(
                    next(b for b, _ in tools if b.name == e["backend"]["tool"]), chosen):
                # a prover without a proof always names an input. It was run and is fine, so the function is as tested as before.
                for i in items:
                    i["replay"], i["reason"] = "passed", i["reason"].replace("not replayable", "it did not fail")
                e["status"] = "tested_no_violation"
                traced[e["name"]] = ("tested_no_violation", "%s. %s did not prove it; what it suspected was run and did not fail (%s)" % (
                    (traced[e["name"]][1] or "").rstrip(". "), e["backend"]["tool"], ", ".join("%s=%s" % x for x in every[0]["inputs"].items())))
        if res.get("status") == "counterexample_confirmed":
            e["universal"] = {k: v for k, v in res.items() if k != "function"}
            e["found_by"] = e["backend"]["tool"]
            traced[e["name"]] = ("counterexample_confirmed", res.get("reason", ""))
    if not os.environ.get("ANYPROOF_QUICK"):
        for e in report["functions"]:       # a proof inside limits must not end a search that was going well: a failure may lie behind them
            if e["status"] in ("bounded_proof", "bounded_no_violation") and traced.get(e["name"], ("",))[0] == "bounded_no_violation" and "more paths remain" in (traced[e["name"]][1] or ""):
                more = _further(text, lang, e["name"], specs.get(e["name"]))
                if more.get("status") in ("counterexample_confirmed", "paths_proved"):
                    e["universal"] = {k: v for k, v in more.items() if k != "function"}
                    e["status"], traced[e["name"]] = more["status"], (more["status"], more.get("reason", ""))
    for e in report["functions"]:
        # a function that only a tool lists has no verdict of traced execution
        was, why = traced.get(e["name"], ("unsupported", e.get("engine_reason") or e.get("reason")))
        now, b = e["status"], e.get("backend") or {}
        said = b.get("status")
        e.pop("engine_status", None), e.pop("engine_reason", None), e.pop("engine_note", None)
        keep = False
        if was in FINAL:
            if (was, said) in (("counterexample_confirmed", "tool_proved"), ("paths_proved", "potential_counterexample")):
                e["disagreement"] = ("%s reports %s; the %s by traced execution stands" % (
                    b.get("tool"), "a proof" if said == "tool_proved" else "a possible failure it did not reproduce",
                    "reproduced failure" if was == "counterexample_confirmed" else "proof"))
        elif not report.get("backend_error") and b and now == was == said == "tested_no_violation" and b.get("method") == backends.TESTING:
            # the chosen test tool also passed: say so, with its own count
            why = "%s. Also tested by %s: %s" % ((why or "").rstrip(". "), b.get("tool"), (b.get("reason") or "").split(". This is a test")[0])
        elif report.get("backend_error") or not b or now == was:
            pass
        elif now == "tool_proved":
            keep = True
            e["reason"] = "%s. Traced execution alone: %s" % (
                (e.get("reason") or "all proof goals discharged").rstrip("."), WORDS.get(was, was))
        elif now == "counterexample_confirmed" and said == now:
            keep = True         # the tool's route ran the real function on the tool's input, and it failed
            e["found_by"] = b.get("tool")
        elif now == "potential_counterexample":
            keep = True
            e["reason"] = ("%s reports a possible failure; it was not reproduced by running the function. "
                           "Traced execution alone: %s" % (b.get("tool"), WORDS.get(was, was)))
        elif now == "tested_no_violation" and was in ("unsupported", "inconclusive") and b.get("method") == backends.TESTING:
            keep = True         # a test tool's passing run: a test, worded as one
            e["reason"] = "%s [%s]. This is a test, not a proof. Not proved because: %s" % (
                (e.get("reason") or "").rstrip("."), b.get("tool"), why or WORDS.get(was, was))
        elif now == "bounded_proof" and was in ("unsupported", "inconclusive", "tested_no_violation", "bounded_no_violation") or (
                now == "bounded_no_violation" and was in ("unsupported", "inconclusive", "tested_no_violation")):
            keep = True
            if was == "tested_no_violation":
                e["reason"] = "%s. Also tested: %s" % ((e.get("reason") or "").rstrip("."), (why or "").split(". Not proved because")[0])
        if keep:
            e["engine_status"], e["engine_reason"] = was, why        # what traced execution said
        else:
            e["status"] = was
            if why is None:
                e.pop("reason", None)
            else:
                e["reason"] = why
    return report


def locked(root, report):
    from . import record
    return record.apply_lock(root, report)


def check_file(root, name, timeout_ms=4000, fresh=False, extra=None, backend="auto"):
    """Verify one file relative to root. Reuses a stored result only when the
    source bytes, contracts, engine and limits are all identical."""
    root = Path(root)
    path = root / name
    lang = api.LANGS.get(path.suffix.lower())
    if lang is None:
        return {"path": name, "error": "no frontend for this file type", "functions": []}
    try:
        raw = path.read_bytes()
    except OSError as e:
        return {"path": name, "error": str(e), "functions": []}
    if len(raw) > MAX_BYTES:
        return {"path": name, "error": "file larger than %d bytes; not analysed" % MAX_BYTES, "functions": []}
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        return {"path": name, "error": "not UTF-8 text", "functions": []}
    read = set()
    specs = source_specs(text, lang, read)
    specs.update(extra or {})
    from . import methods, procs, slices, universal
    conf, wrong = methods.config(root)
    if wrong:
        return {"path": name, "error": wrong, "functions": []}
    backend, chosen_by = methods.choose(lang, backend, conf)
    if backend not in methods.names(lang) + ["cross", "engine"]:
        return {"path": name, "error": "no method named %s for %s (chosen by %s); available: %s" % (
            backend, lang, chosen_by, ", ".join(methods.names(lang))), "functions": []}
    # "traced": AnyProof's own traced execution alone.
    # "auto" and "hybrid": the same, and the installed verifiers: for what it leaves open, and as a check of its proofs.
    # Without an installed verifier for the language, "auto" is traced execution alone.
    # "cross": the earlier engine, a development cross-check.
    if backend == "auto" and any(b.method != backends.TESTING or getattr(b, "on_request", None) is False
                                 for b, _ in backends.active(lang, "auto")):
        backend = "hybrid"
    one_tool = backend if any(b.name == backend for b in backends.REGISTRY) else None
    if one_tool:            # one named tool: traced execution first, then that tool for what is open
        backend = "hybrid"
    single, mixed = backend in ("auto", "traced", "hybrid", "tested"), backend == "hybrid"
    if backend == "cross":
        backend = "auto"
    tools = [("universal", universal.VERSION)] + (others(text, path) if lang == "python" else []) + (
        headers(text, path) if lang in ("c", "cpp", "objc") else []) + compilers(lang) + slices.inputs(lang, path) + crates(lang, path) + packages(text, lang, path) + (
        [(b.name, v) for b, v in backends.active(lang, one_tool or "auto")] if mixed or backend == "auto" else []) if single else (
        [(b.name, v) for b, v in backends.active(lang, backend)] if backend != "engine" else [])
    alone = None
    if lang == "java":          # another file of the project can change what this one means
        from . import names as own_names
        alone = own_names.java(text, str(Path(root) / name))
        if any(t[0] == "jbmc" for t in tools):      # its result is about the project's other sources as well
            from . import java_project
            alone = [alone, java_project.inputs(str(path))]
    # right after an edit the tools have little time: what they leave open then is asked again by a full check
    until = os.environ.get("ANYPROOF_TOOLS_UNTIL") if os.environ.get("ANYPROOF_QUICK") else None
    k = key(text, [specs, backend, tools, alone] + (["quick"] if until else []), timeout_ms)
    file = store(root, name)
    if not fresh and file.is_file():
        try:
            saved = json.loads(file.read_text())
            if saved.get("key") == k and saved.get("path") == name:
                saved["reused"] = True
                return locked(root, saved)
        except (OSError, ValueError):
            pass
    started = time.time()
    written = specs
    from . import simple
    two = simple.plan(text, specs, str(path)) if lang == "python" and single else None
    if two:
        written = {n: dict(s, simple=two.sources[n]) if n in two.sources else s for n, s in specs.items()}
    if lang in ("c", "cpp", "objc"):
        specs = {n: not_null(text, n, s) for n, s in specs.items()}
    if two and two.made:        # a contract names a simple version of its function: both are compared, in a copy of the file
        report = simple.check(lambda folder, file, more: check_file(folder, file, timeout_ms, True, more, one_tool or backend), name, two, text)
        report["specs"] = written
        report.pop("chosen_method", None)
        report.pop("chosen_by", None)
        if backend != "auto":
            report["chosen_method"], report["chosen_by"] = one_tool or backend, chosen_by
        return kept(root, file, unfit(report, two), text, lang, read, name, k, started)
    try:
        if backend == "tested":     # inherited by the processes that check the functions
            os.environ["ANYPROOF_TESTED_ONLY"] = chosen_by
        report = traced_report(text, lang, specs, timeout_ms, path=path) if single else api.verify_source(
            text, lang, specs, None, timeout_ms)
    except RecursionError:
        report = {"error": "source nesting too deep to analyse", "functions": []}
    except Exception as e:  # an engine fault must never look like a verdict
        report = {"error": "internal error: %s: %s" % (type(e).__name__, str(e)[:200]), "functions": [],
                  "internal_error": True}
    finally:
        os.environ.pop("ANYPROOF_TESTED_ONLY", None)
    report["specs"] = written
    if backend != "auto":
        report["chosen_method"], report["chosen_by"] = one_tool or backend, chosen_by
    procs.UNTIL[0] = float(until) if until else None
    try:
        ask = lang == "python" and mixed and not report.get("internal_error")
        with backends.side_by_side(text, lang, report, specs, one_tool or "auto", {"path": str(path)}, function_jobs()) if ask else contextlib.nullcontext():
            if single and backend not in ("traced", "tested") and not report.get("internal_error"):
                try:
                    second_opinion(text, lang, report, path, specs, one_tool or "auto", every=mixed)
                except Exception as e:      # a tool's fault is no evidence either way
                    report["second_opinion_error"] = "%s: %s" % (type(e).__name__, str(e)[:160])
            if mixed and not report.get("internal_error"):
                hybrid(text, lang, report, path, specs, one_tool or "auto")
        if lang == "python" and backend not in ("traced", "tested", "engine") and single and not report.get("internal_error"):
            from . import in_place
            try:
                in_place.annotate(text, report, str(path), specs)
            except Exception as e:
                report["in_place"] = "%s: %s" % (type(e).__name__, str(e)[:160])
    finally:
        procs.UNTIL[0] = None
    report["specs"] = written           # shown, stored and locked as the person wrote it
    if not report.get("internal_error") and not single:
        report["cross_check_only"] = True
        try:
            asked(text, lang, report, backend, path)
        except Exception as e:  # a backend fault leaves the engine's verdicts untouched
            report["backend_error"] = "%s: %s" % (type(e).__name__, str(e)[:160])
    return kept(root, file, unfit(report, two), text, lang, read, name, k, started)


def unfit(report, two):
    """Says why a clause that names a second version was not compared."""
    for f in report.get("functions", []) if two else []:
        if f["name"] in two.refused and " not compared: " not in (f.get("reason") or ""):
            mine, why = two.refused[f["name"]]
            f["reason"] = "%s. %s not compared: %s" % ((f.get("reason") or "").rstrip("."), " and ".join("'%s'" % c for c in mine), why)
    return report


def kept(root, file, report, text, lang, read, name, k, started):
    """The report, completed and stored."""
    unread.mark(report, text, lang, read, LEAD)
    report.update(path=name, key=k, checked_at=int(started), seconds=round(time.time() - started, 2))
    if not report.get("internal_error"):
        try:
            file.parent.mkdir(parents=True, exist_ok=True)
            ignore = file.parent / ".gitignore"
            if not ignore.exists():
                ignore.write_text("*\n")          # stored results are local and never belong in a commit
            tmp = file.with_suffix(".tmp%d" % os.getpid())
            tmp.write_text(json.dumps(report, sort_keys=True))
            os.replace(tmp, file)
        except OSError:
            pass
    return locked(root, report)


def discover(root, paths):
    root = Path(root).resolve()
    found = []
    for p in paths or ["."]:
        p = (root / p).resolve() if not os.path.isabs(p) else Path(p).resolve()
        if p.is_file():
            if p.suffix.lower() in api.LANGS and p.is_relative_to(root):
                found.append(p.relative_to(root).as_posix())
            continue
        for base, dirs, files in os.walk(p):
            dirs[:] = sorted(d for d in dirs if d not in SKIP and not d.startswith(".")
                             and not (Path(base) / d).is_symlink())
            for f in sorted(files):
                q = Path(base) / f
                if q.suffix.lower() in api.LANGS and not q.is_symlink() and q.is_relative_to(root):
                    found.append(q.relative_to(root).as_posix())
    return sorted(set(found))


def changed(root):
    """Files changed against HEAD plus untracked ones, from git."""
    out = set()
    for cmd in (["git", "diff", "--name-only", "HEAD"], ["git", "ls-files", "--others", "--exclude-standard"]):
        try:
            r = procs.call(cmd, cwd=root, capture_output=True, text=True, timeout=20)
        except (OSError, subprocess.TimeoutExpired):
            return None
        if r.returncode != 0:
            return None
        out.update(x for x in r.stdout.split("\n") if x)
    return sorted(n for n in out if Path(n).suffix.lower() in api.LANGS and (Path(root) / n).is_file())


def _job(a):
    return check_file(*a)


def check_paths(root, names, timeout_ms=4000, fresh=False, jobs=None, progress=None, backend="auto"):
    jobs = jobs or max(1, min(8, (os.cpu_count() or 2) - 1))
    # Worker interpreters must not import from the folder being checked: a project file named
    # like a standard module (signal.py, json.py) would otherwise replace it and break the pool.
    os.environ["PYTHONSAFEPATH"] = "1"
    args = [(str(root), n, timeout_ms, fresh, None, backend) for n in names]
    reports = []
    if jobs == 1 or len(args) < 2:
        for a in args:
            reports.append(_job(a))
            if progress:
                progress(reports[-1])
        return reports
    os.environ["ANYPROOF_IN_POOL"] = "1"       # the workers do not start pools of their own
    with concurrent.futures.ProcessPoolExecutor(max_workers=jobs, initializer=procs.follow_parent) as pool:
        for r in pool.map(_job, args):
            reports.append(r)
            if progress:
                progress(r)
    return reports


def summary(reports):
    total, depends = {}, {}
    files_with_errors = 0
    for r in reports:
        if r.get("error"):
            files_with_errors += 1
        for f in r.get("functions", []):
            total[f["status"]] = total.get(f["status"], 0) + 1
            if f["status"] == "conditional":
                kinds = "+".join(k for k in ("calls", "values", "names") if (f.get("assumed_classes") or {}).get(k))
                depends[kinds or "a callee contract"] = depends.get(kinds or "a callee contract", 0) + 1
    return {"files": len(reports), "file_errors": files_with_errors, "functions": sum(total.values()),
            "by_status": dict(sorted(total.items())), "conditional_on": dict(sorted(depends.items()))}


WORDS = {
    "model_proved": "proved (solver level)",
    "conditional": "holds only under listed assumptions",
    "counterexample_confirmed": "FAILS (input reproduced)",
    "potential_counterexample": "may fail (not reproduced)",
    "inconclusive": "not decided",
    "vacuous": "contract can never be satisfied",
    "unsupported": "not analysed",
    "invalid_specification": "contract not understood",
    "unchecked": "not checked",
    "guessed_failure": "fails on an input whose type was guessed",
    "bounded_no_violation": "no failure found, but the search was not complete (not a proof)",
    "bounded_proof": "BOUNDED proof",
    "tested_no_violation": "TESTED only, contract held on generated inputs (not a proof)",
    "tool_proved": "proved by an installed verifier",
    "paths_proved": "proved on every path of the real code (traced execution)",
    "partly_proved": "PARTLY proved: no failure possible, but some clauses could not be read (not a full proof)",
    "contract_weakened": "CONTRACT WEAKENED since it was approved",
}


def limits_of(f):
    """The limits of a bounded proof: the tool's when a tool decided (`engine_status` then holds the own method's
    answer), otherwise those of AnyProof's own method."""
    own = f.get("universal") or {}
    return own.get("within") if own.get("status") == "bounded_proof" and not f.get("engine_status") else (f.get("backend") or {}).get("within")


def headline(f):
    """The status of one function in words. A tool's proof is about calls that return, unless the
    adapter says that the tool also proved that every call returns; so is a traced proof that
    closed a loop or a recursion with an invariant."""
    st = f["status"]
    if st == "tool_proved" and not (f.get("backend") or {}).get("terminates") \
            or st == "paths_proved" and any((f.get("universal") or {}).get(k) for k in ("loops_with_invariants", "partial_callees")):
        return WORDS[st] + ", for calls that return (that it always returns is not proved)"
    if st == "tested_no_violation" and (f.get("universal") or f).get("no_contract"):
        return "TESTED only, no crash on generated inputs (no contract, not a proof)"
    if st == "bounded_proof":
        return "%s, only for: %s" % (WORDS[st], limits_of(f))
    return WORDS.get(st, st)


QUIET = (PROVED, "tool_proved", "paths_proved", "conditional", "bounded_no_violation")     # listed only with --all; a bounded proof always is, for its limits


PLAIN = {"ub:out-of-bounds": "reads or writes outside the array", "ub:signed-overflow": "the result does not fit the integer type",
         "ub:missing-return": "ends without returning a value", "ub:division-by-zero": "divides by zero",
         "ub:uninitialized-read": "reads a variable that has no value yet", "ub:signed-shift-overflow": "shifts out of the integer type",
         "ub:shift-out-of-range": "shifts by a negative or too large number"}


def values(inputs):
    """An input as a person writes it: price=64, off=-1."""
    if not isinstance(inputs, dict):
        return json.dumps(inputs)
    return ", ".join("%s=%s" % (k, json.dumps(v, ensure_ascii=False)) for k, v in inputs.items()) or "no arguments"


def first(reason):
    """The first sentence of a reason. The whole of it is in the JSON output and with --all."""
    if reason.startswith("there is no proof method") and "Not tested either: " in reason:      # what the reader can change
        reason = "not tested: " + reason.split("Not tested either: ", 1)[1].replace("not run on generated inputs: ", "", 1)
    m = re.search(r"(?<=[^.\d][^.])\.\s+(?=[A-Z0-9'])", reason)
    return reason[:m.start()] if m else reason


def render(report, verbose=False, out=None):
    out = out or sys.stdout
    name = report["path"]
    if report.get("error"):
        print("%s: not analysed: %s" % (name, report["error"]), file=out)
        return
    if report.get("chosen_method") and (verbose or report.get("chosen_by") != "default"):
        print("%s: method %s (chosen by %s)" % (name, report["chosen_method"], report.get("chosen_by")), file=out)
    if report.get("backend_note"):
        print("%s: %s" % (name, report["backend_note"]), file=out)
    if report.get("contract_note"):
        print("%s: a contract line was %s" % (name, report["contract_note"]), file=out)
    for f in report["functions"]:
        st = f["status"]
        if st in QUIET and not verbose:
            for said in (f.get("contract_note"), (f.get("universal") or {}).get("weak_contract")):
                if said:
                    print("%s:%s %s: %s" % (name, f.get("line") or "?", f["name"], said), file=out)
            continue
        line = f.get("line")
        traced = (f.get("universal") or {}).get("status") == st
        via = " [%s]" % f["backend"]["tool"] if f.get("backend") and f.get("engine_status") and not traced else ""
        print("%s:%s %s: %s%s%s" % (name, line if line else "?", f["name"], headline(f), via,
                                     " — " + (f["reason"] if verbose else first(f["reason"])) if f.get("reason") else ""), file=out)
        if f.get("contract_note"):
            print("    %s" % f["contract_note"], file=out)
        if (f.get("backend") or {}).get("missing") and st == "potential_counterexample":
            print("    the contract does not say how long the arrays are. If every caller guarantees it, add %s" % (
                " and ".join("'// requires: %s'" % c for c in f["backend"]["missing"])), file=out)
        for item in (f.get("backend") or {}).get("failures", []):
            print("      %s%s (%s)" % (item["what"], " at line %s" % item["line"] if item.get("line") else "",
                                       item["reason"]), file=out)
        u = f.get("universal") or {}
        for item in u.get("failures", []) if st in ("counterexample_confirmed", "guessed_failure") else []:
            print("    with %s: %s%s%s" % (values(item["inputs"]), item["outcome"] if verbose else PLAIN.get(item["outcome"], item["outcome"]),
                                           ", which breaks '%s'" % item["clause"] if item.get("clause") else "",
                                           " (%s)" % item["evidence"] if verbose else ""), file=out)
        extra = u.get("if_added") if st == "counterexample_confirmed" else None
        if extra:
            print("    the contract does not say how long the array is. Only if every caller guarantees it, add %s; the result would then be: %s%s" % (
                " and ".join("'// requires: %s'" % c for c in extra["requires"]), WORDS[extra["status"]],
                " (%s)" % extra["reason"][:200] if extra.get("reason") and extra["status"] != "paths_proved" else ""), file=out)
            for item in extra["failures"]:
                print("      with %s -> %s%s" % (json.dumps(item["inputs"]), item["outcome"],
                                                 " breaks '%s'" % item["clause"] if item.get("clause") else ""), file=out)
        if u.get("weak_contract"):
            print("    %s" % u["weak_contract"], file=out)
        for case in u.get("cases", []) if st == "paths_proved" else []:
            print("    %s" % case, file=out)
        w = u.get("without_contract")
        if w:
            print("    ignoring the contract: %s%s" % (WORDS.get(w["status"], w["status"]),
                                                      " — " + w["reason"] if w.get("reason") else ""), file=out)
            for item in w.get("failures", []):
                print("      with %s -> %s (%s; the contract was not used, so this may be an input it excludes)"
                      % (json.dumps(item["inputs"]), item["outcome"], item["evidence"]), file=out)
        for item in u.get("feedback", []):
            print("    line %s: %s %s; example state %s" % (
                item["line"], "invariant '%s'" % item["invariant"] if item.get("invariant") else
                "for '%s'," % item["clause"], item["problem"], json.dumps(item.get("state_before"))), file=out)
        b = f.get("backend") or {}
        if b.get("status") == "inconclusive" and not f.get("engine_status") and b.get("reason"):
            print("    %s: %s" % (b["tool"], b["reason"]), file=out)
        if f.get("engine_note"):
            print("    built-in engine, ignoring the contract in the source: %s" % WORDS.get(f["engine_status"],
                                                                                         f["engine_status"]), file=out)
        for g in (f.get("backend") or {}).get("open_goals", [])[:6]:
            print("      open goal: %s" % g, file=out)
        for p in f.get("properties", []):
            if p["status"] == PROVED and not verbose:
                continue
            print("    %s: %s  [%s]" % (p["id"], p["claim"], WORDS.get(p["status"], p["status"])), file=out)
            for item in ([p] if p.get("inputs") is not None else []) + p.get("failures", []):
                if item.get("inputs") is not None:
                    print("      with %s -> %s%s (%s)" % (
                        json.dumps(item["inputs"]), item.get("outcome") or item.get("what"),
                        " at line %s" % item["line"] if item.get("line") else "", item.get("evidence") or item.get("reason", "")), file=out)
                elif item.get("reason"):
                    print("      %s: %s" % (item.get("what", ""), item["reason"]), file=out)
    if not verbose:         # what is fine takes one line
        for kinds, words in ((("paths_proved", PROVED), "proved for every input"), (("tool_proved",), "proved by an installed verifier"),
                             (("conditional",), WORDS["conditional"]), (("bounded_no_violation",), WORDS["bounded_no_violation"])):
            for returns in (False, True):
                fine = ["%s%s" % (f["name"], " [%s]" % f["backend"]["tool"] if f["status"] == "tool_proved" and f.get("backend") else "")
                        for f in report["functions"] if f["status"] in kinds and ("calls that return" in headline(f)) == returns]
                if fine:
                    print("%s: %s%s: %s" % (name, words, ", if it returns" if returns else "", ", ".join(fine)), file=out)


def exit_code(reports, strict=False, contracts=False, enough="proved"):
    """`enough` is the project's own setting of the weakest level it accepts (bounded or tested):
    it relaxes --strict and --contracts-proved and nothing else."""
    from . import methods
    fine = methods.ACCEPT.get(enough, set())
    statuses = {f["status"] for r in reports for f in r.get("functions", [])}
    if contracts:
        # The gate for continuous integration: a function that carries a contract must be proved.
        for r in reports:
            specs = r.get("specs") or {}
            for f in r.get("functions", []):
                spec = specs.get(f["name"]) or {}
                if (spec.get("ensures") or spec.get("raises")) and f["status"] not in fine and f["status"] not in (
                        PROVED, "tool_proved", "paths_proved", "counterexample_confirmed", "contract_weakened",
                        "invalid_specification", "vacuous"):
                    statuses.add("$contract_unproved")
    if "counterexample_confirmed" in statuses:
        return 3
    if any(r.get("internal_error") for r in reports):
        return 2
    if "invalid_specification" in statuses or "vacuous" in statuses or "contract_weakened" in statuses:
        return 1            # a contract that cannot be read or can never apply needs the author
    if "$contract_unproved" in statuses:
        return 2
    statuses.discard("$contract_unproved")
    if strict and (statuses - {PROVED, "tool_proved", "paths_proved"} - fine or any(r.get("error") for r in reports)):
        return 2
    return 0


def main(argv=None):
    import argparse
    ap = argparse.ArgumentParser(prog="anyproof check", description=(
        "Check Python, C, C++, Java and Rust files for runtime failures and contract violations. "
        "Exit 3 when a failing input was reproduced, 2 on an engine fault (or, with --strict, "
        "when anything is left unproved), 1 when a contract cannot be read or can never apply, else 0. Exit 0 is not a claim that everything is proved: read the summary."))
    ap.add_argument("paths", nargs="*", help="files or folders (default: the current folder)")
    ap.add_argument("--changed", action="store_true", help="only files changed against git HEAD")
    ap.add_argument("--strict", action="store_true", help="fail unless every function is proved")
    ap.add_argument("--contracts-proved", action="store_true",
                    help="for continuous integration: also fail (exit 2) when a function that carries an ensures "
                         "or raises clause is not proved. Exit 3 is a reproduced failure, 1 a weakened or "
                         "unreadable contract")
    ap.add_argument("--fresh", action="store_true", help="ignore stored results")
    ap.add_argument("--all", action="store_true",
                    help="also list functions with no finding (proved, conditional, bounded)")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--jobs", type=int)
    ap.add_argument("--timeout-ms", type=int, default=4000)
    ap.add_argument("--backend", default="auto",
                    help="auto: traced execution of the real code, the method that gives AnyProof's verdicts. "
                         "hybrid: the same, then the installed verifiers for what it leaves open; their "
                         "counterexamples are run on the real function and only a real failing run is reported "
                         "as a failure. For development: cross (the earlier model-based engine), engine, or one "
                         "verifier name")
    ap.add_argument("--method", default=None,
                    help="the method to use, one of those listed by 'anyproof methods': auto, traced, hybrid, "
                         "tested, or an installed verifier. A method named in the project's .anyproof.json is "
                         "used instead")
    ap.add_argument("--record", action="store_true",
                    help="write a proof record per file under .anyproof/records, for a reviewer to read")
    ap.add_argument("--lock", action="store_true",
                    help="approve the present contracts of these files: later checks report any contract that "
                         "asks more of callers or promises less. For the person responsible, not for an agent")
    ap.add_argument("--lean", action="store_true",
                    help="re-check solver-level proofs in Lean where the function is in the covered fragment")
    a = ap.parse_args(argv)
    root = Path.cwd()
    if a.changed:
        names = changed(root)
        if names is None:
            print("error: --changed needs a git repository", file=sys.stderr)
            return 2
        if a.paths:
            keep = set(discover(root, a.paths))
            names = [n for n in names if n in keep]
    else:
        names = discover(root, a.paths)
        outside = [x for x in a.paths if root.resolve() not in (Path(x).resolve(), *Path(x).resolve().parents)]
        if outside and not names:
            print("error: %s is outside the current folder. Run the check from the project's folder: paths "
                  "are read relative to it, and results are stored there" % ", ".join(outside), file=sys.stderr)
            return 2
    reports = check_paths(root, names, a.timeout_ms, a.fresh, a.jobs,
                          None if a.json else (lambda r: render(r, a.all)), a.method or a.backend)
    from . import record
    if a.lock:
        print("approved the contracts of %d functions (%s)" % (record.lock(root, reports), record.LOCK),
              file=sys.stderr)
    if a.record:
        for file in record.write(root, reports, WORDS):
            print("record: %s" % file, file=sys.stderr)
    checked = lean_recheck(root, reports, not a.json) if a.lean else None
    s = summary(reports)
    if checked is not None:
        s["lean"] = checked
    if a.json:
        print(json.dumps({"summary": s, "files": reports, "note": NOTE}, indent=2))
    else:
        parts = ["%d %s" % (n, WORDS.get(k, k) if a.all else SHORT.get(k, WORDS.get(k, k))) for k, n in s["by_status"].items()]
        print("\n%d file%s, %d function%s: %s%s" % (
            s["files"], "" if s["files"] == 1 else "s", s["functions"], "" if s["functions"] == 1 else "s", (", " if not a.all else "; ").join(parts) or "nothing to check",
            "; %d files not analysed" % s["file_errors"] if s["file_errors"] else ""))
        if s["conditional_on"]:
            only = s["conditional_on"].get("calls", 0)
            print("Of the %d results that hold only under assumptions, %d assume nothing but that called code "
                  "returns normally; the rest also assume that untyped values support the operations used on "
                  "them or that outside names exist." % (sum(s["conditional_on"].values()), only))
        if checked is not None:
            print("Lean re-checked %d of %d solver-level proofs; for those, Z3 and the condition generator are "
                  "no longer trusted (the parser, the lowering and the Lean definition of the IR still are)."
                  % (checked["kernel_checked"], checked["asked"]))
        print(NOTE if a.all else advice(s["by_status"]))
        if not a.all:
            from . import methods
            still = {api.LANGS.get(Path(r["path"]).suffix.lower()) for r in reports
                     if any(f["status"] not in ("tool_proved", "paths_proved", PROVED, "counterexample_confirmed") for f in r.get("functions", []))}
            for lang in sorted(x for x in still if x):
                more = methods.suggest(lang)
                if more:
                    print("To check more %s: %s" % (lang, more))
    from . import methods
    enough = methods.config(root)[0].get("enough", "proved")
    if enough != "proved" and not a.json:
        print("This project accepts '%s' as enough for a function with a contract (%s). Results keep their "
              "own names: a test is not a proof." % (enough, methods.FILE), file=sys.stderr)
    return exit_code(reports, a.strict, a.contracts_proved, enough)


def lean_recheck(root, reports, show):
    """Attach Lean's answer to every function the engine itself proved. The status is not changed."""
    from . import lean
    asked = done = 0
    for r in reports:
        todo = [f for f in r.get("functions", []) if f["status"] == PROVED and not f.get("engine_status")]
        lang = api.LANGS.get(Path(r["path"]).suffix.lower())
        if not todo or lang is None:
            continue
        try:
            got = lean.recheck((Path(root) / r["path"]).read_text(encoding="utf-8"), lang, r.get("specs"))
        except Exception as e:      # a fault here never touches a verdict
            got = {}
            r["lean_error"] = "%s: %s" % (type(e).__name__, str(e)[:160])
        for f in todo:
            f["lean"] = got.get(f["name"], {"lean": "not_rechecked", "reason": "not asked"})
            asked += 1
            done += f["lean"]["lean"] == "kernel_checked"
            if show and f["lean"]["lean"] == "kernel_checked":
                print("%s:%s %s: proof re-checked by Lean's kernel" % (r["path"], f.get("line") or "?", f["name"]))
    return {"asked": asked, "kernel_checked": done}


SHORT = {"counterexample_confirmed": "failing", "guessed_failure": "failing on a guessed type", "potential_counterexample": "may fail",
         "tested_no_violation": "only tested", "bounded_no_violation": "searched without a failure", "bounded_proof": "with a bounded proof",
         "tool_proved": "proved by an installed verifier", "paths_proved": "proved for every input", "partly_proved": "partly proved"}


def advice(seen):
    """What to do next, for the kinds of results there are."""
    out = []
    if "counterexample_confirmed" in seen:
        out.append("To clear a failure, fix the code; or, if callers never pass that input, say so above the function: # requires: ...")
    if "guessed_failure" in seen:
        out.append("A guessed type may be wrong: write the type into the function, and the check goes further.")
    if any(k in seen for k in ("paths_proved", "tool_proved", PROVED)):
        out.append("A proof covers what the contract says, and without a contract only that nothing fails. It trusts AnyProof, the Z3 solver "
                   "and the verifier that is named.")
    return "\n".join(out + ["Details and the meaning of each result: add --all"])


NOTE = ("Proved on every path means: the real function was executed under a tracer, every run was replayed in "
        "the solver, and every branch outcome was executed or shown impossible; loops are covered by invariants "
        "that were checked. It trusts the tracer's table of operator meanings and the solver, and is not "
        "kernel-checked. Proved by an installed verifier means that tool proved the contract as translated for "
        "it, and trusts that tool and the translation. May fail (not reproduced) is a tool's report that no real "
        "run confirmed. A reproduced failure is a real run of the real function. A bounded proof covers the limits it names and nothing beyond them. Searched, not decided and not "
        "analysed results carry no guarantee. For calls that return means: an input on which the function "
        "runs forever is not excluded.")

if __name__ == "__main__":
    sys.exit(main())


def doctor(argv=None):
    rows = backends.doctor()
    if argv and "--json" in argv:
        print(json.dumps({"engine": api.ENGINE_VERSION, "languages": sorted(set(api.LANGS.values())),
                          "backends": rows}, indent=2))
        return 0
    print("Built-in engine %s: python, c, cpp, java, rust (solver level)" % api.ENGINE_VERSION)
    for r in rows:
        print("  %-12s %-10s %-9s %s%s" % (r["backend"], ",".join(r["languages"]), r["method"], r["state"],
                                           "  " + r["version"] if r["version"] else ""))
    return 0
