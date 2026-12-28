"""Entry point of the general engine: source text in, property-level report out.

Statuses are deliberately narrow. ``model_proved`` means every generated
obligation was discharged by the SMT solver over AIR; the frontend, lowering,
VC generator and solver are in the trusted base and are listed in the report.
It is not a kernel-checked or end-to-end result and is never labelled as one.
"""
import hashlib
import json
import sys

from . import procs, ir, front_py, front_ts, names, vc
from .lower import lower_function, Unsupported
from .spec import parse as parse_clause, parse_int, SpecError

ENGINE_VERSION = "general-0.1"
LANGS = {".py": "python", ".c": "c", ".h": "c", ".cc": "cpp", ".cpp": "cpp", ".cxx": "cpp", ".hpp": "cpp",
         ".java": "java", ".rs": "rust"}
from . import langtest       # languages that are tested, not proved
LANGS.update(langtest.SUFFIXES)

TCB = ["source parser for the language (CPython ast or tree-sitter grammar)",
       "lowering of the language to AIR (ap/engine/lower.py), validated by tests only",
       "verification-condition generator (ap/engine/vc.py), not yet proved sound",
       "Z3 SMT solver verdicts, accepted without a proof certificate"]


def build_spec(fn, raw):
    s = vc.Spec()
    raw = raw or {}
    s.requires = [(t, parse_clause(t, fn)) for t in raw.get("requires", [])]
    s.ensures = [(t, parse_clause(t, fn)) for t in raw.get("ensures", [])]
    s.raises = {k: (t, parse_clause(t, fn)) for k, t in (raw.get("raises") or {}).items()}
    for line, items in (raw.get("invariants") or {}).items():
        s.invariants[int(line)] = [(t, parse_clause(t, fn, local=True)) for t in items]
    for line, t in (raw.get("decreases") or {}).items():
        s.decreases[int(line)] = (t, parse_int(t, fn, local=True))
    return s


def parse_source(text, lang):
    why = names.spelling(text, lang)
    if why:
        raise SyntaxError(why)
    if lang in langtest.LANGUAGES:      # a language with a testing level only: its signature reader
        return langtest.LANGUAGES[lang].functions(text)
    return front_py.parse(text) if lang == "python" else front_ts.parse(text, lang)


def lower_module(text, lang):
    """Returns (module, unsupported) where unsupported maps name -> (reason, line)."""
    funcs = parse_source(text, lang)
    # A decorated function, a method, or one with defaults is not called by its
    # plain signature: calls to it are treated as calls to unknown code.
    sigs = {f["name"]: ([t for _, t in f["params"]], f["ret"]) for f in funcs if not f.get("decorated")}
    module, unsupported, order = {}, {}, []
    for f in funcs:
        order.append(f["name"])
        try:
            module[f["name"]] = lower_function(f, sigs, lang)
        except Unsupported as e:
            unsupported[f["name"]] = (e.why, e.line)
    return module, unsupported, order


def python_replay(module, name, args, heap):
    """Run the original Python source on a concrete input in a child process."""
    fn = module[name]
    sources = "\n\n".join(g.source for g in module.values())
    lists = {r: enc(cells) for r, cells in heap["el"].items()}
    # The source is appended, never formatted: it may contain % or braces.
    script = "import json\n" + sources + "\n" + (
        "def enc(v):\n    return {'$map': sorted([k, x] for k, x in v.items())} if isinstance(v, dict) else v\n"
        "def dec(v):\n    return {k: x for k, x in v['$map']} if isinstance(v, dict) else v\n"
        "objs = {int(k): dec(v) for k, v in json.loads(%r).items()}\n"
        "spec = json.loads(%r)\n"
        "args = [objs[a] if is_ref and a else a for a, is_ref in spec]\n"
        "try:\n    out = {'ret': enc(%s(*args))}\n"
        "except BaseException as e:\n    out = {'exc': type(e).__name__}\n"
        "out['lists'] = {str(k): enc(v) for k, v in objs.items()}\n"
        "print(json.dumps(out))\n"
    ) % (json.dumps({str(k): v for k, v in lists.items()}),
         json.dumps([[a, t.kind == "ref"] for (_, t), a in zip(fn.params, args)]), name)
    try:
        p = procs.call([sys.executable, "-I", "-c", script], capture_output=True, text=True, timeout=10)
        return json.loads(p.stdout.strip().splitlines()[-1])
    except Exception:
        return None


def enc(v):
    """A dictionary as JSON keeps its key types: a sorted list of pairs."""
    return {"$map": sorted([k, x] for k, x in v.items())} if isinstance(v, dict) else v


def model_outcome(module, name, args, heap):
    h = ir.copy_heap(heap)
    try:
        res = ir.run(module, name, list(args), h)
    except ir.Trap as t:
        return {"exc": t.kind.split(":", 1)[1] if not t.kind.startswith("defect:") else None, "kind": t.kind}, h
    if module[name].ret.kind == "ref":
        res = enc(h["el"].get(res))
    return {"ret": res}, h


def self_contained(fn):
    """The function runs no code but its own and built-in operations: executing
    it on CPython cannot have effects outside the child process."""
    calls = any(s[0] == "call" for stmts, _ in fn.blocks.values() for s in stmts)
    return not calls and all(classify(what) == "values" for _, what in fn.opaque)


def confirm_on_python(module, name, entry):
    """Compare the reference semantics with CPython on a counterexample."""
    args, heap = entry.pop("concrete")
    if "." in name:
        return      # a method: reproduced in the reference semantics only
    if entry["status"] == "potential_counterexample":
        # The reference semantics cannot execute an unmodelled operation; CPython can.
        expect = entry.pop("expect", None) or ""
        if not self_contained(module[name]):
            return
        real = python_replay(module, name, args, heap)
        if real and real.get("exc") and expect == "raise:" + real["exc"]:
            entry.update(status="counterexample_confirmed", outcome=expect,
                         evidence="reproduced on CPython %d.%d; the reference semantics cannot execute "
                                  "this function" % sys.version_info[:2])
            entry.pop("reason", None)
        return
    real = python_replay(module, name, args, heap)
    if real is None:
        return
    model, h = model_outcome(module, name, args, heap)
    agree = False
    if "exc" in real:
        agree = model.get("exc") == real["exc"]
    elif model.get("kind", "").startswith("defect:returns-None"):
        agree = real.get("ret") is None
    elif "ret" in model:
        agree = real.get("ret") == model["ret"] and all(real["lists"].get(str(r)) == enc(h["el"][r]) for r in heap["el"])
    if agree:
        entry["evidence"] = "replayed in the reference semantics and reproduced on CPython %d.%d" % sys.version_info[:2]
    else:
        entry["status"] = "inconclusive"
        entry["reason"] = "the reference semantics and CPython disagree on this input; this is a defect in AnyProof's translation"
        entry["translation_mismatch"] = {"cpython": real, "model": model}


CLASSES = {"calls": "call%s into code outside this function return%s normally",
           "values": "operation%s on untyped values %s supported by those values",
           "names": "name%s defined outside this function exist%s"}


def classify(what):
    """What kind of thing an assumption is about: other code, the types of
    untyped values, or names defined elsewhere."""
    if what.startswith(("the global name", "import of")):
        return "names"
    if what.startswith(("call to", "comprehension", "with ")) and "raises nothing and modifies no list" not in what:
        return "calls"
    if what.startswith(("comprehension", "with ")):
        return "calls"
    return "values"


def assumption_summary(assumed):
    counts = {}
    for _, what in assumed:
        counts[classify(what)] = counts.get(classify(what), 0) + 1
    parts = []
    for key in ("calls", "values", "names"):
        n = counts.get(key, 0)
        if n:
            one = n == 1
            verb = ("s" if one else "") if key != "values" else ("is" if one else "are")
            parts.append("%d %s" % (n, CLASSES[key] % ("" if one else "s", verb)))
    return counts, "no failure of its own found, assuming " + "; ".join(parts)


def explicit_raises(fn, properties, entry):
    """With no raises clause, an exception the source raises on purpose is listed
    as behaviour, not reported as a failure. The claim text says so exactly."""
    explicit = set(fn.explicit)
    if not explicit:
        return
    for p in properties:
        if p["kind"] != "safety":
            continue
        kept, listed = [], []
        for item in p.get("failures", []):
            if (item.get("what"), item.get("line")) in explicit:
                listed.append({"exception": item["what"].split(":", 1)[-1], "line": item["line"],
                               "inputs": item.get("inputs")})
            else:
                kept.append(item)
        for kind in {k for k, _ in explicit}:
            p.get("sites", {}).pop(kind, None)
        names = sorted({k.split(":", 1)[-1] for k, _ in explicit})
        p["claim"] = "no runtime failure other than the exceptions raised explicitly in the source (%s)" % ", ".join(names)
        p["failures"] = kept
        if not kept:
            p.pop("failures")
        p["status"] = vc.worst([f["status"] for f in kept] + ["model_proved"])
        entry["raises_explicitly"] = names
        if listed:
            entry["explicit_raise_examples"] = listed[:5]


def verify_source(text, lang, specs=None, functions=None, timeout_ms=4000):
    specs = specs or {}
    report = {"engine": ENGINE_VERSION, "semantics": ir.SEMANTICS_VERSION, "language": lang,
              "source_sha256": hashlib.sha256(text.encode()).hexdigest(), "trusted_base": TCB, "functions": []}
    try:
        module, unsupported, order = lower_module(text, lang)
    except SyntaxError as e:
        report["error"] = str(e)
        return report
    parsed, bad_spec = {}, {}
    for name, fn in module.items():
        try:
            if name in specs:
                parsed[name] = build_spec(fn, specs[name])
        except SpecError as e:
            bad_spec[name] = str(e)
    results = {}
    for name in order:
        entry = {"name": name}
        if name in unsupported:
            why, line = unsupported[name]
            entry.update(status="unsupported", reason=why, line=line)
        elif name in bad_spec:
            entry.update(status="invalid_specification", reason=bad_spec[name])
        else:
            fn = module[name]
            entry.update(line=fn.line, ir_sha256=fn.digest(), assumptions=fn.assumptions,
                         specified=name in specs)
            try:
                eng = vc.Engine(fn, module, {k: v for k, v in parsed.items()}, timeout_ms)
                if name not in parsed:
                    eng.specs = dict(eng.specs)
                r = eng.verify()
            except vc.Inconclusive as e:
                entry.update(status="inconclusive", reason=str(e))
            except Unsupported as e:
                entry.update(status="unsupported", reason=e.why, line=e.line)
            else:
                if "vacuous" in r:
                    entry.update(status="vacuous", reason=r["vacuous"])
                else:
                    for p in r["properties"]:
                        for item in [p] + p.get("failures", []):
                            if "concrete" in item:
                                if lang == "python":
                                    confirm_on_python(module, name, item)
                                item.pop("concrete", None)
                            item.pop("expect", None)
                        if p.get("failures"):
                            p["status"] = vc.worst([f["status"] for f in p["failures"]] + ["model_proved"])
                    entry.update(properties=r["properties"], inferred_invariants=r["invariants"], notes=r["notes"],
                                 depends_on=sorted(eng.calls.get(name, ())))
                    if name not in parsed or not parsed[name].raises:
                        explicit_raises(fn, r["properties"], entry)
                    entry["status"] = vc.worst([p["status"] for p in r["properties"] if p["kind"] != "termination"])
                    assumed = sorted(set(fn.opaque) | set(eng.assumed))
                    if assumed:
                        entry["assumed"] = [{"line": l, "what": w} for l, w in assumed[:40]]
                        entry["assumed_count"] = len(assumed)
                        entry["assumed_classes"] = assumption_summary(assumed)[0]
                        if entry["status"] == "model_proved":
                            entry["status"] = "conditional"
                            entry["reason"] = assumption_summary(assumed)[1]
                        for p in entry["properties"]:
                            if p["status"] == "model_proved":
                                p["status"] = "conditional"
        results[name] = entry
    # A proof that used a callee contract is conditional until that contract is itself proved.
    changed = True
    while changed:
        changed = False
        for name, entry in results.items():
            if entry.get("status") != "model_proved":
                continue
            weak = [d for d in entry.get("depends_on", []) if d != name and results.get(d, {}).get("status") != "model_proved"]
            if weak:
                entry["status"] = "conditional"
                entry["reason"] = "relies on the contract of %s, which is not proved here" % ", ".join(weak)
                for p in entry["properties"]:
                    if p["status"] == "model_proved" and p["kind"] != "termination":
                        p["status"] = "conditional"
                changed = True
    report["functions"] = [results[n] for n in order if functions is None or n in functions]
    return report


def verify_file(path, specs=None, functions=None, timeout_ms=4000):
    import os
    lang = LANGS.get(os.path.splitext(path)[1].lower())
    if lang is None:
        return {"engine": ENGINE_VERSION, "error": "no frontend for this file type", "functions": []}
    with open(path, encoding="utf-8") as fh:
        return verify_source(fh.read(), lang, specs, functions, timeout_ms)
