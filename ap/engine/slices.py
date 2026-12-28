"""One function of a real project, cut out with exactly what it uses.

A real file holds imports, macros, classes and state that have nothing to do with most of its functions, and a method that
reads whole files refuses them all for the sake of one. When a function cannot be checked in its file, it is cut out: the
function, the functions of the project it reaches, and the constants and types they name, and nothing else. The cut text is
then checked like any other file.

A cut is only worth anything when every name in it means what it means in the project. Each language's module says how it
makes sure of that, refuses (Refused) when it cannot, and adds to the notes whatever it had to rely on: a note is shown
as part of the trust of the result, never dropped.

    cut(text, lang, name, line, path) -> {"text": the cut file, "notes": [trust, ...]}

`line` is the line of the function in its file: a name can be declared several times. The function keeps its line in
the cut text, so that loops, invariants and reports still point into the file.
"""
import importlib
import re

from . import names

MODULES = {"c": "slice_c", "java": "slice_java", "rust": "slice_rust"}


def cut(text, lang, name, line, path):
    from .universal import Refused
    why = names.spelling(text, lang)
    if why:             # written so that a reader sees another program than the compiler
        raise Refused(why)
    if lang not in MODULES:
        raise Refused("functions of this language are not cut out")
    try:
        module = importlib.import_module("." + MODULES[lang], __package__)
    except ModuleNotFoundError:
        raise Refused("functions of this language are not cut out")
    return module.cut(text, name, line, path)


def listed(text, lang, path):
    """[{"name", "line"}] of the functions of a file that cannot be read as it is written, or nothing."""
    from .universal import Refused
    if lang != "c" or not path or names.spelling(text, lang):
        return []
    from . import slice_c
    try:
        return slice_c.functions(str(path))
    except (Refused, OSError):
        return []


def inputs(lang, path):
    """What a cut depends on besides the file itself, for the key of a stored result."""
    if lang not in MODULES:
        return []
    try:
        module = importlib.import_module("." + MODULES[lang], __package__)
    except ModuleNotFoundError:
        return []
    return module.inputs(str(path)) if hasattr(module, "inputs") else []


def written(value, shown):
    """A result with the inputs named as the source writes them: item->type and not item__type."""
    if not shown:
        return value
    if isinstance(value, str):
        return re.sub(r"\b(?:%s)\b" % "|".join(sorted(map(re.escape, shown), key=len, reverse=True)), lambda m: shown[m.group(0)], value)
    if isinstance(value, dict):
        return {written(k, shown) if isinstance(k, str) else k: written(v, shown) for k, v in value.items()}
    return [written(v, shown) for v in value] if isinstance(value, (list, tuple)) else value


def refused(whole, why):
    """The answer for the whole file, with the reason that says what stands in the way of this function."""
    if re.search(r" has no declared type| has a type outside this version|^could not read the source|^the file |^a macro ", whole.get("reason", "")):
        whole = dict(whole, reason=why, in_the_file=whole["reason"])
    return dict(whole, cut_refused=why), None


def check(text, lang, name, line, path, spec, max_paths, timeout_ms, whole):
    """The result for the function cut out of its file, or `whole`, the result for the whole file, when that is no better."""
    from . import universal
    try:
        made = cut(text, lang, name, line, path)
    except universal.Refused as e:
        return refused(whole, str(e))
    except Exception as e:                          # a fault here never hides the first answer
        return dict(whole, cut_refused="internal error: %s: %s" % (type(e).__name__, str(e)[:160])), None
    shown = made.get("names") or {}
    if shown and spec:
        from .slice_c_structs import clause
        for c in spec.get("ensures", []):
            now = re.sub(r"\bold\(\s*[\w.>-]+\s*\)", "", c)
            moved = sorted(shown[w] for w in made["changed"] if w in clause(now, shown))
            if moved:
                return refused(whole, "'%s' speaks about %s after the call, which the function assigns; only its value "
                                               "before the call, old(%s), can be named" % (c, moved[0], moved[0]))
        spec = {k: {e: clause(c, shown) for e, c in v.items()} if isinstance(v, dict) else [clause(c, shown) for c in v] for k, v in spec.items()}
    before, universal.SOURCE[0] = universal.SOURCE[0], None         # the cut text stands alone
    try:
        res = universal.check(made["text"], lang, name, spec, max_paths, timeout_ms)
    finally:
        universal.SOURCE[0] = before
    res = written(res, shown)
    if made.get("provided") and res.get("status") in ("paths_proved", "partly_proved", "bounded_no_violation"):
        res["reason"] = "%s, provided that %s" % (res["reason"].rstrip("."), " and ".join(made["provided"]))
    res["cut_out"] = True
    if made["notes"] and res.get("status") != "unsupported":
        res["trusted"] = list(res.get("trusted") or []) + made["notes"]
    return res, None if shown else made["text"]
