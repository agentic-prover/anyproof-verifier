"""What a function does, one case per executed path: the condition under which the path is
taken and the result it returns, both written over the parameters.

The text is built from the recorded run alone, so it describes the code as it is. It is
not a contract: it says what the function does, not what it should do. It becomes one
only when a person approves it. A run that contains anything this module cannot write
exactly gives no case, and a function with such a run gets no cases at all: nothing here
is ever approximate.
"""

INFIX = {"add": "+", "sub": "-", "mul": "*", "fdiv": "//", "fmod": "%", "tdiv": "/", "trem": "%",
         "eq": "==", "ne": "!=", "lt": "<", "le": "<=", "gt": ">", "ge": ">="}
OPPOSITE = {"eq": "ne", "ne": "eq", "lt": "ge", "ge": "lt", "gt": "le", "le": "gt"}
BITS = {"and": "&", "or": "|", "xor": "^", "shl": "<<", "ashr": ">>", "lshr": ">>"}
LEVEL = {"or": 1, "and": 2, "not": 3, "eq": 4, "ne": 4, "lt": 4, "le": 4, "gt": 4, "ge": 4, "|": 5, "^": 6, "&": 7,
         "<<": 8, ">>": 8, "add": 9, "sub": 9, "mul": 10, "fdiv": 10, "fmod": 10, "tdiv": 10, "trem": 10, "neg": 11}


class Unwritable(Exception):
    pass


class Term:
    """Text with the binding strength of its outermost operator, and for a comparison its negation."""

    def __init__(self, text, level=20, negated=None):
        self.text, self.level, self.negated = text, level, negated

    def at(self, level):
        return self.text if self.level >= level else "(%s)" % self.text


def render(trace, params, python=False):
    """{"when": [conditions], "returns": text} for one recorded run, or None."""
    terms = {}

    def ref(r):
        if "t" in r:
            if r["t"] not in terms:
                raise Unwritable()
            return terms[r["t"]]
        if "in" in r:
            name = params[r["in"]]
            if "f" not in r:
                return Term(name)
            if r["f"] == "len":
                return Term("len(%s)" % name)
            if r["f"] == "arr":
                return Term(name)
            raise Unwritable()
        if "c" in r:
            v = r["c"]
            if isinstance(v, bool):
                return Term(("True" if v else "False") if python else ("true" if v else "false"))
            if isinstance(v, int):
                return Term(str(v), 20 if v >= 0 else LEVEL["neg"])
        raise Unwritable()

    def op(name, args):
        if name in INFIX:
            if name in ("fdiv", "fmod") and not python or name in ("tdiv", "trem") and python:
                raise Unwritable()
            a, b = ref(args[0]), ref(args[1])
            lv = LEVEL[name]
            text = "%s %s %s" % (a.at(lv), INFIX[name], b.at(lv + 1))
            neg = None
            if name in OPPOSITE:
                neg = "%s %s %s" % (a.at(lv), INFIX[OPPOSITE[name]], b.at(lv + 1))
            return Term(text, lv, neg)
        if name == "neg":
            return Term("-%s" % ref(args[0]).at(LEVEL["neg"]), LEVEL["neg"])
        if name in ("and", "or"):
            a, b = ref(args[0]), ref(args[1])
            word = name if python else {"and": "&&", "or": "||"}[name]
            return Term("%s %s %s" % (a.at(LEVEL[name]), word, b.at(LEVEL[name] + 1)), LEVEL[name])
        if name == "not":
            a = ref(args[0])
            if a.negated:
                return Term(a.negated, a.level, a.text)
            return Term(("not %s" if python else "!%s") % a.at(LEVEL["not"]), LEVEL["not"], a.text)
        if name == "sel":
            return Term("%s[%s]" % (ref(args[0]).at(20), ref(args[1]).text))
        if name == "bits":
            sym = BITS[args[2]]
            a, b = ref(args[0]), ref(args[1])
            return Term("%s %s %s" % (a.at(LEVEL[sym]), sym, b.at(LEVEL[sym] + 1)), LEVEL[sym])
        raise Unwritable()      # wrap, b2i, strings, floats, stores: not written here

    when = []
    try:
        for ev in trace.get("events", []):
            if ev[0] == "op":
                try:
                    terms[ev[1]] = op(ev[2], ev[3])
                except Unwritable:
                    pass                    # unwritable only matters if a condition or the result uses it
            elif ev[0] == "br":
                t = ref(ev[1])
                if ev[2]:
                    text = t.text
                else:
                    text = t.negated or (("not %s" if python else "!%s") % t.at(LEVEL["not"]))
                if text not in when:
                    when.append(text)
            elif ev[0] in ("chk", "know"):
                continue                    # holds on every input of a proved function: not a case split
            else:
                return None                 # a pinned value, a call, a loop head: no exact case text
        out = trace.get("outcome") or {}
        if "ret" not in out or "fail" in out:
            return None
        ret = out["ret"]
        if ret is None:
            result = "nothing"
        elif isinstance(ret, dict) and ("t" in ret or "in" in ret or "c" in ret):
            result = ref(ret).text
        else:
            return None
    except (Unwritable, KeyError, IndexError, TypeError):
        return None
    return {"when": when, "returns": result}


def collect(traces, params, python=False):
    """The cases of a function from the runs that covered it, or None if any run has none."""
    out = []
    for t in traces:
        c = render(t, params, python)
        if c is None:
            return None
        if c not in out:
            out.append(c)
    return out


def lines(cases, python=False):
    joiner = " and " if python else " && "
    return ["%s: returns %s" % ("when " + joiner.join(c["when"]) if c["when"] else "always", c["returns"])
            for c in cases]
