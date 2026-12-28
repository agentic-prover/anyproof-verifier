"""General verification-condition generation over AIR control-flow graphs.

The method is the standard one for unstructured programs (Barnett and Leino's
weakest-precondition treatment as used by Boogie): find the loop heads of a
reducible CFG, cut every loop at its head with an inductive invariant, havoc
what the loop modifies, and generate one obligation per assertion over the
remaining acyclic graph. Calls are replaced by the callee contract.

Nothing here is specific to a program shape. Obligations are discharged by an
SMT solver; a solver verdict is reported as a model-level result, never as a
kernel-checked proof. Counterexamples are replayed through the reference
interpreter before they are reported as confirmed.
"""
from dataclasses import dataclass, field, replace

import z3

from . import ir
from .ir import C, TRUE, FALSE
from .spec import show, subst, subterms

I = z3.IntSort()
SORTS = {"bool": z3.BoolSort(), "str": z3.StringSort()}


def sort_of(kind):
    return SORTS.get(kind, I)


def sval(text):
    """Z3 reads \\u{..} inside a literal as an escape: spell every backslash
    and every non-ASCII character as an escape so the value is exactly text."""
    return z3.StringVal("".join(c if c != "\\" and 32 <= ord(c) < 127 else "\\u{%x}" % ord(c) for c in text))


def decode(text):
    """A Python string from Z3's printed string value (\\u{..} escapes)."""
    import re
    return re.sub(r"\\u\{([0-9a-fA-F]+)\}", lambda m: chr(int(m.group(1), 16)), text)


class Inconclusive(Exception):
    pass


@dataclass
class Spec:
    requires: list = field(default_factory=list)      # [(text, expr)]
    ensures: list = field(default_factory=list)
    raises: dict = field(default_factory=dict)        # kind -> (text, expr)
    invariants: dict = field(default_factory=dict)    # line -> [(text, expr)]
    decreases: dict = field(default_factory=dict)     # line -> (text, expr)


class St:
    __slots__ = ("v", "el", "ln", "alloc")

    def __init__(self, v, el, ln, alloc):
        self.v, self.el, self.ln, self.alloc = v, el, ln, alloc

    def copy(self):
        return St(dict(self.v), dict(self.el), self.ln, self.alloc)


@dataclass
class Ob:
    kind: str
    reach: object
    cond: object
    info: dict


def succs(term):
    return [term[1]] if term[0] == "goto" else [term[2], term[3]] if term[0] == "br" else []


def effects(module):
    """Heap keys each function may write, and whether it may allocate."""
    W = {f: set() for f in module}
    A = {f: False for f in module}
    WILD = {f: False for f in module}      # may change any list, including lengths
    allkeys = set()
    for fn in module.values():
        allkeys |= set(fn.elems)
    calls = {f: set() for f in module}
    for f, fn in module.items():
        for stmts, _ in fn.blocks.values():
            for s in stmts:
                if s[0] == "store":
                    W[f].add(s[1])
                elif s[0] == "alloc":
                    A[f] = True
                    W[f] |= {s[2], "mh" + s[2][2:]} if s[2].startswith("mv:") else {s[2]}
                elif s[0] == "call":
                    calls[f].add(s[2])
                    if s[2] not in module:
                        WILD[f] = True
                elif (s[0] == "havoc" and s[2]) or s[0] == "setlen":
                    WILD[f] = True      # a changed dictionary size is not framed precisely across calls
    for f in module:
        if WILD[f]:
            W[f] |= allkeys
            A[f] = True
    changed = True
    while changed:
        changed = False
        for f in module:
            for g in calls[f]:
                if g in W and (not W[g] <= W[f] or (A[g] and not A[f]) or (WILD[g] and not WILD[f])):
                    W[f] |= W[g]
                    A[f] = A[f] or A[g]
                    WILD[f] = WILD[f] or WILD[g]
                    changed = True
    return W, A, calls, WILD


class Engine:
    def __init__(self, fn, module, specs, timeout_ms=4000):
        self.fn, self.mod, self.specs = fn, module, specs
        self.spec = specs.get(fn.name) or Spec()
        self.timeout = timeout_ms
        self.k = 0
        self.W, self.A, self.calls, self.WILD = effects(module)
        self.assumed = []
        self.map_keys = []      # key terms used on dictionaries: candidates when a model is made concrete
        self.keys = {}
        for g in module.values():
            self.keys.update(g.elems)
        self.cfg()
        self.make_entry()
        self.pre = self.entry
        self._bmc = None

    # ------------------------------------------------------------ bounded exploration
    def unroll(self, k):
        """A loop-free copy of the function following at most k back edges.
        It under-approximates the behaviours, so it can only find defects."""
        fn, blocks = self.fn, {}
        for j in range(k + 1):
            for b, (stmts, t) in fn.blocks.items():
                def tgt(s):
                    if (b, s) in self.back:
                        return "%s@%d" % (s, j + 1) if j < k else "$cut"
                    return "%s@%d" % (s, j)
                nt = ("goto", tgt(t[1])) if t[0] == "goto" else ("br", t[1], tgt(t[2]), tgt(t[3])) if t[0] == "br" else t
                blocks["%s@%d" % (b, j)] = [stmts, nt]
        blocks["$cut"] = [[], ("trap", "internal:cut", 0)]
        return replace(fn, blocks=blocks, entry=fn.entry + "@0", loop_lines={})

    @staticmethod
    def obkey(o):
        return (o.kind, o.info.get("trap"), o.info.get("line"), o.info.get("idx"), o.info.get("what"))

    def bmc(self, o, depth=5):
        """Search for a real violation of obligation o within a bounded number
        of loop iterations; every hit is replayed on the original function."""
        if not self.heads:
            return None
        if self._bmc is None:
            try:
                eng = Engine(self.unroll(depth), self.mod, self.specs, self.timeout)
                self._bmc = (eng, eng.run_pass({}))
            except (Inconclusive, z3.Z3Exception):
                self._bmc = (None, [])
        eng, obs = self._bmc
        for o2 in obs:
            if self.obkey(o2) != self.obkey(o):
                continue
            st, model = eng.check(o2.reach, o2.cond, 3000)
            if st != "cex":
                continue
            conc = eng.concrete(eng.small_model(o2.reach, o2.cond) or model)
            if conc is None:
                continue
            args, heap = conc
            try:
                violation = self.replay(args, ir.copy_heap(heap))
            except (ir.OutOfFuel, ir.Undecided):
                continue
            if violation:
                return dict(status="counterexample_confirmed", inputs=self.show_inputs(args, heap), concrete=(args, heap),
                            evidence="found by bounded exploration and replayed in the reference semantics", **violation)
        return None

    # ------------------------------------------------------------ CFG
    def cfg(self):
        fn = self.fn
        blocks = fn.blocks
        preds = {b: [] for b in blocks}
        for b, (_, t) in blocks.items():
            for s in succs(t):
                preds[s].append(b)
        dom = {b: set(blocks) for b in blocks}
        dom[fn.entry] = {fn.entry}
        changed = True
        while changed:
            changed = False
            for b in blocks:
                if b == fn.entry:
                    continue
                new = set(blocks)
                for p in preds[b]:
                    new &= dom[p]
                new = new | {b} if preds[b] else {b}
                if new != dom[b]:
                    dom[b] = new
                    changed = True
        self.back = {(u, h) for u, (_, t) in blocks.items() for h in succs(t) if h in dom[u]}
        indeg = {b: 0 for b in blocks}
        for b, (_, t) in blocks.items():
            for s in succs(t):
                if (b, s) not in self.back:
                    indeg[s] += 1
        order, work = [], [b for b in blocks if indeg[b] == 0]
        while work:
            b = work.pop()
            order.append(b)
            for s in succs(blocks[b][1]):
                if (b, s) not in self.back:
                    indeg[s] -= 1
                    if indeg[s] == 0:
                        work.append(s)
        if len(order) != len(blocks):
            raise Inconclusive("irreducible control flow")
        self.order = order
        self.heads = sorted({h for _, h in self.back}, key=order.index)
        self.body = {}
        for h in self.heads:
            body, work = {h}, [u for u, hh in self.back if hh == h]
            while work:
                b = work.pop()
                if b not in body:
                    body.add(b)
                    work.extend(preds[b])
            self.body[h] = body
        self.mods, self.wild = {}, {}
        # What unknown code may change: everything except facts and dictionaries it cannot reach.
        reachable = {k for k in self.keys if k != "$fix" and "@" not in k}
        for h in self.heads:
            vs, keys, alloc = set(), set(), False
            self.wild[h] = False
            for b in self.body[h]:
                for s in blocks[b][0]:
                    if s[0] == "assign":
                        vs.add(s[1])
                    elif s[0] == "store":
                        keys.add(s[1])
                    elif s[0] == "alloc":
                        vs.add(s[1])
                        keys |= {s[2], "mh" + s[2][2:]} if s[2].startswith("mv:") else {s[2]}
                        alloc = True
                    elif s[0] == "call":
                        if s[1]:
                            vs.add(s[1])
                        keys |= self.W.get(s[2], set())
                        alloc = alloc or self.A.get(s[2], False)
                        if s[2] not in self.mod or self.WILD.get(s[2]):
                            keys |= reachable
                            alloc = self.wild[h] = True
                    elif s[0] == "havoc":
                        if s[1]:
                            vs.add(s[1])
                        if s[2]:
                            keys |= reachable
                            alloc = self.wild[h] = True
                    elif s[0] == "setlen":
                        alloc = self.wild[h] = True
            self.mods[h] = (vs, keys, alloc)

    # ------------------------------------------------------------ symbols
    def fresh(self, name, ty=None, sort=None):
        self.k += 1
        nm = "%s!%d" % (name, self.k)
        if sort is not None:
            return z3.Const(nm, sort)
        return z3.Const(nm, sort_of(ty.kind if ty is not None else "int"))

    def elsort(self, key):
        if key.startswith(("mh:", "mv:")):
            _, k, v = key.split("@")[0].split(":")
            return z3.ArraySort(I, z3.ArraySort(sort_of(k), z3.BoolSort() if key[1] == "h" else sort_of(v)))
        return z3.ArraySort(I, z3.ArraySort(I, z3.BoolSort() if key == "bool" else I))

    def rng(self, x, ty):
        if ty.kind == "bv":
            return [x >= ty.lo, x <= ty.hi]
        return []

    def make_entry(self):
        fn = self.fn
        v = {}
        for name, ty in fn.vars.items():
            v[name] = z3.Const("in_" + name, sort_of(ty.kind))
        el = {key: z3.Const("heap_" + key, self.elsort(key)) for key in self.keys}
        ln = z3.Const("heap_len", z3.ArraySort(I, I))
        alloc = z3.Int("heap_next")
        self.entry = St(v, el, ln, alloc)
        facts = [alloc >= 1]
        if any(t.kind == "obj" for t in fn.vars.values()):
            r0 = z3.Int("r!len")
            facts.append(z3.ForAll([r0], ln[r0] >= 0))
        for name, ty in fn.vars.items():
            facts += self.rng(v[name], ty)
        refs = [(p, t) for p, t in fn.params if t.kind == "ref"]
        for p, t in refs:
            x = v[p]
            nullable = fn.lang in ("java", "c", "cpp")
            facts += [x >= (0 if nullable else 1), x < alloc, ln[x] >= 0]
            if fn.lang == "java":
                facts.append(ln[x] <= 2 ** 31 - 1)
            elif fn.lang != "python":
                facts.append(ln[x] <= 2 ** 63 - 1)
            if nullable:
                facts.append(z3.Implies(x == 0, ln[x] == 0))
        for i, (p, t) in enumerate(refs):
            for q, u in refs[i + 1:]:
                if t.elem.key != u.elem.key:
                    facts.append(z3.Or(v[p] != v[q], v[p] == 0))
                elif p in fn.exclusive or q in fn.exclusive:
                    facts.append(v[p] != v[q])
        self.assume = facts
        self.req = [self.tr(e, self.entry) for _, e in self.spec.requires]

    # ------------------------------------------------------------ translation
    def tr(self, e, st, bound=None, side=None):
        k = e[0]
        t = lambda x: self.tr(x, st, bound, side)
        if k == "const":
            if isinstance(e[1], str):
                return sval(e[1])
            return z3.BoolVal(e[1]) if isinstance(e[1], bool) else z3.IntVal(e[1])
        if k == "slen":
            return z3.Length(t(e[1]))
        if k == "sat":
            return z3.SubString(t(e[1]), t(e[2]), 1)
        if k == "ssub":
            return z3.SubString(t(e[1]), t(e[2]), t(e[3]))
        if k == "scat":
            return z3.Concat(t(e[1]), t(e[2]))
        if k == "sin":
            return z3.Contains(t(e[2]), t(e[1]))
        if k == "spre":
            return z3.PrefixOf(t(e[1]), t(e[2]))
        if k == "ssuf":
            return z3.SuffixOf(t(e[1]), t(e[2]))
        if k == "sidx":
            return z3.IndexOf(t(e[1]), t(e[2]), 0)
        if k in ("slt", "sle"):
            a, b = t(e[1]), t(e[2])
            return a < b if k == "slt" else a <= b
        if k == "var":
            if bound and e[1] in bound:
                return bound[e[1]]
            return st.v[e[1]]
        if k == "oldvar":
            return self.entry.v[e[1]]
        if k == "prevar":
            return self.pre.v[e[1]]
        if k in ("add", "sub", "mul"):
            a, b = t(e[1]), t(e[2])
            return a + b if k == "add" else a - b if k == "sub" else a * b
        if k == "neg":
            return -t(e[1])
        if k in ("fdiv", "fmod", "tdiv", "trem"):
            a, b = t(e[1]), t(e[2])
            if k == "fdiv":
                return z3.If(b > 0, a / b, (-a) / (-b))
            if k == "fmod":
                return z3.If(b > 0, a % b, -((-a) % (-b)))
            if k == "tdiv":
                return z3.If(a >= 0, z3.If(b > 0, a / b, -(a / (-b))), z3.If(b > 0, -((-a) / b), (-a) / (-b)))
            ab = z3.If(b >= 0, b, -b)
            return z3.If(a >= 0, a % ab, -((-a) % ab))
        if k == "wrap":
            a, m = t(e[3]), 1 << e[1]
            return ((a + m // 2) % m) - m // 2 if e[2] else a % m
        if k == "pow2":
            a = t(e[1])
            out = z3.IntVal(0)
            for i in range(127, -1, -1):
                out = z3.If(a == i, z3.IntVal(1 << i), out)
            return out
        if k == "bit":
            _, op, w, signed, a, b = e
            x, y = z3.Int2BV(t(a), w), z3.Int2BV(t(b), w)
            r = x & y if op == "and" else x | y if op == "or" else x ^ y
            return z3.BV2Int(r, is_signed=signed)
        if k in ("eq", "ne", "lt", "le", "gt", "ge"):
            a, b = t(e[1]), t(e[2])
            if z3.is_bool(a) != z3.is_bool(b) or (z3.is_bool(a) and k not in ("eq", "ne")):
                # false < true, as in the reference interpreter
                a = z3.If(a, 1, 0) if z3.is_bool(a) else a
                b = z3.If(b, 1, 0) if z3.is_bool(b) else b
            return (a == b if k == "eq" else a != b if k == "ne" else a < b if k == "lt" else
                    a <= b if k == "le" else a > b if k == "gt" else a >= b)
        if k == "and":
            return z3.And(t(e[1]), t(e[2]))
        if k == "or":
            return z3.Or(t(e[1]), t(e[2]))
        if k == "not":
            return z3.Not(t(e[1]))
        if k == "implies":
            return z3.Implies(t(e[1]), t(e[2]))
        if k == "ite":
            return z3.If(t(e[1]), t(e[2]), t(e[3]))
        if k in ("load", "oldload"):
            h = st if k == "load" else self.entry
            if e[1] not in h.el:
                raise Inconclusive("heap of %s elements is not modelled here" % e[1])
            ref, idx = t(e[2]), t(e[3])
            val = h.el[e[1]][ref][idx]
            ty = self.keys[e[1]]
            if e[1].startswith(("mh:", "mv:")):
                if len(self.map_keys) < 400:
                    self.map_keys.append(idx)
                if side is not None and not bound and e[1][1] == "h":
                    side.append(z3.Implies(val, h.ln[ref] >= 1))     # a dictionary with a key is not empty
            if side is not None and not bound and ty.kind == "bv":
                side += [val >= ty.lo, val <= ty.hi]
            return val
        if k in ("len", "oldlen"):
            return (st if k == "len" else self.entry).ln[t(e[1])]
        if k in ("forall", "exists"):
            x = self.fresh("q_" + e[1])
            inner = dict(bound or {})
            inner[e[1]] = x
            lo, hi = t(e[2]), t(e[3])
            body = self.tr(e[4], st, inner, None)
            if k == "forall":
                return z3.ForAll([x], z3.Implies(z3.And(lo <= x, x < hi), body))
            return z3.Exists([x], z3.And(lo <= x, x < hi, body))
        raise ValueError("cannot translate " + str(k))

    def in_type(self, e, ty):
        """True when expression e is syntactically within fixed-width type ty."""
        k = e[0]
        if k == "const":
            return isinstance(e[1], bool) or ty.lo <= e[1] <= ty.hi
        if k == "wrap":
            return ir.bv(e[1], e[2]).lo >= ty.lo and ir.bv(e[1], e[2]).hi <= ty.hi
        if k == "var":
            t = self.fn.vars.get(e[1])
            return t is not None and t.kind == "bv" and t.lo >= ty.lo and t.hi <= ty.hi
        if k == "load":
            t = self.keys[e[1]]
            return t.kind == "bv" and t.lo >= ty.lo and t.hi <= ty.hi
        if k == "ite":
            return self.in_type(e[2], ty) and self.in_type(e[3], ty)
        if k == "bit":
            return ir.bv(e[2], e[3]) == ty
        return False

    # ------------------------------------------------------------ one pass
    def ob(self, kind, reach, cond, **info):
        self.obs.append(Ob(kind, reach, cond, info))

    def merge(self, ins):
        if len(ins) == 1:
            return ins[0][1].copy(), ins[0][0]
        first = ins[0][1]
        new = first.copy()
        eqs = [[] for _ in ins]

        def join(vals, name, sort):
            if all(x.eq(vals[0]) for x in vals[1:]):
                return vals[0]
            nx = self.fresh("phi_" + name, sort=sort)
            for i, x in enumerate(vals):
                eqs[i].append(nx == x)
            return nx

        for name in first.v:
            new.v[name] = join([s.v[name] for _, s in ins], name, first.v[name].sort())
        for key in first.el:
            new.el[key] = join([s.el[key] for _, s in ins], "heap_" + key, first.el[key].sort())
        new.ln = join([s.ln for _, s in ins], "len", first.ln.sort())
        new.alloc = join([s.alloc for _, s in ins], "next", I)
        return new, z3.Or(*[z3.And(r, *eq) for (r, _), eq in zip(ins, eqs)])

    def run_pass(self, invs, ranks=None):
        """Symbolically execute the cut graph. Returns the obligations."""
        fn, ranks = self.fn, ranks or {}
        self.obs, self.ret_reach = [], []
        ins = {b: [] for b in fn.blocks}
        headst, rank0 = {}, {}
        reach0 = z3.And(*(self.assume + self.req))

        def edge(u, t, reach, st):
            if (u, t) in self.back:
                self.pre = headst[t]
                for idx, inv in invs.get(t, []):
                    self.ob("inv-preserved", reach, self.tr(inv, st), head=t, idx=idx)
                if t in ranks:
                    r = self.tr(ranks[t], st)
                    self.ob("rank", reach, z3.And(r < rank0[t], rank0[t] >= 0), head=t)
            else:
                ins[t].append((reach, st))

        for b in self.order:
            if b == fn.entry:
                st, reach = self.entry.copy(), reach0
            elif not ins[b]:
                continue
            else:
                st, reach = self.merge(ins[b])
            if b in self.body:
                pre = st.copy()
                self.pre = pre
                for idx, inv in invs.get(b, []):
                    self.ob("inv-entry", reach, self.tr(inv, st), head=b, idx=idx)
                vs, keys, alloc = self.mods[b]
                facts = []
                for x in sorted(vs):
                    st.v[x] = self.fresh("loop_" + x, fn.vars[x])
                    facts += self.rng(st.v[x], fn.vars[x])
                for key in sorted(keys):
                    st.el[key] = self.fresh("loop_heap_" + key, sort=self.elsort(key))
                if self.wild[b]:
                    facts += self.wild_heap(st, lens_only=True)
                elif alloc:
                    na, nl = self.fresh("loop_next"), self.fresh("loop_len", sort=pre.ln.sort())
                    r = self.fresh("r")
                    facts += [na >= pre.alloc, z3.ForAll([r], z3.Implies(r < pre.alloc, nl[r] == pre.ln[r]))]
                    st.alloc, st.ln = na, nl
                for idx, inv in invs.get(b, []):
                    facts.append(self.tr(inv, st))
                reach = z3.And(reach, *facts)
                headst[b] = pre
                if b in ranks:
                    rank0[b] = self.tr(ranks[b], st)
            stmts, term = fn.blocks[b]
            for s in stmts:
                side = []
                k = s[0]
                if k == "assign":
                    val = self.tr(s[2], st, side=side)
                    ty = fn.vars[s[1]]
                    if ty.kind == "bv" and not self.in_type(s[2], ty):
                        self.ob("internal", z3.And(reach, *side), z3.And(val >= ty.lo, val <= ty.hi), what=s[1])
                    st.v[s[1]] = val
                elif k == "store":
                    r, i, val = (self.tr(x, st, side=side) for x in s[2:5])
                    ty = self.keys[s[1]]
                    if ty.kind == "bv" and not self.in_type(s[4], ty):
                        self.ob("internal", z3.And(reach, *side), z3.And(val >= ty.lo, val <= ty.hi), what="store")
                    st.el[s[1]] = z3.Store(st.el[s[1]], r, z3.Store(st.el[s[1]][r], i, val))
                    if s[1].startswith("mv:") and len(self.map_keys) < 400:
                        self.map_keys.append(i)
                elif k == "setlen":
                    st.ln = z3.Store(st.ln, self.tr(s[1], st, side=side), self.tr(s[2], st, side=side))
                elif k == "alloc" and s[2].startswith("mv:"):
                    r, has = st.alloc, "mh" + s[2][2:]
                    ksort = st.el[has].sort().range().domain()
                    st.el[has] = z3.Store(st.el[has], r, z3.K(ksort, z3.BoolVal(False)))
                    st.ln = z3.Store(st.ln, r, z3.IntVal(0))
                    st.alloc = r + 1
                    st.v[s[1]] = r
                elif k == "alloc":
                    n = self.tr(s[3], st, side=side)
                    r = st.alloc
                    zero = z3.BoolVal(False) if s[2] == "bool" else z3.IntVal(0)
                    st.el[s[2]] = z3.Store(st.el[s[2]], r, z3.K(I, zero))
                    st.ln = z3.Store(st.ln, r, n)
                    st.alloc = r + 1
                    st.v[s[1]] = r
                elif k == "call":
                    reach = self.call(s, st, reach, side)
                    side = []
                elif k == "havoc":
                    facts = []
                    if s[1]:
                        ty = fn.vars[s[1]]
                        x = self.fresh("any_" + s[1].strip("$"), ty)
                        facts += self.rng(x, ty)
                        st.v[s[1]] = x
                    if s[2]:
                        facts += self.wild_heap(st)
                    if facts:
                        reach = z3.And(reach, *facts)
                elif k == "assume":
                    reach = z3.And(reach, self.tr(s[1], st, side=side))
                if side:
                    reach = z3.And(reach, *side)
            side = []
            k = term[0]
            if k == "goto":
                edge(b, term[1], reach, st)
            elif k == "br":
                c = self.tr(term[1], st, side=side)
                reach = z3.And(reach, *side) if side else reach
                edge(b, term[2], z3.And(reach, c), st)
                edge(b, term[3], z3.And(reach, z3.Not(c)), st)
            elif k == "ret":
                est = St(dict(self.entry.v), st.el, st.ln, st.alloc)
                if term[1] is not None:
                    est.v["$result"] = self.tr(term[1], st, side=side)
                    reach = z3.And(reach, *side) if side else reach
                    if fn.ret.kind == "bv" and not self.in_type(term[1], fn.ret):
                        self.ob("internal", reach, z3.And(est.v["$result"] >= fn.ret.lo, est.v["$result"] <= fn.ret.hi), what="result")
                self.ret_reach.append(reach)
                for idx, (_, ens) in enumerate(self.spec.ensures):
                    self.ob("ensures", reach, self.tr(ens, est), idx=idx)
            elif k == "trap":
                allowed = z3.BoolVal(False)
                decl = self.declared(self.spec, term[1])
                if decl is not None:
                    allowed = self.tr(decl[1], self.entry)
                self.ob("internal" if term[1].startswith("internal:") else "trap", reach, allowed,
                        trap=term[1], line=term[2], what=term[1])
        return self.obs

    @staticmethod
    def declared(spec, kind):
        for key, val in spec.raises.items():
            if key == kind or kind.split(":", 1)[-1] == key:
                return val
        return None

    def wild_heap(self, st, lens_only=False):
        """Forget every list: contents, lengths and how many exist. Used after an
        operation whose effect is unknown. Sequence lengths stay non-negative."""
        if not lens_only:
            for key in list(st.el):
                if key == "$fix" or "@" in key:
                    continue        # parameters the function only tests (lower.FIX); dictionaries nothing else can reach
                st.el[key] = self.fresh("any_heap_" + key, sort=self.elsort(key))
        na, nl = self.fresh("any_next"), self.fresh("any_len", sort=st.ln.sort())
        r = self.fresh("r")
        facts = [na >= st.alloc, z3.ForAll([r], nl[r] >= 0)]
        st.alloc, st.ln = na, nl
        return facts

    def call(self, s, st, reach, side):
        _, dst, name, args, line = s
        callee, spec = self.mod.get(name), self.specs.get(name)
        vals = [self.tr(a, st, side=side) for a in args]
        reach = z3.And(reach, *side) if side else reach
        if callee is None:
            # The callee could not be modelled at all: any effect, any result.
            self.assumed.append((line, "call to %s returns normally; it is not analysed" % name))
            facts = self.wild_heap(st)
            if dst:
                ty = self.fn.vars[dst]
                if ty.kind == "ref":
                    raise Inconclusive("callee %s returns a sequence and is not analysed" % name)
                res = self.fresh("ret_" + name, ty)
                facts += self.rng(res, ty)
                st.v[dst] = res
            return z3.And(reach, *facts)
        if spec is None:
            # No contract: assume only that it returns. Its effects are bounded by
            # what its body can write, computed over the whole call graph.
            self.assumed.append((line, "call to %s returns normally; it has no contract" % name))
            spec = Spec()
        cv = {p: v for (p, _), v in zip(callee.params, vals)}
        pre = St(dict(cv), dict(st.el), st.ln, st.alloc)
        saved_entry = self.entry
        self.entry = pre
        try:
            for text, req in spec.requires:
                self.ob("call-pre", reach, self.tr(req, pre), line=line, what="%s requires %s" % (name, text))
            for key, (text, cond) in spec.raises.items():
                self.ob("call-pre", reach, z3.Not(self.tr(cond, pre)), line=line,
                        what="%s raises %s when %s" % (name, key, text))
            facts = []
            argrefs = [v for (p, t), v in zip(callee.params, vals) if t.kind == "ref"]
            for key in sorted(self.W.get(name, ())):
                if key not in st.el:
                    continue
                new = self.fresh("call_heap_" + key, sort=self.elsort(key))
                r = self.fresh("r")
                untouched = z3.And(r < st.alloc, *[r != a for a in argrefs])
                facts.append(z3.ForAll([r], z3.Implies(untouched, new[r] == st.el[key][r])))
                st.el[key] = new
            if self.WILD.get(name):
                facts += self.wild_heap(st)
            elif self.A.get(name):
                na, nl = self.fresh("call_next"), self.fresh("call_len", sort=st.ln.sort())
                r = self.fresh("r")
                facts += [na >= st.alloc, z3.ForAll([r], z3.Implies(r < st.alloc, nl[r] == st.ln[r]))]
                st.alloc, st.ln = na, nl
            post = St(dict(cv), st.el, st.ln, st.alloc)
            if dst:
                res = self.fresh("ret_" + name, callee.ret)
                facts += self.rng(res, callee.ret)
                if callee.ret.kind == "ref":
                    facts += [res >= (0 if callee.lang == "java" else 1), res < st.alloc, st.ln[res] >= 0]
                post.v["$result"] = res
                st.v[dst] = res
            for _, ens in spec.ensures:
                facts.append(self.tr(ens, post))
        finally:
            self.entry = saved_entry
        return z3.And(reach, *facts) if facts else reach

    # ------------------------------------------------------------ solving
    def check(self, reach, cond, timeout=None):
        s = z3.Solver()
        s.set("timeout", timeout or self.timeout)
        s.add(reach, z3.Not(cond))
        r = s.check()
        if r == z3.unsat:
            return "proved", None
        if r == z3.sat:
            return "cex", s.model()
        return "unknown", None

    def small_model(self, reach, cond):
        """Prefer a counterexample with short sequences and small numbers."""
        fn = self.fn
        strs = any(t.kind == "str" for _, t in fn.params)
        for bound, plain in ([(4, True)] if strs else []) + [(4, False), (64, False)]:
            s = z3.Solver()
            s.set("timeout", 1500)
            s.add(reach, z3.Not(cond))
            for p, t in fn.params:
                x = self.entry.v[p]
                if plain and t.kind == "str":
                    s.add(z3.InRe(x, z3.Star(z3.Range(" ", "~"))))
                if t.kind == "ref":
                    s.add(self.entry.ln[x] <= bound, x <= 8)
                elif t.kind in ("int", "bv"):
                    s.add(x >= -bound * 4, x <= bound * 4)
                elif t.kind == "str":
                    s.add(z3.Length(x) <= bound)
            if s.check() == z3.sat:
                return s.model()
        return None

    def concrete(self, model):
        """Concrete arguments and heap from a model, or None when too large."""
        fn = self.fn
        heap = ir.new_heap()
        args = []
        for p, t in fn.params:
            x = model.eval(self.entry.v[p], model_completion=True)
            if t.kind == "bool":
                args.append(z3.is_true(x))
                continue
            if t.kind == "str":
                text = decode(x.as_string())
                if len(text) > 256:
                    return None
                args.append(text)
                continue
            x = x.as_long()
            args.append(x)
            if ir.is_map(t) and x > 0 and x not in heap["len"]:
                cells = self.concrete_map(model, t.elem, x)
                if cells is None:
                    return None
                heap["len"][x], heap["el"][x] = len(cells), cells
                heap["next"] = max(heap["next"], x + 1)
            elif t.kind == "ref" and x > 0 and x not in heap["len"]:
                n = model.eval(self.entry.ln[x], model_completion=True).as_long()
                if n > 256:
                    return None
                arr = self.entry.el[t.elem.key][x]
                cells = []
                for i in range(n):
                    c = model.eval(arr[i], model_completion=True)
                    cells.append(z3.is_true(c) if t.elem.kind == "bool" else c.as_long())
                heap["len"][x], heap["el"][x] = n, cells
                heap["next"] = max(heap["next"], x + 1)
        return args, heap

    def value(self, model, term, ty):
        x = model.eval(term, model_completion=True)
        return z3.is_true(x) if ty.kind == "bool" else decode(x.as_string()) if ty.kind == "str" else x.as_long()

    def concrete_map(self, model, m, x):
        """A dictionary for object x: the keys the program touches that the model
        says are present, padded with unused keys up to the model's size. The
        result is only ever used after it has been replayed."""
        has, val = ir.map_keys(m)
        kt, vt = m.parts
        cells = {}
        for term in self.map_keys:
            if term.sort() != sort_of(kt.kind) or len(cells) > 64:
                continue
            try:
                key = self.value(model, term, kt)
            except Exception:
                continue        # a term over bound or later-state symbols
            lit = sval(key) if kt.kind == "str" else z3.IntVal(key)
            if key not in cells and z3.is_true(model.eval(self.entry.el[has][x][lit], model_completion=True)):
                cells[key] = self.value(model, self.entry.el[val][x][lit], vt)
        n = model.eval(self.entry.ln[x], model_completion=True).as_long()
        if n > 64 or (n == 0 and cells):
            return None
        i = 0
        while len(cells) < n:
            key = "key%d" % i if kt.kind == "str" else 1000003 + i
            i += 1
            lit = sval(key) if kt.kind == "str" else z3.IntVal(key)
            if key not in cells:
                cells[key] = self.value(model, self.entry.el[val][x][lit], vt)
        return cells

    def meets(self, args, heap):
        """Do concrete inputs satisfy every requirement, by direct evaluation?"""
        if any(t.kind == "obj" for _, t in self.fn.params):
            return False
        env = {p: a for (p, _), a in zip(self.fn.params, args)}
        env.update({"$old:" + p: a for (p, _), a in zip(self.fn.params, args)})
        try:
            return all(ir.ev(req, env, heap, heap) for _, req in self.spec.requires)
        except Exception:
            return False

    def replay(self, args, heap):
        """Run the reference semantics. Returns a violation description or None;
        raises ir.OutOfFuel / ir.Undecided when the run cannot be judged."""
        fn = self.fn
        old = ir.copy_heap(heap)
        env = {p: a for (p, _), a in zip(fn.params, args)}
        env.update({"$old:" + p: a for (p, _), a in zip(fn.params, args)})
        for _, req in self.spec.requires:
            if not ir.ev(req, env, heap, old):
                return None
        def on_call(callee, cargs, h, line):
            spec = self.specs.get(callee)
            if spec is None or callee not in self.mod:
                return
            cenv = {p: a for (p, _), a in zip(self.mod[callee].params, cargs)}
            cenv.update({"$old:" + p: a for (p, _), a in zip(self.mod[callee].params, cargs)})
            for text, req in spec.requires:
                if not ir.ev(req, cenv, h, h):
                    raise ir.Trap("contract:%s requires %s" % (callee, text), line)

        try:
            res = ir.run(self.mod, fn.name, list(args), heap, on_call=on_call)
        except ir.Trap as t:
            decl = self.declared(self.spec, t.kind)
            if decl is not None and ir.ev(decl[1], env, old, old):
                return None
            return {"outcome": t.kind, "line": t.line}
        env["$result"] = res
        for text, ens in self.spec.ensures:
            if not ir.ev(ens, env, heap, old):
                return {"outcome": "returns %s" % (res,), "violates": text}
        return None

    # ------------------------------------------------------------ invariants
    def candidates(self, h):
        fn = self.fn
        vs, keys, _ = self.mods[h]

        def eligible(v):
            return not v.startswith("$") or v.startswith(("$it", "$hi", "$seq"))

        ints = sorted(v for v, t in fn.vars.items() if t.kind in ("int", "bv") and eligible(v))
        refs = sorted(v for v, t in fn.vars.items() if t.kind == "ref" and eligible(v) and v not in vs)
        mints = [v for v in ints if v in vs]
        out = [e for _, e in self.spec.invariants.get(fn.loop_lines.get(h), [])]
        user = len(out)
        # Candidates derived from the postcondition by generalising its bounds.
        rets = {t[1][1] for _, t in fn.blocks.values() if t[0] == "ret" and t[1] is not None and t[1][0] == "var"}
        params = {p for p, _ in fn.params}

        def conj(e):
            if e[0] in ("and", "or"):
                return conj(e[1]) + conj(e[2])
            if e[0] == "implies":
                return [e] + conj(e[2])
            return [e]

        def rebound(e, x):
            """Variants of a quantified clause with one bound moved to x."""
            X = ("var", x)
            if e[0] not in ("forall", "exists"):
                return []
            return [(e[0], e[1], e[2], X, e[4]), (e[0], e[1], e[2], ("add", X, C(1)), e[4]),
                    (e[0], e[1], X, e[3], e[4]), (e[0], e[1], ("add", X, C(1)), e[3], e[4])]

        for _, ens in self.spec.ensures:
            for part in conj(ens):
                bases = [part] + [subst(part, {("var", "$result"): ("var", y)}) for y in sorted(rets)]
                bases = [b for b in bases if ("var", "$result") not in set(subterms(b))]
                for base in bases:
                    out.append(base)
                    ns = {t for t in subterms(base)
                          if (t[0] == "var" and t[1] in params and t[1] not in vs and fn.vars[t[1]].kind in ("int", "bv"))
                          or t[0] in ("len", "oldlen")}
                    for x in mints:
                        out += rebound(base, x)
                        for n in sorted(ns, key=str):
                            out.append(subst(base, {n: ("var", x)}))
        # Frame conditions for sequences the loop may write.
        K = ("var", "$k")
        for r in refs:
            key = fn.vars[r].elem.key
            if key not in keys:
                continue
            R = ("var", r)
            same = ("eq", ("load", key, R, K), ("oldload", key, R, K))
            out.append(("forall", "$k", C(0), ("len", R), same))
            for x in mints:
                out.append(("forall", "$k", ("var", x), ("len", R), same))
                out.append(("forall", "$k", C(0), ("var", x), same))
                for y in mints:
                    if x != y:
                        out.append(("forall", "$k", ("var", x), ("add", ("var", y), C(1)), same))
        # Order relations between modified integers and everything in scope.
        terms = [("var", v) for v in ints] + [C(0), C(-1)] + [("len", ("var", r)) for r in refs]
        # A key that is present stays present: nothing modelled removes a key.
        for b in sorted(fn.blocks):
            t = fn.blocks[b][1]
            if t[0] == "br" and t[1][0] == "load" and t[1][1].startswith("mh:") and t[1][1] in keys and t[1][2][0] == "var" \
                    and t[1][2][1] not in vs and (t[1][3][0] == "const" or (t[1][3][0] == "var" and t[1][3][1] not in vs)):
                out.append(t[1])
        for x in mints:
            X = ("var", x)
            out += [("le", ("prevar", x), X), ("le", X, ("prevar", x))]
            for t in terms:
                if t != X:
                    out += [("le", X, t), ("le", t, X)]
        for b in sorted(v for v in vs if fn.vars[v].kind == "bool" and (eligible(v) or v.startswith("$def_"))):
            out += [("var", b), ("not", ("var", b))]
        # Conserved sums and differences of pairs of modified integers.
        for i, x in enumerate(mints[:6]):
            for y in mints[i + 1:6]:
                X, Y, PX, PY = ("var", x), ("var", y), ("prevar", x), ("prevar", y)
                out += [("eq", ("add", X, Y), ("add", PX, PY)), ("eq", ("sub", X, Y), ("sub", PX, PY))]
        seen, uniq = set(), []
        for e in out:
            if e not in seen:
                seen.add(e)
                uniq.append(e)
        return uniq[:320], user

    def houdini(self):
        """Greatest inductive subset of the candidate invariants (Flanagan and
        Leino's Houdini). Sound for any candidate source: a candidate survives
        only if it holds on entry and is preserved assuming all survivors."""
        cands, alive, user = {}, {}, {}
        for h in self.heads:
            cands[h], user[h] = self.candidates(h)
            alive[h] = set(range(len(cands[h])))
        dropped_user = []
        while True:
            invs = {h: [(i, cands[h][i]) for i in sorted(alive[h])] for h in self.heads}
            try:
                obs = [o for o in self.run_pass(invs) if o.kind in ("inv-entry", "inv-preserved")]
            except z3.Z3Exception:
                obs, bad = [], [(h, i) for h in self.heads for i in alive[h]]
            else:
                bad = []
                groups = {}
                for o in obs:
                    groups.setdefault(o.reach.get_id(), (o.reach, []))[1].append(o)
                for reach, group in groups.values():
                    s = z3.Solver()
                    s.set("timeout", 1200)
                    s.add(reach)
                    if s.check() == z3.unsat:
                        continue
                    for o in group:
                        s.push()
                        s.add(z3.Not(o.cond))
                        if s.check() != z3.unsat:
                            bad.append((o.info["head"], o.info["idx"]))
                        s.pop()
            if not bad:
                break
            for h, i in set(bad):
                if i in alive[h]:
                    alive[h].discard(i)
                    if i < user[h]:
                        dropped_user.append((self.fn.loop_lines.get(h), show(cands[h][i])))
        return {h: [(i, cands[h][i]) for i in sorted(alive[h])] for h in self.heads}, dropped_user

    def rank_candidates(self, h):
        out = []
        dec = self.spec.decreases.get(self.fn.loop_lines.get(h))
        if dec:
            out.append(dec[1])

        def atoms(e):
            if e[0] in ("and", "or"):
                atoms(e[1])
                atoms(e[2])
            elif e[0] == "not":
                atoms(e[1])
            elif e[0] in ("lt", "le", "gt", "ge", "ne"):
                a, b = e[1], e[2]
                out.extend([("sub", b, a), ("sub", a, b), ("add", ("sub", b, a), C(1)), ("add", ("sub", a, b), C(1))])

        for b in sorted(self.body[h]):
            t = self.fn.blocks[b][1]
            if t[0] == "br":
                atoms(t[1])
        return out

    # ------------------------------------------------------------ driver
    def verify(self):
        fn = self.fn
        report = {"properties": [], "notes": [], "invariants": {}}
        s = z3.Solver()
        s.set("timeout", self.timeout)
        s.add(*(self.assume + self.req))
        pre = s.check()
        if pre == z3.unsat:
            report["vacuous"] = "no input satisfies the requirements"
            return report
        invs, dropped = self.houdini() if self.heads else ({}, [])
        for line, text in dropped:
            report["notes"].append("supplied invariant at line %s is not inductive and was not used: %s" % (line, text))
        for h in self.heads:
            report["invariants"][str(fn.loop_lines.get(h, "?"))] = [show(e) for _, e in invs.get(h, [])]
        obs = [o for o in self.run_pass(invs) if not o.kind.startswith("inv-")]
        internal = [o for o in obs if o.kind == "internal"]
        if internal:
            st, _ = self.check(z3.BoolVal(True), z3.Not(z3.Or(*[z3.And(o.reach, z3.Not(o.cond)) for o in internal])))
            if st != "proved":
                bad = [o.info.get("what") for o in internal if self.check(o.reach, o.cond)[0] != "proved"]
                raise Inconclusive("internal consistency check of the translation did not pass for: %s" % ", ".join(map(str, bad)))
        results = {}
        for o in obs:
            if o.kind == "internal":
                continue
            st, model = self.check(o.reach, o.cond)
            entry = {"status": "model_proved"}
            if st == "unknown":
                entry = self.bmc(o) or {"status": "inconclusive", "reason": "the solver did not decide this obligation in time"}
            elif st == "cex":
                entry = self.judge(o, model)
            results[id(o)] = entry
        # Safety: every abnormal outcome and callee requirement.
        sites = [o for o in obs if o.kind in ("trap", "call-pre")]
        by_kind = {}
        failures = []
        for o in sites:
            r = results[id(o)]
            label = o.info.get("trap") or "call-precondition"
            by_kind.setdefault(label, {}).setdefault(r["status"], 0)
            by_kind[label][r["status"]] += 1
            if r["status"] != "model_proved":
                failures.append(dict(r, what=o.info.get("what"), line=o.info.get("line")))
        report["properties"].append({"id": "safety", "kind": "safety",
                                     "claim": "no undeclared exception, panic, undefined behaviour or violated callee requirement",
                                     "status": worst([results[id(o)]["status"] for o in sites]),
                                     "sites": by_kind, "failures": failures})
        reach_ret = None
        if self.spec.ensures:
            s = z3.Solver()
            s.set("timeout", self.timeout)
            s.add(z3.Or(*self.ret_reach) if self.ret_reach else z3.BoolVal(False))
            reach_ret = s.check()
        for idx, (text, _) in enumerate(self.spec.ensures):
            mine = [results[id(o)] for o in obs if o.kind == "ensures" and o.info["idx"] == idx]
            status = worst([r["status"] for r in mine])
            prop = {"id": "ensures-%d" % (idx + 1), "kind": "ensures", "claim": text, "status": status}
            if reach_ret == z3.unsat:
                prop["status"] = "vacuous"
                prop["reason"] = "no input satisfying the requirements returns normally"
            for r in mine:
                if r["status"] != "model_proved":
                    prop.update({k: v for k, v in r.items() if k != "status"})
                    break
            report["properties"].append(prop)
        report["properties"].append(self.termination(invs))
        return report

    def judge(self, o, model):
        """Classify a solver model for a failed obligation by replaying it."""
        m = self.small_model(o.reach, o.cond) or model
        conc = self.concrete(m)
        if conc is None:
            return {"status": "potential_counterexample", "reason": "the solver's example is too large to replay"}
        args, heap = conc
        shown = self.show_inputs(args, heap)
        try:
            violation = self.replay(args, ir.copy_heap(heap))
        except (ir.OutOfFuel, ir.Undecided) as exc:
            out = {"status": "potential_counterexample", "inputs": shown,
                   "reason": "the example could not be replayed to completion (%s)" % (type(exc).__name__)}
            if o.kind == "trap" and isinstance(exc, ir.Undecided) and self.meets(args, heap):
                # The inputs are concrete and accepted: the caller may try them on the real interpreter.
                out.update(concrete=(args, heap), expect=o.info.get("trap"))
            return out
        if violation is None:
            return self.bmc(o) or {"status": "inconclusive",
                    "reason": "not proved, and the solver's example does not fail when executed: "
                              "a loop invariant or callee contract is too weak"}
        return dict(status="counterexample_confirmed", inputs=shown, concrete=(args, heap),
                    evidence="replayed in the reference semantics", **violation)

    def show_inputs(self, args, heap):
        out = {}
        for (p, t), a in zip(self.fn.params, args):
            if ir.is_map(t):
                out[p] = repr(heap["el"].get(a, {}))
            elif t.kind == "ref":
                out[p] = None if a == 0 else list(heap["el"].get(a, []))
            elif t.kind == "obj":
                out[p] = "<any value>"
            else:
                out[p] = a
        aliases = {}
        for (p, t), a in zip(self.fn.params, args):
            if t.kind == "ref" and a:
                aliases.setdefault(a, []).append(p)
        same = [ps for ps in aliases.values() if len(ps) > 1]
        if same:
            out["$aliases"] = same
        return out

    def termination(self, invs):
        prop = {"id": "termination", "kind": "termination", "claim": "every call returns or fails; no infinite loop"}
        callees = sorted(self.calls.get(self.fn.name, ()))
        if any(s[0] == "havoc" for stmts, _ in self.fn.blocks.values() for s in stmts):
            prop.update(status="unchecked", reason="depends on operations that are not modelled")
            return prop
        if callees:
            prop.update(status="unchecked", reason="depends on termination of %s, which is not tracked yet" % ", ".join(callees))
            return prop
        found = {}
        for h in self.heads:
            for cand in self.rank_candidates(h):
                try:
                    obs = [o for o in self.run_pass(invs, {h: cand}) if o.kind == "rank"]
                except z3.Z3Exception:
                    continue
                if obs and all(self.check(o.reach, o.cond, 1500)[0] == "proved" for o in obs):
                    found[h] = show(cand)
                    break
            else:
                prop.update(status="inconclusive",
                            reason="no decreasing measure found for the loop at line %s" % self.fn.loop_lines.get(h, "?"))
                return prop
        prop.update(status="model_proved", measures={str(self.fn.loop_lines.get(h, "?")): m for h, m in found.items()})
        return prop


ORDER = ["counterexample_confirmed", "potential_counterexample", "inconclusive", "vacuous", "unchecked", "model_proved"]


def worst(statuses):
    return min(statuses, key=ORDER.index) if statuses else "model_proved"
