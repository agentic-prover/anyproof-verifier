"""Hypothesis on functions where they live: the module is imported from its own project and its real functions are run.

    python -I py_place.py JOB.json          one line "MARK {json}" per function, on a descriptor of its own

A job: {paths, module, file, functions: [{name, line, spec}], tester, seconds, examples, given: recipes or null}.

Arguments are made from RECIPES, plain JSON trees that say how a value is built ("the class C of module m, called with
these arguments"). Hypothesis generates and shrinks recipes; the same recipe builds the same argument again, once for the
call, once for its value on entry, and once more in a new process when a failure is confirmed.

A wall (`wall`) stands around the import and around every call: Python announces what it is about to do with files,
processes and connections, and everything but reading the code of modules is stopped. A call that meets the wall is no
test, whatever the function makes of the exception. This keeps an accident from happening; it is no jail for hostile code.
"""
import ast
import asyncio
import collections
import collections.abc
import contextlib
import dataclasses
import dis
import enum
import importlib
import importlib.util
import inspect
import io
import json
import os
import re
import signal
import sys
import time
import types
import typing

MARK = "ANYPROOF-PLACE "
OUTSIDE, WALL, ROOTS = [], [False], []
READS = (".py", ".pyc", ".so", ".pyd", ".dylib", ".pth", ".pyi", ".json", ".txt", ".toml", ".cfg", ".tab", ".typed", "METADATA", ".dat", ".zip")
STOPPED = ("os.remove", "os.rename", "os.rmdir", "os.mkdir", "os.link", "os.symlink", "os.truncate", "os.chmod", "os.chown", "os.chflags",
           "os.lchown", "os.utime", "os.setxattr", "os.removexattr", "os.kill", "os.killpg", "os.fork", "os.forkpty", "os.system", "os.exec",
           "os.posix_spawn", "os.spawn", "os.startfile", "subprocess.Popen", "pty.spawn", "shutil.", "socket.connect", "socket.bind",
           "socket.sendto", "socket.sendmsg", "socket.getaddrinfo", "socket.gethostby", "socket.getnameinfo", "tempfile.", "webbrowser.open",
           "ftplib.", "smtplib.", "imaplib.", "poplib.", "telnetlib.", "urllib.Request", "http.client.connect", "sqlite3.connect", "signal.pthread_kill",
           "fcntl.", "msvcrt.", "winreg.", "syslog.", "resource.setrlimit", "resource.prlimit", "builtins.input", "ctypes.", "_thread.start_new_thread")
IMPORTING = ("ctypes.", "_thread.start_new_thread", "sqlite3.connect", "socket.bind")   # libraries do this when they are imported


class Outside(BaseException):       # not an Exception: `except Exception` in the function does not swallow it
    pass


class Slow(BaseException):
    pass


class NoStrategy(Exception):
    pass


def wall(event, args):
    if not WALL[0]:
        return
    stop = None
    if event == "open":
        path, mode, flags = (tuple(args) + (None, None, None))[:3]
        if isinstance(path, int):
            return
        writes = isinstance(mode, str) and any(c in mode for c in "wax+") or isinstance(flags, int) and flags & (
            os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND)
        name = os.fsdecode(path) if isinstance(path, (str, bytes)) else str(path)
        known = name.endswith(READS) and os.path.realpath(name).startswith(tuple(ROOTS))
        if writes or WALL[0] == "call" and not known:
            stop = "opens %s" % name[:60]
    elif event.startswith(STOPPED) and not (WALL[0] == "import" and event.startswith(IMPORTING)):
        stop = event
    elif WALL[0] == "call" and event in ("os.listdir", "os.scandir", "glob.glob", "os.walk") and not str(args[0] or "").startswith(tuple(ROOTS)):
        stop = event
    if stop:
        OUTSIDE.append(stop)
        raise Outside(stop)


# ---------------------------------------------------------------- recipes

ABSTRACT = {collections.abc.Sequence: list, collections.abc.MutableSequence: list, collections.abc.Iterable: list, collections.abc.Collection: list,
            collections.abc.Container: list, collections.abc.Reversible: list, collections.abc.Mapping: dict, collections.abc.MutableMapping: dict,
            collections.abc.Set: set, collections.abc.MutableSet: set, collections.OrderedDict: "odict", collections.deque: "deque",
            collections.abc.Iterator: "iter", collections.abc.Generator: "iter"}


def required(sig):
    return [p for p in sig.parameters.values() if p.default is p.empty and p.kind not in (p.VAR_POSITIONAL, p.VAR_KEYWORD)]


def checker_names(module):
    """What a module imports for type checkers only (`if TYPE_CHECKING:`), as far as it can be imported."""
    if module.__name__ in CHECKER:
        return CHECKER[module.__name__]
    found = CHECKER[module.__name__] = {}
    try:
        with open(module.__file__, encoding="utf-8") as fh:
            tree = ast.parse(fh.read())
    except (OSError, SyntaxError, TypeError, ValueError):
        return found
    for n in tree.body:
        if isinstance(n, ast.If) and ast.unparse(n.test).split(".")[-1] == "TYPE_CHECKING":
            for x in n.body:
                if isinstance(x, (ast.Import, ast.ImportFrom)):
                    try:
                        space = {"__package__": module.__package__, "__name__": module.__name__}
                        exec(compile(ast.Module([x], []), "<types>", "exec"), space)
                        found.update((k, v) for k, v in space.items() if not k.startswith("__"))
                    except Exception:
                        pass
    return found


CHECKER = {}


def homemade(v):
    """An object of a class that is neither Python's own nor an enumeration."""
    c = type(v)
    return c.__module__.split(".")[0] not in sys.stdlib_module_names and not isinstance(v, enum.Enum)


PROTOCOL = {"__getitem__": LookupError, "__delitem__": LookupError, "__missing__": LookupError, "__next__": StopIteration,
            "__getattr__": AttributeError, "__getattribute__": AttributeError, "__delattr__": AttributeError}


def hints_of(f):
    """The declared types that can be read. One that cannot is left out, and its parameter counts as undeclared."""
    try:
        return typing.get_type_hints(f)
    except Exception:
        pass
    module = sys.modules.get(getattr(f, "__module__", None))
    extra = checker_names(module) if module else {}
    try:
        return typing.get_type_hints(f, localns=extra)
    except Exception:
        out = {}
        for k, a in (getattr(f, "__annotations__", None) or {}).items():
            holder = types.SimpleNamespace(__annotations__={k: a}, __module__=getattr(f, "__module__", None))
            try:
                out.update(typing.get_type_hints(holder, vars(module) if module else {}, extra))
            except Exception:
                pass
        return out


def strategy(t, st, depth=0, near=None):
    """A Hypothesis strategy for recipes of the type, or NoStrategy. `near`: the module under test, for subclasses of an
    abstract class."""
    if depth > 5:
        raise NoStrategy("a type nested too deeply")
    go = lambda x: strategy(x, st, depth + 1, near)
    if isinstance(t, typing.NewType) if hasattr(typing.NewType, "__mro__") else hasattr(t, "__supertype__"):
        return go(t.__supertype__)
    origin, args = typing.get_origin(t), typing.get_args(t)
    if origin is typing.Annotated:
        raise NoStrategy("a type with a condition of its own (%s)" % str(t)[:60])
    if origin in (typing.Final, typing.ClassVar) and args:
        return go(args[0])
    if origin is typing.Literal:
        if not all(type(a) in (int, str, bool, type(None)) for a in args):
            raise NoStrategy("no strategy for %s" % str(t)[:60])
        return st.sampled_from([{"v": a} for a in args])
    plain = lambda s: s.map(lambda v: {"v": v})
    if t is bool:
        return plain(st.booleans())
    if t is int:
        return plain(st.one_of(st.integers(-10, 10), st.integers(-64, 64), st.integers()))
    if t is float:
        return plain(st.floats(allow_nan=False, allow_infinity=False))
    if t is str:
        return plain(st.one_of(st.text(max_size=12), st.text(alphabet="ab01 .,:;/-_=\n", max_size=12)))
    if t is type(None) or t is None:
        return st.just({"v": None})
    if t in (bytes, bytearray) or t is getattr(collections.abc, "Buffer", 0):
        return st.binary(max_size=12).map(lambda b: {"bytes": b.hex(), "of": "bytearray" if t is bytearray else "bytes"})
    if origin is typing.Union or isinstance(t, types.UnionType):
        got, why = [], None
        for a in args:
            try:
                got.append(go(a))
            except NoStrategy as e:
                why = e
        if not got or why and len(got) == 1 and type(None) in args:
            raise why       # None alone would hardly test it
        return st.one_of(*got)
    base = ABSTRACT.get(origin, origin) or ABSTRACT.get(t)
    if base in (list, set, frozenset, "deque", "iter") and (args or origin):
        one = go(args[0])
        name = base if isinstance(base, str) else base.__name__
        return st.lists(one, max_size=6 if base in (set, frozenset) else 10).map(lambda xs: {name: xs})
    if base in (dict, "odict") and len(args) == 2:
        if args[0] not in (int, bool, str, bytes):
            raise NoStrategy("a dict with keys of the type %s" % str(args[0])[:60])
        return st.lists(st.tuples(go(args[0]), go(args[1])), max_size=6).map(lambda xs: {base if base == "odict" else "dict": [list(x) for x in xs]})
    if base is tuple and args:
        if len(args) == 2 and args[1] is Ellipsis:
            return st.lists(go(args[0]), max_size=6).map(lambda xs: {"tuple": xs})
        return st.tuples(*[go(a) for a in args]).map(lambda xs: {"tuple": list(xs)})
    if t in (io.StringIO, typing.TextIO) or origin is typing.IO and args == (str,) or t is typing.IO[str]:
        return st.text(max_size=24).map(lambda s: {"text io": s})
    if t in (io.BytesIO, typing.BinaryIO) or t is typing.IO[bytes]:
        return st.binary(max_size=24).map(lambda s: {"bytes io": s.hex()})
    if isinstance(t, type):
        named = {"mod": t.__module__, "cls": t.__qualname__}
        if issubclass(t, enum.Enum) and len(t):
            return st.sampled_from([dict(named, member=m.name) for m in t])
        lib = {("datetime", "date"): st.dates(), ("datetime", "datetime"): st.datetimes(), ("datetime", "time"): st.times(), ("datetime", "timedelta"): st.timedeltas(),
               ("decimal", "Decimal"): st.decimals(allow_nan=False, allow_infinity=False, places=3), ("fractions", "Fraction"): st.fractions(), ("uuid", "UUID"): st.uuids(),
               ("ipaddress", "IPv4Address"): st.ip_addresses(v=4), ("ipaddress", "IPv6Address"): st.ip_addresses(v=6)}.get((t.__module__, t.__qualname__))
        if lib is not None:
            def parts(v):
                n = type(v).__name__
                if n in ("date", "time", "datetime"):
                    return dict(named, call="fromisoformat", args=[{"v": v.isoformat()}])
                if n == "timedelta":
                    return dict(named, args=[{"v": v.days}, {"v": v.seconds}, {"v": v.microseconds}])
                return dict(named, args=[{"v": str(v)}])
            return lib.map(parts)
        return made(t, st, depth, near, named)
    raise NoStrategy("no strategy for the type %s" % str(getattr(t, "__name__", None) or t)[:60])


def made(t, st, depth, near, named):
    """Objects as their constructor makes them."""
    if typing.is_typeddict(t):
        hints = typing.get_type_hints(t)
        need = {k: strategy(h, st, depth + 1, near) for k, h in hints.items() if k in t.__required_keys__}
        return st.fixed_dictionaries(need).map(lambda d: {"dict": [[{"v": k}, v] for k, v in d.items()]})
    if t.__module__ in ("builtins", "typing", "types", "collections.abc", "abc", "socket", "threading", "asyncio", "ssl", "logging", "subprocess") or getattr(t, "_is_protocol", False):
        raise NoStrategy("no strategy for the type %s" % t.__qualname__)
    if inspect.isabstract(t):
        subs = [c for c in vars(near or object).values() if isinstance(c, type) and c is not t and issubclass(c, t) and not inspect.isabstract(c)]
        got = []
        for c in subs[:4]:
            try:
                got.append(strategy(c, st, depth + 1, near))
            except NoStrategy:
                pass
        if not got:
            raise NoStrategy("%s is abstract and no class beside it can be built" % t.__qualname__)
        return st.one_of(*got)
    if "<locals>" in t.__qualname__:
        raise NoStrategy("%s is defined inside a function" % t.__qualname__)
    maker = t.__init__ if t.__init__ is not object.__init__ else t.__new__ if t.__new__ is not object.__new__ else None
    if maker is None:
        return st.just(dict(named, args=[]))
    try:
        sig = inspect.signature(t)
    except (TypeError, ValueError):
        raise NoStrategy("the constructor of %s has no signature" % t.__qualname__)
    hints = hints_of(maker)
    if not set(sig.parameters) & set(hints) and getattr(t, "__annotations__", None):
        hints = dict(hints_of(t), **hints)
    need, may = {}, {}
    for p in sig.parameters.values():
        if p.kind in (p.VAR_POSITIONAL, p.VAR_KEYWORD):
            continue
        if p.kind is p.POSITIONAL_ONLY:
            raise NoStrategy("%s has arguments without a name" % t.__qualname__)
        must = p.default is p.empty
        try:
            if p.name not in hints:
                raise NoStrategy("%s.%s has no declared type" % (t.__qualname__, p.name))
            (need if must else may)[p.name] = strategy(hints[p.name], st, depth + 1, near)
        except NoStrategy:
            if must:
                raise
    return st.fixed_dictionaries(need, optional=may).map(lambda d: dict(named, kw=d))


def build(r):
    """The value a recipe describes. Exceptions of a constructor pass through."""
    if "v" in r:
        return r["v"]
    if "bytes" in r:
        return (bytearray if r["of"] == "bytearray" else bytes).fromhex(r["bytes"])
    if "text io" in r:
        return io.StringIO(r["text io"])
    if "bytes io" in r:
        return io.BytesIO(bytes.fromhex(r["bytes io"]))
    if "mod" in r:
        t = sys.modules[r["mod"]] if r["mod"] in sys.modules else importlib.import_module(r["mod"])
        for part in r["cls"].split("."):
            t = getattr(t, part)
        if "member" in r:
            return t[r["member"]]
        f = getattr(t, r["call"]) if "call" in r else t
        return f(*[build(x) for x in r.get("args", [])], **{k: build(x) for k, x in r.get("kw", {}).items()})
    (kind, xs), = r.items()
    if kind in ("dict", "odict"):
        return (dict if kind == "dict" else collections.OrderedDict)((build(k), build(v)) for k, v in xs)
    xs = [build(x) for x in xs]
    return {"list": list, "set": set, "frozenset": frozenset, "tuple": tuple, "deque": collections.deque, "iter": iter}[kind](xs)


def text(r):
    """A recipe as Python, for a person."""
    if "v" in r:
        return repr(r["v"])
    if "bytes" in r:
        return repr(bytes.fromhex(r["bytes"])) if r["of"] == "bytes" else "bytearray(%r)" % bytes.fromhex(r["bytes"])
    if "text io" in r:
        return "io.StringIO(%r)" % r["text io"]
    if "bytes io" in r:
        return "io.BytesIO(%r)" % bytes.fromhex(r["bytes io"])
    if "mod" in r:
        if "member" in r:
            return "%s.%s" % (r["cls"], r["member"])
        return "%s%s(%s)" % (r["cls"], "." + r["call"] if "call" in r else "", ", ".join(
            [text(x) for x in r.get("args", [])] + ["%s=%s" % (k, text(x)) for k, x in r.get("kw", {}).items()]))
    (kind, xs), = r.items()
    if kind in ("dict", "odict"):
        inner = "{%s}" % ", ".join("%s: %s" % (text(k), text(v)) for k, v in xs)
        return inner if kind == "dict" else "OrderedDict(%s)" % inner
    inner = ", ".join(map(text, xs))
    return {"list": "[%s]", "tuple": "(%s,)" if len(xs) == 1 else "(%s)", "set": "{%s}" if xs else "set(%s)"}.get(kind, kind + "([%s])") % inner


# ---------------------------------------------------------------- one function

def find(module, name, line):
    """(how to call it, the function that runs, "self" | "cls" | None, its class). The code must be that of the given line."""
    owner, *rest = name.split(".")
    if len(rest) > 1:
        raise NoStrategy("a class inside a class")
    try:
        if not rest:
            raw = vars(module)[owner]
            cls, held, how = None, raw, None
        else:
            cls = vars(module)[owner]
            raw = vars(cls)[rest[0]]
            held, how = raw, "self"
            if isinstance(raw, staticmethod):
                held, how = raw.__func__, None
            elif isinstance(raw, classmethod):
                held, how = raw.__func__, "cls"
            elif isinstance(raw, property):
                held, how = raw.fget, "get"
            elif type(raw).__name__ in ("cached_property", "property"):
                held, how = getattr(raw, "func", None) or getattr(raw, "fget", None), "get"
    except (KeyError, TypeError):
        raise NoStrategy("the imported module has no %s" % name)
    inner = inspect.unwrap(held) if callable(held) else None
    if not isinstance(inner, types.FunctionType):
        raise NoStrategy("%s is not a plain function once the module is loaded" % name)
    if line is not None and not inner.__code__.co_firstlineno <= line <= inner.__code__.co_firstlineno + 60 or \
            os.path.realpath(inner.__code__.co_filename) != os.path.realpath(module.__file__):
        raise NoStrategy("%s is another function once the module is loaded" % name)
    if name.split(".")[-1] in ("__init__", "__new__", "__del__", "__init_subclass__", "__getattribute__", "__setattr__", "__delattr__"):
        if name.endswith(".__init__"):
            return "make", inner, "make", cls
        raise NoStrategy("a method that Python calls on its own")
    return raw, inner, how, cls


def meant(e):
    """Raised on purpose: by a `raise` or `assert` statement of some Python code, not by an operation that failed."""
    tb = e.__traceback__
    while tb is not None and tb.tb_next is not None:
        tb = tb.tb_next
    if tb is None:
        return True
    code = tb.tb_frame.f_code.co_code
    return dis.opname[code[tb.tb_lasti]] in ("RAISE_VARARGS",) if 0 <= tb.tb_lasti < len(code) else True


def where(e, file):
    """(the last frame is in this file, its line); for a failure further in, the line of this file that led to it."""
    tb, last, line = e.__traceback__, None, None
    while tb is not None:
        last = tb.tb_frame.f_code.co_filename
        if last == file:
            line = tb.tb_lineno
        tb = tb.tb_next
    return last == file, line


def ours(filename):
    return not filename.startswith("<") and not any(os.path.realpath(filename).startswith(p) for p in LIBRARY)


LIBRARY = []


def last_is_ours(e):
    tb = e.__traceback__
    while tb.tb_next is not None:
        tb = tb.tb_next
    return ours(tb.tb_frame.f_code.co_filename)


def one(job, module, item, pt, say):
    import hypothesis
    from hypothesis import HealthCheck, Phase, given, settings, strategies as st
    name, spec = item["name"], item.get("spec") or {}
    out = {"name": name, "ran": 0, "tried": 0, "failure": None, "left": []}
    raw, inner, how, cls = find(module, name, item.get("line"))
    code = inner.__code__
    if code.co_flags & inspect.CO_ASYNC_GENERATOR:
        raise NoStrategy("an asynchronous generator")
    if how == "make":
        params, strategies, sig = ["the new object"], [strategy(cls, st, 0, module)], None
    else:
        sig = inspect.signature(inner)
        names = list(sig.parameters)
        if how in ("self", "get", "cls") and not names:
            raise NoStrategy("a method without self")
        hints = hints_of(inner)
        params, strategies = [], []
        if how in ("self", "get"):
            params.append(names[0])
            strategies.append(strategy(cls, st, 0, module))
        for p in list(sig.parameters.values())[1 if how in ("self", "get", "cls") else 0:]:
            if p.kind in (p.VAR_POSITIONAL, p.VAR_KEYWORD):
                out["left"].append(p.name)
                continue
            try:
                if p.name not in hints:
                    raise NoStrategy("parameter %s has no declared type" % p.name)
                strategies.append(strategy(hints[p.name], st, 0, module))
                params.append(p.name)
            except NoStrategy:
                if p.default is p.empty:
                    raise
                out["left"].append(p.name)
    if not params:
        strategies, params = [st.just({"v": None})], [""]
    requires = [pt.Clause(t, params) for t in spec.get("requires", [])]
    ensures = [pt.Clause(t, params) for t in spec.get("ensures", [])]
    raises = {k.split(":", 1)[-1]: pt.Clause(t, params) for k, t in (spec.get("raises") or {}).items()}
    contract = bool(requires or ensures or raises)
    state = {"last": None, "key": None, "seen": set(), "unread": None}
    end = time.time() + job["seconds"]
    counts = collections.Counter()

    class Violation(Exception):
        pass

    def run(recipes):
        """None when it is no test, else {} or what went wrong."""
        del OUTSIDE[:]
        try:
            args, entry = [build(r) for r in recipes], [build(r) for r in recipes]
        except Outside:
            raise
        except Exception as e:
            if how == "make" and not isinstance(e, NoStrategy):
                if meant(e) or not last_is_ours(e) or isinstance(e, (OSError, ImportError)) or (
                        isinstance(e, AttributeError) and isinstance(getattr(e, "obj", None), cls)):
                    counts["threw"] += 1
                    return None
                return {"outcome": "%s: %s" % (type(e).__name__, str(e)[:80]), "line": where(e, module.__file__)[1]}
            counts["unbuilt"] += 1
            return None
        if how == "make":
            return {}
        scope = dict(zip(params, entry))
        try:
            if not all(c(scope) for c in requires):
                return None
        except Exception:
            return None
        rest, me = dict(zip(params, args)), None
        try:
            if how in ("self", "get"):
                me = rest.pop(params[0])
                f = (lambda: getattr(me, name.split(".")[-1])) if how == "get" else getattr(me, name.split(".")[-1])
            elif how == "cls":
                f = getattr(cls, name.split(".")[-1])
            else:
                f = getattr(cls, name.split(".")[-1]) if cls else raw
            rest.pop("", None)
            only = [p.name for p in sig.parameters.values() if p.kind is p.POSITIONAL_ONLY]
            result = f(*[rest.pop(p) for p in only if p in rest], **rest) if how != "get" else f()
            if inspect.iscoroutine(result):
                result = asyncio.run(asyncio.wait_for(result, 1))
            elif inspect.isgenerator(result):
                kept = []
                for v in result:
                    kept.append(v)
                    if len(kept) >= 1000:
                        break
                result = kept
        except RecursionError:
            counts["odd"] += 1
            return None
        except (MemoryError, asyncio.TimeoutError):
            counts["odd"] += 1
            return None
        except Exception as e:
            kind = type(e).__name__
            line = where(e, module.__file__)[1]
            for k in [c.__name__ for c in type(e).__mro__]:
                if k in raises:
                    try:
                        held = raises[k](scope)
                    except Exception:
                        state["unread"] = "raises %s: %s" % (k, raises[k].text)
                        return None
                    return {} if held else {"outcome": kind, "line": line, "clause": "raises %s: %s" % (k, raises[k].text)}
            if isinstance(e, (OSError, ImportError)) and not isinstance(e, UnicodeError):
                counts["outside"] += 1      # this machine lacks a file or a package: not a fault of the function
                return None
            if isinstance(e, OverflowError) and re.search(r"platform|C (int|long)|time_t|too large to convert", str(e)) and not contract:
                counts["outside"] += 1      # a limit of this machine's C library
                return None
            if not contract and isinstance(e, PROTOCOL.get(name.split(".")[-1], ())):
                counts["threw"] += 1        # Python's own way for this method to say that there is no such item
                return None
            if isinstance(e, AttributeError) and how in ("self", "get") and getattr(e, "obj", None) is me and not contract:
                counts["odd"] += 1          # a class that is only meant to be combined with others
                return None
            if not contract and isinstance(e, (AttributeError, TypeError)) and any(homemade(v) for v in entry):
                counts["hollow"] += 1       # an object made here from its constructor alone may lack what its real users set first
                return None
            if meant(e) and not raises or not contract and not last_is_ours(e):
                counts["threw"] += 1
                return None         # on purpose, and nothing says when; or inside a library, which may refuse its input
            return {"outcome": "%s: %s" % (kind, str(e)[:80]), "line": line}
        scope = dict(zip(params, args))
        scope.update({"__entry_" + p: v for p, v in zip(params, entry)})
        scope["result"] = result
        for c in ensures:
            try:
                held = c(scope)
            except Exception as e:
                state["unread"] = "ensures: %s (%s)" % (c.text, type(e).__name__)
                return None
            if not held:
                return {"outcome": "returns %s" % repr(result)[:160], "clause": c.text, "line": None}
        return {}

    def guarded(recipes):
        """`run` behind the wall and under the time limit."""
        WALL[0] = "call"
        try:
            try:
                if hasattr(signal, "setitimer"):
                    signal.setitimer(signal.ITIMER_REAL, 1.0)
                got = run(recipes)
            finally:
                if hasattr(signal, "setitimer"):
                    signal.setitimer(signal.ITIMER_REAL, 0)
        except Slow:
            counts["slow"] += 1
            return None
        except (Outside, SystemExit, KeyboardInterrupt, GeneratorExit):
            counts["outside"] += 1
            return None
        finally:
            WALL[0] = False
        if OUTSIDE:                 # met the wall and went on: what came out says nothing
            counts["outside"] += 1
            return None
        return got

    if job.get("given") is not None:        # confirm one failure in this new process
        got = guarded(job["given"])
        say(dict(out, tried=1, ran=int(got is not None), failure=dict(got, recipes=job["given"]) if got else None))
        return

    def body(recipes):
        recipes = list(recipes)
        key = json.dumps(recipes, default=repr)
        if time.time() > end and key != state["key"] or counts["outside"] > 20 or counts["slow"] > 12:
            hypothesis.reject()
        out["tried"] += 1
        got = guarded(recipes)
        if got is None:
            hypothesis.reject()
        if got:
            state["key"], state["last"] = key, dict(got, recipes=recipes)
            raise Violation(got["outcome"])
        if key not in state["seen"]:
            state["seen"].add(key)
            out["ran"] += 1

    test = settings(max_examples=job["examples"], derandomize=True, database=None, deadline=None, suppress_health_check=list(HealthCheck),
                    report_multiple_bugs=False, phases=(Phase.generate, Phase.shrink))(given(st.tuples(*strategies))(body))
    try:
        test()
    except (Violation, hypothesis.errors.Unsatisfiable):
        pass
    except Exception as e:
        out["error"] = "%s: %s" % (type(e).__name__, str(e)[:160])
        state["last"] = None
    if state["last"]:
        out["failure"] = dict(state["last"], inputs={p or "(no arguments)": text(r) for p, r in zip(params, state["last"]["recipes"])})
    out.update(counts=dict(counts), unread=state["unread"], wall=sorted(set(OUTSIDE))[:3])
    say(out)


def main():
    with open(sys.argv[1], encoding="utf-8") as fh:
        job = json.load(fh)
    keep = os.dup(1)
    os.dup2(os.open(os.devnull, os.O_WRONLY), 1)
    os.dup2(os.open(os.devnull, os.O_RDONLY), 0)

    def say(row):
        os.write(keep, (MARK + json.dumps(row, default=repr) + "\n").encode())
    import hypothesis           # noqa: F401  the library of this Python, before the project's own paths are added
    import hypothesis.strategies    # noqa: F401
    s = importlib.util.spec_from_file_location("anyproof_py_test", job["tester"])
    pt = importlib.util.module_from_spec(s)
    s.loader.exec_module(pt)
    sys.dont_write_bytecode = True
    LIBRARY.extend(sorted({os.path.realpath(p) for p in [os.path.dirname(os.__file__), os.path.dirname(os.path.dirname(hypothesis.__file__))] + job["library"]}))
    sys.path[:0] = job["paths"]
    ROOTS.extend(os.path.realpath(p) + os.sep for p in sys.path + [sys.prefix, sys.base_prefix] if p)
    if hasattr(signal, "SIGALRM"):
        def alarm(*_):
            raise Slow()
        signal.signal(signal.SIGALRM, alarm)
    top = job["module"].split(".")[0]       # a package that Hypothesis uses too: it keeps its own copy
    for k in [k for k in sys.modules if k == top or k.startswith(top + ".")]:
        if not os.path.realpath(getattr(sys.modules[k], "__file__", None) or "").startswith(tuple(os.path.realpath(p) + os.sep for p in job["paths"])):
            del sys.modules[k]
    sys.addaudithook(wall)
    WALL[0] = "import"
    try:
        module = importlib.import_module(job["module"])
    except BaseException as e:
        say({"import": "%s: %s" % (type(e).__name__, str(e)[:160])})
        return
    finally:
        WALL[0] = False
    if not getattr(module, "__file__", None) or os.path.realpath(module.__file__) != os.path.realpath(job["file"]):
        say({"import": "the name %s means another file" % job["module"]})
        return
    LIBRARY[:] = [p for p in LIBRARY if not os.path.realpath(module.__file__).startswith(p)] + [
        p for p in LIBRARY if os.path.realpath(module.__file__).startswith(p) and False]
    say({"import": None})
    for item in job["functions"]:
        say({"start": item["name"], "line": item.get("line")})
        try:
            one(job, module, item, pt, lambda row: say(dict(row, line=item.get("line"))))
        except NoStrategy as e:
            say({"name": item["name"], "line": item.get("line"), "skipped": str(e)})
        except (SyntaxError, ValueError, TypeError) as e:
            say({"name": item["name"], "line": item.get("line"), "skipped": "a clause or type that cannot be read: %s" % str(e)[:100]})
        except Exception as e:
            say({"name": item["name"], "line": item.get("line"), "skipped": "%s: %s" % (type(e).__name__, str(e)[:120])})
    with contextlib.suppress(Exception):
        sys.stdout.flush()
    os._exit(0)                 # no thread or exit handler of the project keeps this process


if __name__ == "__main__":
    main()
