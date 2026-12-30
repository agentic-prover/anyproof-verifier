"""Kani on functions where they stand in their crate: private functions and types, methods, other crates' types, macros,
cfg and build scripts are what they are in the project's own build.

What is done. The crate (with its workspace and the packages it names by path) is copied into a folder of AnyProof's own
under the system's temporary folder; the project is only read. In the copy, a harness is written beside each function,
an input maker (kani_support.rs) at the root of the crate, and a way to make each struct and enum of the crate: field by
field, or by one of its own constructors where a field cannot be made. `cargo kani` then compiles the copy, offline.
Dev-dependencies, dependencies for other platforms and, where they are not available, optional dependencies that are
switched off are taken out of the copied Cargo.toml: none of them is part of the build.

What is executed. A cargo build runs the build script of the crate and of its dependencies and their procedural macros,
as every build of the project does; nothing else of the project runs during a check. When Kani reports a failure, the
crate is built once more, by the user's own cargo, and the function is really run on Kani's values, in a process of its
own with a time limit. Kani's failing path reaches no call to the operating system (Kani stops at those), so this run
does not either. What Kani leaves open is also run on inputs made by chance, but only a function whose whole program, as
Kani compiled it, holds no call to the operating system or to C.

What a result says. `tool_proved` only when Kani's run left nothing out: every loop ended within the bound, no input was
limited, no unsupported construct was reached, the harness was reached, the result holds whatever the variables
outside functions hold, and nothing in the crate depends on being built by Kani. A failure is a lead until the real run fails too."""
import ast
import collections
import glob
import hashlib
import itertools
import json
import os
import re
import shutil
import subprocess
import tempfile
import time

from . import backends, front_ts, procs, translate

UNWIND, SECONDS, BUILD, REAL = 10, 30, 240, 180     # loop rounds; seconds for one harness, for a build, for the real run's build
WAIT_POOL = 7200    # when a whole crate is checked, its files take turns: each waits for all before it
TOTAL = 900         # seconds for all functions of one file; what is not decided then stays open
SMALL = 2           # the longest sequence when the usual inputs take too long
ROUNDS, VARIANTS = 12, 10
TRIES, CHANCE, CHANCES = 600, 8, 90      # inputs made by chance for what Kani leaves open; seconds for one function, for a file
MOST_BYTES, MOST_FILES = 300 << 20, 30000
SKIP = {"target", ".git", "node_modules", ".anyproof", ".venv", "__pycache__", ".hg", ".svn"}
TRUST = ("Kani's translation of Rust and CBMC's bit-precise encoding and solver, for this build of the crate (its default "
         "features unless said otherwise, debug assertions on, this machine's kind of processor); not checked: reads of memory without a value, "
         "invalid values made by unsafe code, aliasing rules, other threads")
LIMITS = {1: "slices, vectors and strings have at most 4 elements (strings: ASCII, or one other character)",
          4: "values of some types were made by one constructor, conversion or default of the type only",
          8: "cells, atomics and shared pointers are held by nobody else",
          16: "the format options are the default ones",
          32: "functions given as arguments return anything but change nothing"}
PRIVATE = 2
SUPPORT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "kani_support.rs")
ANY = "crate::ap_support::ApAny"
LINT = "#[allow(warnings, unsafe_code, missing_docs, missing_debug_implementations, unused_results, clippy::all, clippy::pedantic, clippy::restriction)]"

REAL_APK = r"""
    pub mod apk {
        extern crate std as aps;
        pub trait ApRaw: Sized { fn ap_raw() -> Self; }
        thread_local! { static AT: aps::cell::Cell<usize> = const { aps::cell::Cell::new(0) }; }
        fn next() -> u8 {
            let all = aps::env::var("ANYPROOF_VALUES").unwrap_or_default();
            let k = AT.with(|a| { let k = a.get(); a.set(k + 1); k });
            match all.as_bytes().get(2 * k..2 * k + 2) { Some(h) => u8::from_str_radix(aps::str::from_utf8(h).unwrap(), 16).unwrap(), None => 0 } }
        // inputs by chance: a stream of numbers from one seed, with small, extreme and readable values made likely
        fn chance(size: usize) -> Option<u128> {
            thread_local! { static NOW: aps::cell::Cell<u64> = const { aps::cell::Cell::new(0) }; }
            let seed = aps::env::var("ANYPROOF_SEED").ok()?.parse::<u64>().ok()?;
            let mut roll = || NOW.with(|n| { let mut x = if n.get() == 0 { seed.wrapping_mul(0x9E3779B97F4A7C15) | 1 } else { n.get() };
                x ^= x << 13; x ^= x >> 7; x ^= x << 17; n.set(x); x >> 11 });
            let how = roll() % 16;
            if size == 1 { return Some(if seed % 4 == 0 && how < 8 { roll() } else if how < 6 { b" \"'\\\n\t$-_.,:;=+*/%#(){}[]<>&|~^`!?@\0"[roll() as usize % 36] as u64 }
                else if how < 9 { 48 + roll() % 10 } else if how < 11 { 65 + roll() % 26 } else { 97 + roll() % 26 } as u128) }
            let top = u128::MAX >> (128 - 8 * size);
            Some(match how { 0..=8 => (roll() % 5) as u128, 9 => (roll() % 300) as u128, 10 => top, 11 => top >> 1, 12 => (top >> 1) + 1, 13 => top - (roll() % 9) as u128,
                _ => (roll() as u128) << 64 ^ (roll() as u128) << 30 ^ roll() as u128 }) }
        macro_rules! ap_raw { ($($t:ident)*) => { $(impl ApRaw for aps::primitive::$t { fn ap_raw() -> Self {
            if let Some(x) = chance(aps::mem::size_of::<aps::primitive::$t>()) { return x as aps::primitive::$t; }
            let mut b = [0u8; aps::mem::size_of::<aps::primitive::$t>()]; for x in b.iter_mut() { *x = next(); } aps::primitive::$t::from_ne_bytes(b) } })* } }
        ap_raw!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);
        impl ApRaw for bool { fn ap_raw() -> Self { match chance(2) { Some(x) => (x ^ x >> 3) & 1 == 1, None => next() == 1 } } }
        impl<T: ApRaw, const N: usize> ApRaw for [T; N] { fn ap_raw() -> Self { aps::array::from_fn(|_| T::ap_raw()) } }
        pub fn any<T: ApRaw>() -> T { T::ap_raw() }
        pub fn assume(c: bool) { if !c { aps::process::exit(93) } }
        pub fn cover(_: bool, _: &str) {}
        pub fn assert(c: bool, what: &str) { if !c { aps::eprintln!("ANYPROOF broken {}", what); } }
    }
"""


class No(Exception):
    """The function, its contract or its crate is outside what this route can state."""


from . import rust_builds  # noqa: E402  (it uses this module)


# ---------------------------------------------------------------- reading Rust

def tx(n):
    return n.text.decode("utf-8", "replace") if n is not None else ""


def one_line(text):
    """Source text without comments, on one line, so that no line of the file moves."""
    out = re.sub(r'"(?:\\.|[^"\\])*"|//[^\n]*|/\*.*?\*/', lambda m: m[0] if m[0][0] == '"' else " ", text, flags=re.S)
    return re.sub(r"\s*\n\s*", " ", out)


def split(text, sep=","):
    """`text` cut at `sep` outside brackets."""
    out, depth, cur, k = [], 0, "", 0
    while k < len(text):
        ch = text[k]
        if text[k:k + 2] in ("->", "=>"):
            cur, k = cur + text[k:k + 2], k + 2
            continue
        depth += (ch in "([{<") - (ch in ")]}>")
        if ch == sep and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
        k += 1
    return [x for x in out + [cur.strip()] if x]


def generics(node):
    """([lifetimes], [(name, bounds)], [(const name, type)]) of a function, an impl or a type."""
    text = one_line(tx(node.child_by_field_name("type_parameters")))
    lives, types, consts = [], [], []
    for p in split(text[1:-1]) if text else []:
        p = re.sub(r"^(#\[[^\]]*\]\s*)+", "", p)
        if p.startswith("'"):
            lives.append(p.split(":")[0].strip())
        elif p.startswith("const "):
            name, _, kind = p[6:].partition(":")
            consts.append((name.strip(), split(kind, "=")[0]))
        else:
            head = split(p, "=")[0]
            name, _, bounds = head.partition(":")
            types.append([name.strip(), bounds.strip()])
    where = next((one_line(tx(c)) for c in node.children if c.type == "where_clause"), "")
    for p in split(where[5:]) if where else []:
        m = re.match(r"(\w+)\s*:(?!:)\s*(.*)", re.sub(r"^for\s*<[^>]*>\s*", "", p))
        for t in types:
            if m and m[1] == t[0]:
                t[1] = "%s + %s" % (t[1], m[2]) if t[1] else m[2]
    return lives, types, consts, where[5:].strip().rstrip(",") if where else ""


def still(text, lives=()):
    """A type with every lifetime made 'static, but for those that `for<...>` names."""
    own = {x for m in re.findall(r"\bfor\s*<([^>]*)>", text) for x in re.findall(r"'\w+", m)}
    return re.sub(r"'(?!static\b)(\w+)\b(?!')", lambda m: m[0] if m[0] in own else "'static", text)


def with_life(text):
    """A type outside a function, where no lifetime may be left out."""
    text = still(text)
    return re.sub(r"&(?!\s*')(?!&)", "&'static ", text) if "fn" not in text and "Fn" not in text else text




def test_only(attr):
    """Whether an attribute keeps an item for test builds."""
    m = re.match(r"#\[\s*cfg\s*\((.*)\)\s*\]$", attr, re.S)
    return bool(re.match(r"#\[\s*(\w+::)*test\b", attr) or m and cfg_true(m[1], {"-"}) is False)


Fn = collections.namedtuple("Fn", "id name line node owner trait impl attrs mod end inline test")
Kind = collections.namedtuple("Kind", "name node attrs mod end")


def read(text):
    """The functions and types of a file, each with the module it stands in."""
    root = front_ts.parser("rust").parse(text.encode()).root_node
    fns, kinds, mods, makers = [], [], [], []

    def items(node, mod, end, impl, attrs, inline, depth=0):
        marks = []
        for n in node.children:
            if n.type == "attribute_item":
                marks.append(one_line(tx(n)))
                continue
            if n.type in ("line_comment", "block_comment"):
                continue
            mine, marks = attrs + marks, []
            if n.type == "mod_item":
                body, name = n.child_by_field_name("body"), tx(n.child_by_field_name("name"))
                if body is None:
                    mods.append((mod, name, mine))
                else:
                    items(body, mod + (name,), body.end_byte - 1, None, mine, True)
            elif n.type in ("function_item",):
                name = tx(n.child_by_field_name("name"))
                owner = one_line(tx(impl.child_by_field_name("type"))) if impl is not None and impl.type == "impl_item" else None
                trait = one_line(tx(impl.child_by_field_name("trait"))) if owner and impl.child_by_field_name("trait") is not None else None
                if impl is not None and impl.type == "trait_item":
                    owner, trait = tx(impl.child_by_field_name("name")), "?"
                base = re.sub(r"<.*", "", owner.lstrip("&").strip()).split("::")[-1].strip() if owner else None
                fns.append(Fn("%s::%s" % (base or owner, name) if owner else "::".join(mod + (name,)), name, n.start_point[0] + 1, n, owner, trait,
                              impl, mine, mod, end, inline, any(test_only(a) for a in mine)))
            elif n.type == "impl_item":
                body = n.child_by_field_name("body")
                if body is not None:
                    items(body, mod, end, n, mine, inline)
                    if n.child_by_field_name("trait") is not None and not any(test_only(a) for a in mine):
                        makers.append((one_line(tx(n.child_by_field_name("trait"))), one_line(tx(n.child_by_field_name("type"))), mod, n))
            elif n.type == "trait_item" and n.child_by_field_name("body") is not None:
                items(n.child_by_field_name("body"), mod, end, n, mine, inline)
            elif n.type in ("struct_item", "enum_item"):
                kinds.append(Kind(tx(n.child_by_field_name("name")), n, mine, mod, n.end_byte))
    items(root, (), len(text.encode()), None, [], False)
    # one name for one function
    seen = collections.Counter(f.id for f in fns)
    fns = [f._replace(id="<%s as %s>::%s" % (f.owner, f.trait, f.name)) if seen[f.id] > 1 and f.trait and f.trait != "?" else f for f in fns]
    seen = collections.Counter(f.id for f in fns)
    fns = [f._replace(id="%s (line %d)" % (f.id, f.line)) if seen[f.id] > 1 else f for f in fns]
    return fns, kinds, mods, makers


def listed(text):
    """What a report can name: every function with a body outside test code."""
    return [{"name": f.id, "line": f.line, "method": bool(f.owner)} for f in read(text)[0] if not f.test]


# ---------------------------------------------------------------- the crate

def toml(d):
    """A dictionary as TOML."""
    def value(v):
        if isinstance(v, bool):
            return "true" if v else "false"
        if isinstance(v, (int, float)):
            return repr(v)
        if isinstance(v, str):
            return json.dumps(v, ensure_ascii=True)
        if isinstance(v, list):
            return "[%s]" % ", ".join(value(x) for x in v)
        if isinstance(v, dict):
            return "{%s}" % ", ".join("%s = %s" % (json.dumps(k), value(x)) for k, x in v.items())
        raise No("a value in Cargo.toml of a kind that is not handled")
    rows = []

    def table(path, t):
        flat = [(k, v) for k, v in t.items() if not isinstance(v, dict)]
        if path and (flat or not t):
            rows.append("[%s]" % ".".join(json.dumps(p) for p in path))
        rows.extend("%s = %s" % (json.dumps(k), value(v)) for k, v in flat)
        for k, v in t.items():
            if isinstance(v, dict):
                table(path + [k], v)
    table([], d)
    return "\n".join(rows) + "\n"


def load(path):
    try:
        import tomllib
    except ImportError:
        raise No("reading Cargo.toml needs Python 3.11 or later")
    try:
        with open(path, "rb") as fh:
            return tomllib.load(fh)
    except (OSError, ValueError) as e:
        raise No("%s cannot be read: %s" % (os.path.basename(path), str(e)[:80]))


def package_of(path):
    """(folder of the package a file belongs to, its manifest), or No."""
    d = os.path.dirname(os.path.realpath(path))
    while True:
        m = os.path.join(d, "Cargo.toml")
        if os.path.isfile(m):
            t = load(m)
            if "package" in t:
                return d, t
        up = os.path.dirname(d)
        if up == d:
            raise No("the file is in no cargo package")
        d = up


def in_crate(path):
    try:
        package_of(path)
        return True
    except No:
        return False


_CFG = {}


def host_cfg(env):
    if "cfg" not in _CFG:
        out = ""
        for exe in sorted(glob.glob(os.path.expanduser("~/.kani/kani-*/toolchain/bin/rustc"))) + [backends.find_tool("rustc")]:
            try:
                r = procs.call([exe, "--print", "cfg"], 20, text=True, env=env) if exe else None
            except (OSError, subprocess.TimeoutExpired):
                r = None
            if r is not None and r.returncode == 0:
                out = r.stdout
                break
        _CFG["cfg"] = {x.strip() for x in out.split("\n") if x.strip()}
    return _CFG["cfg"]


def cfg_true(text, have):
    """Whether cfg(...) holds on this machine: True, False or None for not known."""
    text = text.strip()
    m = re.match(r"(all|any|not)\s*\((.*)\)$", text, re.S)
    if m:
        got = [cfg_true(x, have) for x in split(m[2])]
        if m[1] == "not":
            return None if got[0] is None else not got[0]
        want = m[1] == "any"
        return want if want in got else None if None in got else not want
    key, _, v = (x.strip() for x in text.partition("="))
    if key == "test":
        return False
    if have in (None, {"-"}) or not have or key in ("feature", "debug_assertions") or not re.fullmatch(r"[\w.]+", key):
        return None
    return ("%s=%s" % (key, v) if v else key) in have


def slim(t, have, triple, optional=False, features=()):
    """A manifest with only what the build needs."""
    t = json.loads(json.dumps(t))
    for k in ("dev-dependencies", "dev_dependencies", "bench", "test", "example", "badges", "profile"):
        t.pop(k, None)
    for k in ("package", "workspace"):          # the project's settings for Kani: bounds, stubs, checks switched off
        ((t.get(k) or {}).get("metadata") or {}).pop("kani", None)
    if "package" not in t:
        return t
    t["package"].update(autotests=False, autobenches=False, autoexamples=False)
    for k in ("default-run", "readme"):
        t["package"].pop(k, None)
    for name, sub in list((t.get("target") or {}).items()):
        sub.pop("dev-dependencies", None)
        m = re.match(r"cfg\s*\((.*)\)\s*$", name, re.S)
        if (cfg_true(m[1], have) is False if m else triple and name != triple):
            del t["target"][name]
    tables = [t.setdefault(k, {}) for k in ("dependencies", "build-dependencies") if t.get(k)] + [
        s.get(k, {}) for s in (t.get("target") or {}).values() for k in ("dependencies", "build-dependencies")]
    feats = t.get("features") or {}
    if optional:
        on, todo = set(), ["default"] + list(features)
        while todo:
            f = todo.pop()
            if f not in on:
                on.add(f)
                todo += [re.split(r"/", x)[0].replace("dep:", "") for x in feats.get(f, []) if "?/" not in x]
        for deps in tables:
            for name in [n for n, v in deps.items() if isinstance(v, dict) and v.get("optional") and n not in on]:
                del deps[name]
    left = {n for deps in tables for n in deps}
    for f in feats:
        feats[f] = [x for x in feats[f] if re.split(r"\??/", x)[0].replace("dep:", "") in left or x in feats]
    for lints in (t.get("lints") or {}, ):
        for group in lints.values():
            for k, v in list(group.items()) if isinstance(group, dict) else []:
                if v in ("forbid", "deny"):
                    group[k] = "warn"
                elif isinstance(v, dict) and v.get("level") in ("forbid", "deny"):
                    v["level"] = "warn"
    return t


def workspace_of(root):
    """The folder of the workspace a package belongs to, or the package's own."""
    d = root
    while True:
        up = os.path.dirname(d)
        if up == d:
            return root
        d = up
        m = os.path.join(d, "Cargo.toml")
        if os.path.isfile(m):
            t = load(m)
            if "workspace" in t:
                w, rel = t["workspace"], os.path.relpath(root, d)
                if any(rel == x or rel.startswith(x.rstrip("/") + os.sep) for x in w.get("exclude", [])):
                    return root
                named = any(os.path.realpath(p) == root for g in w.get("members", []) for p in glob.glob(os.path.join(d, g)))
                inherits = re.search(r"workspace\s*=\s*true", open(os.path.join(root, "Cargo.toml"), encoding="utf-8").read())
                return d if named or inherits or "package" in t else root


def paths_in(t, base):
    """Folders a manifest names by `path`."""
    out = []

    def walk(x, dep):
        for k, v in x.items() if isinstance(x, dict) else []:
            if k == "path" and isinstance(v, str) and dep:
                out.append(os.path.realpath(os.path.join(base, v)))
            elif isinstance(v, dict):
                walk(v, dep or k in ("dependencies", "build-dependencies", "patch", "replace"))
    walk(t, False)
    return [p for p in out if os.path.isfile(os.path.join(p, "Cargo.toml"))]


class Crate:
    """AnyProof's own copy of one crate, and the runs on it."""

    def __init__(self, path, options):
        self.path, self.options = os.path.realpath(path), options
        self.exe = backends.find_tool("cargo-kani")
        if not self.exe:
            raise No("cargo-kani is not installed")
        self.env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_TERM_COLOR="never")
        self.env["PATH"] = os.pathsep.join([os.path.dirname(self.exe), "/opt/homebrew/opt/rustup/bin", self.env.get("PATH", "")])
        for k in ("CARGO_TARGET_DIR", "CARGO_BUILD_TARGET", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
            self.env.pop(k, None)
        self.root, self.manifest = package_of(self.path)
        self.top = workspace_of(self.root)
        self.needs = [self.top]
        todo, seen = [self.top, self.root], set()
        while todo:
            d = todo.pop()
            if d in seen:
                continue
            seen.add(d)
            if not any(d == n or d.startswith(n + os.sep) for n in self.needs):
                self.needs.append(d)
            todo += paths_in(load(os.path.join(d, "Cargo.toml")), d)
        self.common = os.path.commonpath(self.needs)
        if self.common == os.path.sep:
            raise No("the crate names packages all over the file system")
        base = os.path.join(tempfile.gettempdir(), "anyproof-kani-%d" % os.getuid())
        os.makedirs(base, mode=0o700, exist_ok=True)
        st = os.lstat(base)
        if st.st_uid != os.getuid() or st.st_mode & 0o077 or not os.path.isdir(base) or os.path.islink(base):
            raise No("the folder %s is not AnyProof's own" % base)
        self.home = os.path.join(base, hashlib.sha256(self.root.encode()).hexdigest()[:16])
        self.copy = os.path.join(self.home, "src")
        self.small = bool(options.get("small"))
        self.features, self.capped = list(options.get("features") or []), []
        self.lock = None
        self.deadline = min(time.time() + int(options.get("total") or TOTAL), procs.UNTIL[0] or float("inf"))

    # ---------------------------------------------------- one user at a time
    def __enter__(self):
        import fcntl
        os.makedirs(self.home, mode=0o700, exist_ok=True)
        self.lock = open(os.path.join(self.home, "lock"), "w")
        end = min(time.time() + int(self.options.get("wait", WAIT_POOL if os.environ.get("ANYPROOF_IN_POOL") else 300)), procs.UNTIL[0] or float("inf"))
        while True:
            try:
                fcntl.flock(self.lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                # the time for this file begins now: waiting for the other files of the crate does not use it up
                self.deadline = min(time.time() + int(self.options.get("total") or TOTAL), procs.UNTIL[0] or float("inf"))
                return self
            except OSError:
                if time.time() > end:
                    self.lock.close()
                    raise No("another check of this crate is still running")
                time.sleep(0.3)

    def __exit__(self, *_):
        self.lock.close()

    def inside(self, full, copy=None):
        return os.path.normpath(os.path.join(copy or self.copy, os.path.relpath(full, self.common)))

    def files(self):
        out, size = [], 0
        for need in self.needs:
            for base, dirs, files in os.walk(need):
                dirs[:] = sorted(d for d in dirs if d not in SKIP and not os.path.islink(os.path.join(base, d))
                                 and not os.path.isfile(os.path.join(base, d, "CACHEDIR.TAG")))
                for f in files:
                    full = os.path.join(base, f)
                    if os.path.isfile(full):
                        size += os.path.getsize(full)
                        out.append(full)
                if size > MOST_BYTES or len(out) > MOST_FILES:
                    raise No("the crate and its workspace are too large to copy")
        return out

    def sync(self, copy, changed):
        """The copy is made equal to the project, with `changed` {path: text} in place of those files. A file is written only
        when its bytes differ, so its time says when it changed and cargo builds it again exactly then."""
        want = {}
        for full in self.all:
            to = self.inside(full, copy)
            want[to] = changed[full].encode() if full in changed else None
            if want[to] is None:
                with open(full, "rb") as fh:
                    want[to] = fh.read()
        for full, text in changed.items():
            want[self.inside(full, copy)] = text.encode()
        keep = os.path.join(self.inside(self.top, copy), "Cargo.lock")
        for base, dirs, files in os.walk(copy):
            for f in files:
                full = os.path.join(base, f)
                if full not in want and full != keep:
                    os.unlink(full)
        for to, data in want.items():
            if to == keep and self.no_lock:
                continue
            try:
                with open(to, "rb") as fh:
                    if fh.read() == data:
                        continue
            except OSError:
                os.makedirs(os.path.dirname(to), exist_ok=True)
            if os.path.islink(to):
                os.unlink(to)
            with open(to, "wb") as fh:
                fh.write(data)

    def run(self, args, seconds, cwd=None, env=None):
        try:
            r = procs.call(args, seconds, text=True, errors="replace", cwd=cwd or self.inside(self.root), env=env or self.env)
        except subprocess.TimeoutExpired:
            return None, "time limit"
        except OSError as e:
            return None, str(e)
        return r.returncode, r.stdout + "\n" + r.stderr

    def prepare(self):
        """The copy with manifests that can be built offline."""
        self.all, self.texts = self.files(), {}
        have = host_cfg(self.env)
        arch = next((x.split('"')[1] for x in have if x.startswith("target_arch=")), "")
        self.no_lock, self.manifests = False, {}
        tomls = {f: load(f) for f in self.all if os.path.basename(f) == "Cargo.toml" and not re.search(
            r"/(tests?|fixtures?|testdata|templates?)/", f[len(self.common):])}
        for path_, t in tomls.items():
            if "kani" in (t.get("dependencies") or {}):
                raise No("the crate depends on a crate with the name kani")
        triple = None
        if arch:
            triple = next((x for x in tomls.get(os.path.join(self.root, "Cargo.toml"), {}).get("target", {}) if x.startswith(arch) and not x.startswith("cfg")), arch)
        locked = os.path.isfile(os.path.join(self.top, "Cargo.lock"))
        why = ""
        for optional, no_lock in ((False, False), (True, False)) + (((False, True), (True, True)) if locked else ()):
            self.no_lock = no_lock
            self.manifests = {f: toml(slim(t, have, triple, optional, self.features)) for f, t in tomls.items()}
            top = os.path.join(self.top, "Cargo.toml")
            self.manifests[top] += "\n[profile.dev]\ndebug-assertions = true\noverflow-checks = true\n"
            for f in self.all:          # the project's own code for Kani is taken out: see rust_builds
                if f.endswith(".rs"):
                    try:
                        text = self.text(f)
                    except (OSError, UnicodeDecodeError):
                        continue
                    if "kani" in text:
                        self.manifests[f] = text
            if no_lock or not locked:
                try:
                    os.unlink(os.path.join(self.inside(self.top), "Cargo.lock"))
                except OSError:
                    pass
            self.sync(self.copy, self.manifests)
            cargo = backends.find_tool("cargo")
            if not cargo:
                raise No("cargo is not installed")
            code, out = self.run([cargo, "metadata", "--format-version", "1", "--offline"], 60)
            if code == 0:
                break
            why = why or out
        else:
            m = re.search(r"error: (.*(?:\n(?!\s*$).*){0,3})", why)
            raise No("the crate cannot be built offline: %s" % re.sub(r"\s+", " ", m[1] if m else why)[:200])
        feats, todo = self.manifest.get("features") or {}, ["default"] + self.features
        self.on = set()
        while todo:
            f = todo.pop()
            if f not in self.on:
                self.on.add(f)
                todo += [x for x in feats.get(f, []) if ":" not in x and "/" not in x]
        if no_lock:
            self.capped.append("other versions of its dependencies than Cargo.lock names were used, as those are not on this machine")
        try:
            meta = json.loads(next(x for x in out.split("\n") if x.startswith("{")))
        except (StopIteration, ValueError):
            raise No("cargo's description of the crate could not be read")
        self.meta = meta
        here = os.path.realpath(os.path.join(self.inside(self.root), "Cargo.toml"))
        self.pkg = next((p for p in meta["packages"] if os.path.realpath(p["manifest_path"]) == here), None)
        if self.pkg is None:
            raise No("cargo does not list the crate")
        mine = os.path.realpath(self.copy)
        self.locals = [os.path.join(self.common, os.path.relpath(os.path.realpath(os.path.dirname(p["manifest_path"])), mine))
                       for p in meta["packages"] if p is not self.pkg and os.path.realpath(p["manifest_path"]).startswith(mine)
                       and p["id"] in {n["id"] for n in (meta.get("resolve") or {}).get("nodes", [])}]
        self.target()

    def target(self):
        """The library or program that the file is part of, with the module path of every file of it."""
        copy = os.path.realpath(self.copy)
        found = None
        order = sorted(self.pkg["targets"], key=lambda t: "lib" not in t["kind"] and "rlib" not in t["kind"])
        for t in order:
            if not set(t["kind"]) & {"lib", "rlib", "dylib", "cdylib", "staticlib", "proc-macro", "bin"}:
                continue
            root = os.path.join(self.common, os.path.relpath(os.path.realpath(t["src_path"]), copy))
            tree = self.tree(root)
            if self.path in tree:
                found = t, root, tree
                break
        if not found:
            raise No("the file is not part of the library or a program of its crate")
        t, self.start, self.modules = found
        if "proc-macro" in t["kind"]:
            raise No("the crate is a procedural macro")
        self.lib = "bin" not in t["kind"]
        self.name = t["name"].replace("-", "_")
        self.pick = ["--lib"] if self.lib else ["--bin", t["name"]]
        self.edition = t.get("edition", "2015")

    def debug_matters(self):
        """Whether any package of the build speaks of debug assertions."""
        copy = os.path.realpath(self.copy)
        for p in self.meta["packages"]:
            home = os.path.realpath(os.path.dirname(p["manifest_path"]))
            for full in glob.glob(os.path.join(glob.escape(home), "**", "*.rs"), recursive=True):
                with open(full, encoding="utf-8", errors="replace") as fh:
                    if "debug_assert" in fh.read():
                        return True
        return False

    def user_build(self):
        """What the build scripts switch on in a build by the user's own compiler, or None."""
        copy = os.path.join(self.home, "plain")
        self.sync(copy, self.manifests)
        self.same_lock(copy)
        args = [backends.find_tool("cargo"), "build", "--offline", "--target-dir", os.path.join(self.home, "target-plain")] + self.pick + (
            ["--features", ",".join(self.features)] if self.features else [])
        code, out = self.run(args, REAL, self.inside(self.root, copy))
        return rust_builds.switched(os.path.join(self.home, "target-plain")) if code == 0 else None

    def same_lock(self, copy):
        locks = [os.path.join(self.inside(self.top, x), "Cargo.lock") for x in (self.copy, copy)]
        if os.path.isfile(locks[0]):
            shutil.copyfile(locks[0], locks[1])

    def behind(self, wanted, res):
        """[(functions, features)] for functions that this build left out and named features would bring in."""
        by = collections.defaultdict(list)
        known = self.manifest.get("features") or {}
        fns = {f.id: f for f in read(self.text(self.path))[0]} if getattr(self, "start", None) else {}
        for n, r in res.items():
            if n in fns and "not part of this build" in r["reason"]:
                gates = [a for a in fns[n].attrs + self.gates.get(self.path, []) if re.match(r"#\[\s*cfg\b", a)]
                feats = tuple(dict.fromkeys(f for a in gates for f in re.findall(r'feature\s*=\s*"([^"]+)"', a) if f in known and "not" not in a))
                if feats:
                    by[feats].append(n)
        return [(names, list(feats)) for feats, names in by.items()]

    def text(self, full):
        if full not in self.texts:
            with open(full, encoding="utf-8") as fh:
                self.texts[full] = rust_builds.without_kani(fh.read())
        return self.texts[full]

    def tree(self, root):
        """{file: module path} of a target, by its `mod` lines."""
        out, todo, self.gates = {}, [(root, (), True, [])], {}
        while todo:
            full, mod, top, gates = todo.pop()
            full = os.path.realpath(full)
            if full in out or not os.path.isfile(full):
                continue
            out[full], self.gates[full] = mod, gates
            try:
                mods = read(self.text(full))[2]
            except (OSError, UnicodeDecodeError):
                continue
            base = os.path.dirname(full)
            if not top and os.path.basename(full) != "mod.rs":
                base = os.path.join(base, os.path.splitext(os.path.basename(full))[0])
            for inner, name, attrs in mods:
                if any(test_only(a) for a in attrs):
                    continue
                name = name.replace("r#", "")
                given = next((m[1] for a in attrs for m in [re.search(r'\bpath\s*=\s*"([^"]+)"', a)] if m), None)
                if given:
                    where = os.path.join(base, *inner) if inner else os.path.dirname(full)
                    options = [os.path.join(where, given)]
                else:
                    where = os.path.join(base, *inner)
                    options = [os.path.join(where, name + ".rs"), os.path.join(where, name, "mod.rs")]
                for o in options:
                    # a file can be declared twice, once for each setting of a feature: the one of this build counts
                    off = any(rust_builds.holds(p, False, self) is False for a in attrs for _, _, p, rest in rust_builds.predicates(a) if not rest)
                    todo.insert(0 if off else len(todo), (o, mod + inner + (name,), False, gates + attrs))
        return out


# ---------------------------------------------------------------- values of the crate's own types

def cfgs(attrs):
    return " ".join(a for a in attrs if re.match(r"#\[\s*cfg\s*\(", a))


class Types:
    """How each struct and enum of the crate is made; `snippet` gives the text that goes behind its definition."""

    def __init__(self, crate):
        self.crate, self.kinds, self.ctors, self.state = crate, {}, collections.defaultdict(list), {}
        self.implementors = collections.defaultdict(list)
        for full, mod in crate.modules.items():
            try:
                fns, kinds, _, impls = read(crate.text(full))
            except (OSError, UnicodeDecodeError):
                continue
            for k in kinds:
                if not any(test_only(a) for a in k.attrs):
                    self.kinds["::".join(mod + k.mod + (k.name,))] = (full, k)
            for f in fns:
                if f.owner and f.trait in (None, "Default") and not f.test:
                    self.ctors[re.sub(r"<.*", "", f.owner).split("::")[-1].strip()].append(("::".join(mod + f.mod), f))
            for trait, kind, inner, node in impls:
                if "<" not in kind and re.fullmatch(r"[\w:]+", kind):
                    self.implementors[re.sub(r"<.*", "", trait).split("::")[-1]].append(
                        kind if kind in ("u8", "u16", "u32", "u64", "i32", "usize", "bool", "char", "str", "String") else
                        "::".join(("crate",) + mod + inner + (kind,)))
        self.names = collections.defaultdict(set)
        for key, (_, k) in self.kinds.items():
            self.names[k.name].add(key)
        uses = {key: {self.named(w, key.rpartition("::")[0]) for w in re.findall(r"\w+", tx(k.node.child_by_field_name("body")))} - {None}
                for key, (_, k) in self.kinds.items()}
        self.endless = set()
        for key in uses:            # a type that holds itself has no largest value
            seen, todo = set(), list(uses[key])
            while todo:
                x = todo.pop()
                if x not in seen:
                    seen.add(x)
                    todo += uses[x]
            if key in seen:
                self.endless.add(key)
        for key in self.kinds:
            self.state[key] = 0 if key not in self.endless else 1

    def named(self, name, mod):
        """The type of the crate that a name means in a module, where that is plain; a cycle missed here is found by the compiler."""
        keys = self.names.get(name, ())
        here = "%s::%s" % (mod, name) if mod else name
        return here if here in keys else next(iter(keys)) if len(keys) == 1 else None

    def prefer_constructors(self):
        some = [key for key, (_, k) in self.kinds.items() if self.state[key] == 0 and self.private(k) and self.makers(key)]
        self.state.update((key, 1) for key in some)
        return bool(some)

    def next(self, key):
        """Another way to make it; False when there is none left."""
        self.state[key] += 1
        return self.state[key] <= len(self.makers(key)) + 1

    @staticmethod
    def private(k):
        body = k.node.child_by_field_name("body")
        if k.node.type == "enum_item" or body is None:
            return False
        if body.type == "field_declaration_list":
            return any(c.type == "field_declaration" and not any(tx(x) == "pub" for x in c.children) for c in body.named_children)
        text = split(one_line(tx(body))[1:-1])
        return any(not re.match(r"(#\[[^\]]*\]\s*)*pub\s+(?!\()", x) for x in text)

    def makers(self, key):
        full, k = self.kinds[key]
        out = []
        for mod, f in self.ctors.get(k.name, []):
            if self.named(k.name, mod) != key:
                continue
            ret = re.sub(r"\s", "", one_line(tx(f.node.child_by_field_name("return_type"))))
            own = r"(Self|%s(<.*>)?)" % k.name
            params = f.node.child_by_field_name("parameters")
            if any(c.type == "self_parameter" for c in params.children) or tx(f.node.child_by_field_name("type_parameters")) or not re.fullmatch(
                    r"%s|(\w+::)*(Option|Result)<%s(,.*)?>|(\w+::)*Result<%s>" % (own, own, own), ret):
                continue
            if any(c.type == "function_modifiers" and re.search(r"unsafe|async", tx(c)) for c in f.node.children):
                continue
            out.append((f, ret))
        return sorted(out, key=lambda x: (x[0].name == "default", len(x[0].node.child_by_field_name("parameters").named_children), x[0].line))

    def head(self, k, more=()):
        lives, types, consts, where = generics(k.node)
        given = ["%s: %s + 'static%s" % (n, ANY, " + " + still(b) if b else "") for n, b in types] + ["const %s: %s" % c for c in consts]
        args = ["'static"] * len(lives) + [n for n, _ in types] + [n for n, _ in consts]
        bounds = [still(where)] if where else []
        bounds += ["%s: %s" % (m, ANY) for m in dict.fromkeys(more)]
        return "%s impl%s %s for %s%s%s" % (cfgs(k.attrs), "<%s>" % ", ".join(given) if given else "", ANY, k.name,
                                            "<%s>" % ", ".join(args) if args else "", " where " + ", ".join(bounds) if bounds else "")

    @staticmethod
    def fields(body):
        """[(cfg, name or None, type)] of a list of fields."""
        if body is None:
            return []
        if body.type == "field_declaration_list":
            out, marks = [], []
            for c in body.named_children:
                if c.type == "attribute_item":
                    marks.append(one_line(tx(c)))
                elif c.type == "field_declaration":
                    out.append((cfgs(marks), tx(c.child_by_field_name("name")), with_life(one_line(tx(c.child_by_field_name("type"))))))
                    marks = []
            return out
        out = []
        for x in split(one_line(tx(body))[1:-1]):
            marks = re.findall(r"#\[[^\]]*\]", x)
            out.append((cfgs(marks), None, with_life(re.sub(r"^\s*(#\[[^\]]*\]\s*)*(pub(\s*\([^)]*\))?\s+)?", "", x))))
        return out

    @staticmethod
    def literal(name, body):
        """The value with every field made, and the types it needs."""
        fields = Types.fields(body)
        made = lambda t: "<%s as %s>::ap_any()" % (t, ANY)
        if body is None:
            return name, fields
        if body.type == "field_declaration_list":
            return "%s { %s }" % (name, " ".join("%s %s: %s," % (c, n, made(t)) for c, n, t in fields)), fields
        return "%s(%s)" % (name, " ".join("%s %s," % (c, made(t)) for c, _, t in fields)), fields

    def snippet(self, key):
        full, k = self.kinds[key]
        how = self.state[key]
        body = k.node.child_by_field_name("body")
        makers = self.makers(key)
        if how == 0:
            if k.node.type == "struct_item":
                value, fields = self.literal("Self" if body is None or body.type == "field_declaration_list" else k.name, body)
                if body is None:
                    value = k.name
            else:
                arms, fields, n, marks = [], [], 0, []
                for v in body.named_children:
                    if v.type == "attribute_item":
                        marks.append(one_line(tx(v)))
                    elif v.type == "enum_variant":
                        text, more = self.literal("%s::%s" % (k.name, tx(v.child_by_field_name("name"))), v.child_by_field_name("body"))
                        gate = cfgs(marks)
                        arms.append("%s %du16 => %s," % (gate, n, text))
                        fields += [(gate or c, a, t) for c, a, t in more]
                        n, marks = n + 1, []
                if not n:
                    return None
                value = "match <u16 as %s>::ap_any() { %s _ => crate::ap_support::ap_never() }" % (ANY, " ".join(arms))
                value = value.replace("<u16 as", "<::core::primitive::u16 as" if self.crate.edition != "2015" else "<u16 as")
            level = " ".join("%s { ap_l |= <%s as %s>::L; }" % (c, t, ANY) for c, _, t in fields)
            return "%s { const L: u32 = { let mut ap_l = %d; %s ap_l }; fn ap_any() -> Self { %s } }" % (
                self.head(k, [t for c, _, t in fields if not c]), PRIVATE if self.private(k) else 0, level, value)
        if how <= len(makers):
            f, ret = makers[how - 1]
            args = []
            for p in f.node.child_by_field_name("parameters").named_children:
                if p.type == "parameter":
                    args.append(with_life(one_line(tx(p.child_by_field_name("type")))))
            if any(re.search(r"\b(impl|dyn|Self)\b", a) for a in args):
                args = [re.sub(r"\bSelf\b", k.name, a) for a in args]
            call = "%s(%s)" % ("Self::" + f.name if f.trait is None else "<Self as %s>::%s" % (
                "crate::ap_support::aps::default::Default", f.name), ", ".join("<%s as %s>::ap_any()" % (a, ANY) for a in args))
            if re.match(r"(\w+::)*Option<", ret):
                call = "match %s { Some(ap_x) => ap_x, None => crate::ap_support::ap_never() }" % call
            elif re.match(r"(\w+::)*Result<", ret):
                call = "match %s { Ok(ap_x) => ap_x, Err(_) => crate::ap_support::ap_never() }" % call
            level = " ".join("| <%s as %s>::L" % (a, ANY) for a in args)
            return "%s { const L: u32 = 4 %s; fn ap_any() -> Self { %s } }" % (self.head(k, args), level, call)
        if how == len(makers) + 1 and not generics(k.node)[1]:
            return "%s { const L: u32 = 5; fn ap_any() -> Self { %s } }" % (self.head(k), BY)
        return None


BY = ("{ use crate::ap_support::{ApBy0, ApBy1, ApBy2, ApBy3, ApBy4, ApBy5}; "
      "(&&&&&&crate::ap_support::ApBy::<Self>(crate::ap_support::aps::marker::PhantomData)).ap_mk() }")
BY_SMALL = BY.replace("(&&&&&&", "(&&&&&&&").replace("ApBy5}", "ApBy5, ApBy6}")       # its default, where it has one


# ---------------------------------------------------------------- one harness

PLAIN = ["u8", "u32", "i32", "usize", "u64", "&'static str", "&'static [u8]", "crate::ap_support::aps::string::String",
         "crate::ap_support::aps::vec::Vec<u8>", "()", "f64"]
STD = "crate::ap_support::aps::"
BY_BOUND = [(r"\bAsRef\s*<\s*str\s*>|\bInto\s*<\s*(\w+::)*String\s*>|\bToString\b|\bDisplay\b|\bInto\s*<\s*(\w+::)*Cow\b|\bBorrow\s*<\s*str\s*>", "&'static str"),
            (r"\bAsRef\s*<\s*\[\s*u8\s*\]\s*>|\bRead\b|\bBufRead\b|\bBuf\b", "&'static [u8]"),
            (r"\bInto\s*<\s*(\w+::)*Vec\s*<\s*u8\s*>\s*>|\bBufMut\b|\bio\s*::\s*Write\b|\bExtend\s*<\s*&?\s*u8\s*>|\bAsMut\s*<\s*\[\s*u8\s*\]\s*>", STD + "vec::Vec<u8>"),
            (r"\bWrite\b", STD + "string::String"), (r"\bWrite\b", STD + "vec::Vec<u8>"),
            (r"\bBuildHasher\b", STD + "collections::hash_map::RandomState"), (r"\bHasher\b", STD + "collections::hash_map::DefaultHasher"),
            (r"\bAsRef\s*<\s*(\w+::)*Path\s*>", "&'static " + STD + "path::Path"), (r"\bError\b", STD + "fmt::Error"),
            (r"\bRangeBounds\b", STD + "ops::Range<usize>")]


def instances(bounds, types):
    """Types to try for a type parameter with these bounds, the likeliest first."""
    out = []
    m = re.search(r"\bFn(?:Once|Mut)?\s*\(", bounds)
    if m:
        k, depth = m.end(), 1
        while k < len(bounds) and depth:
            depth += (bounds[k] == "(") - (bounds[k] == ")")
            k += 1
        ret = re.match(r"\s*->\s*(.*)", bounds[k:])
        return ["fn(%s)%s" % (still(bounds[m.end():k - 1]), " -> " + still(split(ret[1], "+")[0]) if ret else "")]
    m = re.search(r"\b(?:Into|Double(?:Ended))?Iterator\s*<\s*Item\s*=\s*(.*)>|\bIntoIterator\s*<\s*Item\s*=\s*(.*)>", bounds)
    if m:
        return [STD + "vec::IntoIter<%s>" % still(split((m[1] or m[2]).strip())[0])]
    for part in split(bounds, "+"):
        name = re.sub(r"<.*", "", part).split("::")[-1].strip("? ")
        out += types.implementors.get(name, [])[:4]
        m = re.match(r"(?:\w+::)*Into\s*<(.*)>$", part)
        if m:
            out.append(still(m[1]))
    out += [t for rx, t in BY_BOUND if re.search(rx, bounds)]
    return list(dict.fromkeys(out + PLAIN))


class Slices(translate.Rust):
    """The shared Rust target, and slices of numbers or bools: their length, their elements and ranges over them. A read
    outside a slice stops the run in `anyproof_at`, which is never a pass."""

    def __init__(self, params, ret, sized):
        super().__init__(params, ret)
        self.sized, self.bound = sized, {}

    def slice(self, n):
        if isinstance(n, ast.Name) and n.id in self.sized and n.id not in self.bound:
            return self.sized[n.id]
        raise translate.Untranslatable("not available for this tool: a length or an element of something that is not a slice parameter")

    def name(self, ident):
        if ident in self.bound:
            return self.bound[ident][0], "int", self.bound[ident][1]
        return super().name(ident)

    def go(self, n):
        if isinstance(n, ast.Subscript):
            view, elem = self.slice(n.value)[:2]
            i, _ = self.want(n.slice, "int")
            if elem is None:
                raise translate.Untranslatable("a character of a text")
            t = "anyproof_at(%s, %s as i128)" % (view, i)
            return (t, "bool", 1) if elem.kind == "bool" else self.fit("(%s as %s)" % (t, self.ity), elem.width + 1)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            f, a = n.func.id, n.args
            if f == "len" and len(a) == 1:
                return self.fit("(anyproof_len(%s) as %s)" % (self.slice(a[0])[0], self.ity), 65)
            if f == "old" and len(a) == 1 and any(isinstance(x, ast.Name) and self.sized.get(x.id, (0, 0, False))[2] for x in ast.walk(a[0])):
                raise translate.Untranslatable("old() of a slice that the function can change")
            if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
                (lo, bl), (hi, bh), v = self.want(a[1], "int"), self.want(a[2], "int"), a[0].id
                k, bits, before = len(self.bound), max(bl, bh) + 1, self.bound.get(v)
                self.fit("", bits)
                q = "ap_q%d_%d" % (k, n.col_offset)
                self.bound[v] = q, bits
                inner = self.want(a[3], "bool")[0]
                self.bound.pop(v)
                if before:
                    self.bound[v] = before
                every = f == "forall"
                return ("({ let ap_e: %s = %s; let mut %s: %s = %s; let mut ap_r = %s; while %s < ap_e { if %s%s { ap_r = %s; break; } %s += 1; } ap_r })" % (
                    self.ity, hi, q, self.ity, lo, "true" if every else "false", q, "!" if every else "", "(%s)" % inner,
                    "false" if every else "true", q)), "bool", 1
        return super().go(n)


class Slices64(Slices):
    ity, limit = "i64", 62


def stated(spec, params, ret, sized):
    """(requires, ensures) in Rust, each in 64 bits where its terms fit and in 128 otherwise."""
    def one(c):
        try:
            return Slices64(params, ret, sized).clause(c)
        except translate.Untranslatable:
            return Slices(params, ret, sized).clause(c)
    return [one(c) for c in spec.get("requires", [])], [one(c) for c in spec.get("ensures", [])]


def harness(f, types, spec, k, real=False):
    """[(text, limits)] of the harness for one function, one for each choice of its type parameters; or No."""
    node = f.node
    if f.trait == "?":
        raise No("a default method of a trait, which has no type of its own")
    mods = next((tx(c) for c in node.children if c.type == "function_modifiers"), "")
    if re.search(r"\basync\b", mods):
        raise No("an async function")
    unsafe = bool(re.search(r"\bunsafe\b", mods))
    gen = [generics(f.impl)] if f.impl is not None else []
    gen.append(generics(node))
    kinds = [t for g in gen for t in g[1]]
    consts = [c for g in gen for c in g[2]]
    extra = []

    def typed(n):
        """A type as text that means the same inside the harness; `impl` and `dyn` become a chosen type."""
        cuts = []

        def walk(x):
            if x.type in ("abstract_type", "dynamic_type"):
                name = "ApImpl%d" % len(extra)
                extra.append([name, re.sub(r"^(impl|dyn)\s+", "", one_line(tx(x)))])
                cuts.append((x.start_byte - n.start_byte, x.end_byte - n.start_byte, name))
                return
            for c in x.children:
                walk(c)
        walk(n)
        raw = n.text
        for a, b, name in reversed(cuts):
            raw = raw[:a] + name.encode() + raw[b:]
        return own(one_line(raw.decode("utf-8", "replace")))

    def own(text):
        if f.owner:
            me = "(%s)" % f.owner if f.owner.startswith("&") else f.owner
            text = re.sub(r"\bSelf\s*::\s*(\w+)", lambda m: "<%s as %s>::%s" % (f.owner, f.trait, m[1]) if f.trait else "<%s>::%s" % (f.owner, m[1]), text)
            text = re.sub(r"\bSelf\b", lambda m: me, text)
        return still(text)
    params, formatter = [], None
    for p in node.child_by_field_name("parameters").named_children:
        if p.type == "self_parameter":
            t = one_line(tx(p))
            borrow = "&'static mut " if re.match(r"&.*\bmut\b", t) else "&'static " if t.startswith("&") else ""
            me = "(%s)" % f.owner if borrow and re.match(r"dyn\b", f.owner) else f.owner
            params.append(("self", borrow + still(me)))
        elif p.type == "parameter":
            t = typed(p.child_by_field_name("type"))
            if re.fullmatch(r"&(\s*'\w+)?\s*mut\s+(\w+\s*::\s*)*Formatter\s*(<[^>]*>)?", t) and formatter is None:
                formatter = len(params)
            if "*const " in t or "*mut " in t:
                raise No("a raw pointer as a parameter")
            pat = p.child_by_field_name("pattern")
            params.append((tx(pat) if pat is not None and pat.type == "identifier" else "_", t))
        elif p.type not in ("attribute_item", "line_comment", "block_comment"):
            raise No("a parameter of a form that is not handled")
    spec = spec or {}
    clauses = [c for k2 in ("requires", "ensures") for c in spec.get(k2, [])]
    names, ret, sized = {}, None, {}
    if spec and (set(spec) - {"requires", "ensures"}):
        raise No("not a plain requires/ensures contract")
    rnode = node.child_by_field_name("return_type")
    if clauses:
        for name, t in params:
            if t in front_ts.R_TYPES and not any(t == x[0] for x in kinds):
                names[name] = front_ts.R_TYPES[t]
            m = re.fullmatch(r"&\s*(?:'\w+\s+)?(mut\s+)?(?:\[\s*(\w+)\s*\]|(str))", t)
            if m and name != "_" and not (m[3] and m[1]) and (m[3] or m[2] in front_ts.R_TYPES) and not any(x[0] in (m[2], m[3]) for x in kinds):
                sized[name] = "ap_s_%s" % name, None if m[3] else front_ts.R_TYPES[m[2]], bool(m[1]), m[2]
        ret = front_ts.VOID if rnode is None or tx(rnode) == "()" else front_ts.R_TYPES.get(tx(rnode).strip())
        if ret is None and any(re.search(r"\bresult\b", c) for c in clauses):
            raise No("the contract speaks about a result that is not an integer or a bool")
        try:
            req, ens = stated(spec, names, ret or front_ts.VOID, sized)
        except translate.Untranslatable as e:
            raise No("the contract cannot be stated exactly for Kani: %s" % e)
    else:
        req, ens = [], []
    S = "crate::ap_support"
    rows, args, kept = [], [], []
    for i, (name, t) in enumerate(params):
        if i == formatter:
            args.append("ap_f")
            continue
        var = name if name in names else "ap_a%d" % i
        rows.append("let %s: %s = <%s as %s>::ap_any();" % (var, t, t, ANY))
        if name in names:       # the clause was written over this very type
            rows.append("let _: &%s::aps::primitive::%s = &%s;" % (S, t, var))
        args.append("&mut *%s" % var if name in sized and sized[name][2] else var)
        if name in sized:
            kept.append((name, var))
    # what a clause reads of a slice: its elements when the clause is evaluated, so the last ones after the call
    views = ["let %s: &[%s] = %s;" % (sized[n][0], "%s::aps::primitive::%s" % (S, sized[n][3] or "u8"), "&*%s" % v if sized[n][3] else
                                      "%s::aps::primitive::str::as_bytes(%s)" % (S, v)) for n, v in kept]
    if clauses:
        rows.append("use %s::{anyproof_at, anyproof_len};" % S)
        rows.append("use %s::{anyproof_fdiv_i128, anyproof_fmod_i128, anyproof_fdiv_i64, anyproof_fmod_i64};" % S)
        rows += ["let _: %s::aps::primitive::%s = 0 as %s;" % (S, t, t) for t in ("i64", "i128")]
    if req:
        rows += ["%s::apk::assume({ %s %s });" % (S, " ".join(views), c) for c in req]
    level = "|".join(["0"] + ["<%s as %s>::L" % (t, ANY) for i, (_, t) in enumerate(params) if i != formatter] + (["16"] if formatter is not None else []))
    if real:
        rows += ["%s::aps::eprintln!(\"ANYPROOF value %s = {}\", { use %s::{ApShow0, ApShow1}; (&&%s::ApShow(&%s)).ap_text() });" % (
            S, params[i][0], S, S, a) for i, a in enumerate(args) if i != formatter]
        rows.append("%s::aps::eprintln!(\"ANYPROOF private {}\", (%s) & %d);" % (S, level, PRIVATE))
        rows.append("%s::aps::eprintln!(\"ANYPROOF call\");" % S)
    else:
        rows.append('%s::apk::cover(true, "anyproof requires");' % S)
        rows += ['%s::apk::cover((%s) & %d != 0, "anyproof limit %d");' % (S, level, b, b) for b in sorted(list(LIMITS) + [PRIVATE])]
    path = ("<%s as %s>::%s" % (still(f.owner), own(f.trait), f.name) if f.trait else "<%s>::%s" % (still(f.owner), f.name)) if f.owner else f.name
    mine = gen[-1]
    turbo = [n for n, _ in mine[1]] + [n for n, _ in mine[2]]
    call = "%s%s(%s)" % (path, "::<%s>" % ", ".join(turbo) if turbo else "", ", ".join(args))
    if unsafe:
        call = "unsafe { %s }" % call
    if formatter is not None:
        call = "%s::ap_format(|ap_f| %s)" % (S, call)
    rows.append("let result = %s;" % call)
    if any(re.search(r"\bresult\b", c) for c in clauses):
        rows.append("let _: &%s::aps::primitive::%s = &result;" % (S, tx(rnode).strip()))
    if real:
        rows.append("%s::aps::eprintln!(\"ANYPROOF returned\");" % S)
    else:
        rows.append('%s::apk::cover(true, "anyproof reachable");' % S)
    rows += ['%s::apk::assert({ %s %s }, "anyproof ensures %d");' % (S, " ".join(views), c, i) for i, c in enumerate(ens)]
    if ens and not real:        # a range longer than the bound is never evaluated to its end: then nothing was checked
        rows.append('%s::apk::cover(true, "anyproof judged");' % S)
    rows.append("%s::aps::mem::forget(result);" % S)
    # the type parameters: the likeliest choices for all of them together
    choices = [(n, instances(own(b), types)[:VARIANTS]) for n, b in kinds + extra]
    sets = sorted(itertools.product(*[range(len(c)) for _, c in choices][:4]), key=sum)[:VARIANTS]
    out = []
    for v, at in enumerate(sets):
        picked = [(n, c[at[i] if i < len(at) else 0]) for i, (n, c) in enumerate(choices)]
        local = ["type %s = %s;" % p for p in picked]
        local += ["const %s: %s = %s;" % (n, t, "true" if t == "bool" else "'a'" if t == "char" else "4") for n, t in consts]
        said = ["%s is %s" % (("the type for " + dict(map(tuple, extra))[n]) if n.startswith("ApImpl") else n, t.replace(STD, "").replace("'static ", "")) for n, t in picked]
        said += ["%s is 4" % n for n, _ in consts]
        name = "ap_h_%s_%d" % (k, v)
        if real:
            mark = "#[unsafe(no_mangle)]" if types.crate.edition >= "2024" else "#[no_mangle]"
            text = '%s %s %s pub extern "C" fn %s() { %s %s }' % (cfgs(f.attrs), LINT, mark, name, " ".join(local), " ".join(rows))
        else:
            text = "#[cfg(kani)] %s %s #[%s::apk::proof] fn %s() { %s %s }" % (cfgs(f.attrs), LINT, S, name, " ".join(local), " ".join(rows))
        out.append((name, text, said))
    return out, unsafe


# ---------------------------------------------------------------- the runs

class Snip:
    def __init__(self, full, at, text, key):
        self.full, self.at, self.text, self.key = full, at, text, key


def assemble(crate, snips, real=False):
    """{file: text} with everything written into it, and where each piece ended up: {file: [(line, first column, last column, key)]}."""
    files, spans = {}, {}
    by = collections.defaultdict(list)
    for s in snips:
        by[s.full].append(s)
    by[crate.start]
    for full, mine in by.items():
        raw, out, last, places = crate.text(full).encode(), "", 0, []
        for s in sorted(mine, key=lambda s: s.at):
            out += raw[last:s.at].decode()
            last = s.at
            lead = "\n" if s.at == len(raw) else " "
            out += lead
            places.append((out.count("\n") + 1, len(out) - out.rfind("\n"), len(s.text), s.key))
            out += s.text + (" " if s.at < len(raw) else "")
        out += raw[last:].decode()
        files[full] = out
        spans[full] = [(a, b, b + n, key) for a, b, n, key in places]
    root = files[crate.start]
    start = 1 if root.startswith("\ufeff") else 0
    top = "#![feature(trivial_bounds)] #![allow(trivial_bounds)] "
    if root[start:start + 2] == "#!" and root[start + 2:].lstrip()[:1] != "[":
        start = root.index("\n") + 1
    spans[crate.start] = [(a, b + (len(top) if a == root[:start].count("\n") + 1 else 0), c + (len(top) if a == root[:start].count("\n") + 1 else 0), k)
                          for a, b, c, k in spans[crate.start]]
    with open(SUPPORT, encoding="utf-8") as fh:
        support = fh.read()
    if crate.small:
        support = support.replace("pub const S: usize = 4;", "pub const S: usize = %d;" % SMALL)
    helpers = re.sub(r"(?m)^fn |(?<=\n)fn ", "pub fn ", translate.Rust.HELPERS) + (
        "pub fn anyproof_len<T>(a: &[T]) -> usize { a.len() }\n"
        "pub fn anyproof_at<T: Copy>(a: &[T], i: i128) -> T { if i < 0 { panic!(\"a clause reads before a slice\"); } a[i as usize] }\n")
    files[crate.start] = root[:start] + top + root[start:] + "\n%s %s #[doc(hidden)] pub mod ap_support {%s\n%s\n%s}\n" % (
        "" if real else "#[cfg(kani)]", LINT, REAL_APK if real else " pub extern crate kani as apk;", support, helpers)
    for full in crate.modules:      # lint levels change no code; those that would refuse the harness become warnings
        text = files.get(full) or crate.text(full)
        eased = re.sub(r"#!?\[[^\]]*\]", lambda m: re.sub(r"\b(forbid|deny)(?=\s*\()", lambda x: "warn".ljust(len(x[0])), m[0]), text)
        if eased != text or full in files:
            files[full] = eased
    return files, spans


ERROR = re.compile(r"^error(?:\[(E\d+)\])?: (.*)$", re.M)


def errors(out):
    """[(message, file, line, column, whole text)] of the compiler's errors."""
    found = list(ERROR.finditer(out))
    rows = []
    for m, n in zip(found, found[1:] + [None]):
        body = out[m.start():n.start() if n else len(out)]
        at = re.search(r"^\s*--> (.+?):(\d+):(\d+)$", body, re.M)
        if at:
            rows.append((m[2], at[1], int(at[2]), int(at[3]), body))
    return rows


def parse(out):
    """[(name, status, description, file, line, function)] of the checks Kani lists."""
    rows = []
    for m in re.finditer(r"^Check \d+: (.*)\n\s*- Status: (\w+)\n\s*- Description: \"(.*)\"\n(?:\s*- Location: (.*)\n)?", out, re.M):
        loc = re.match(r"(.*?):(\d+)(?::\d+)?(?: in function (.*))?$", m[4] or "")
        rows.append((m[1], m[2], m[3], loc[1] if loc else "", int(loc[2]) if loc else None, (loc[3] or "") if loc else (m[4] or "")))
    return rows


def refused(reason):
    return {"status": "inconclusive", "reason": "Kani was not asked: %s" % reason}


class Session:
    """Harnesses for functions of one file, built together."""

    def __init__(self, crate, wanted):
        self.crate, self.results, self.jobs, self.unsafe = crate, {}, {}, {}
        self.fns = {f.id: f for f in read(crate.text(crate.path))[0]}
        self.types = Types(crate)
        self.wanted = wanted
        self.foreign, self.said, self.dropped = {}, {}, {}
        mark = os.urandom(4).hex()          # no harness of an earlier run is taken for one of this run
        self.number = {name: "%s_%d" % (mark, n) for n, name in enumerate(wanted)}
        for name, spec in wanted.items():
            f = self.fns.get(name)
            try:
                if f is None:
                    raise No("the function was not found in the file")
                if f.test:
                    raise No("test code")
                variants, unsafe = harness(f, self.types, spec, self.number[name])
                self.jobs[name] = [v[0] for v in variants]
                self.unsafe[name] = unsafe
                self.said.update((v[0], v[2]) for v in variants)
            except No as e:
                self.results[name] = refused(e)

    def snips(self, only=None, real=False):
        out = []
        for key in self.types.kinds:
            full, k = self.types.kinds[key]
            text = self.types.snippet(key)
            if text:
                text = text.replace(BY, BY_SMALL) if self.crate.small else text
                out.append(Snip(full, k.end, text if real else "#[cfg(kani)] %s %s" % (LINT, text), ("type", key)))
        for t, state_ in self.foreign.items():
            if state_ == 0:
                out.append(Snip(self.crate.start, len(self.crate.text(self.crate.start).encode()),
                                "%simpl %s for %s { const L: u32 = 5; fn ap_any() -> Self { %s } }" % ("" if real else "#[cfg(kani)] ", ANY, t, BY_SMALL if self.crate.small else BY), ("foreign", t)))
        for name, left in self.jobs.items():
            if only is not None and name not in only:
                continue
            f = self.fns[name]
            for h, text, _ in harness(f, self.types, self.wanted[name], self.number[name], real)[0]:
                if h in left:
                    out.append(Snip(self.crate.path, f.end, text, ("fn", name, h)))
        return out

    def kani(self, seconds, *more):
        c = self.crate
        seconds = min(seconds, c.deadline - time.time())
        if seconds < 5:
            return None, "time limit"
        args = [c.exe, "kani", "--target-dir", os.path.join(c.home, "target")] + c.pick
        if c.features:
            args += ["--features", ",".join(c.features)]
        return c.run(args + list(more), seconds)

    def build(self):
        """Compiles, leaving out what the compiler does not accept, until the rest compiles. False with the reason set for
        every function when nothing can be done."""
        c = self.crate
        end = time.time() + int(c.options.get("build", BUILD))
        for turn in range(ROUNDS):
            if not any(self.jobs.values()):
                return False
            files, spans = assemble(c, self.snips())
            c.sync(c.copy, dict(c.manifests, **files))
            code, out = self.kani(max(5, end - time.time()), "--only-codegen")
            if code == 0:
                return True
            if code is None:
                return self.give_up("the build did not finish: %s" % out[:100])
            hit, rest = {}, []
            work = os.path.realpath(c.inside(c.root)), os.path.realpath(c.inside(c.top)), os.path.realpath(c.copy)
            for what, file, line, col, body in errors(out):
                key = None
                for base in work:
                    full = os.path.join(c.common, os.path.relpath(os.path.realpath(os.path.join(base, file)), os.path.realpath(c.copy)))
                    for a, b, e, k in spans.get(full, []):
                        if a == line and b <= col <= e:
                            key = k
                    if key:
                        break
                if key:
                    hit.setdefault(key, []).append((what, body))
                else:
                    rest.append((what, file, line))
            if not hit:
                m = ERROR.search(out)
                what = rest[0] if rest else (m[2] if m else out.strip()[-200:], "", 0)
                return self.give_up("the crate does not compile with Kani's compiler: %s%s" % (
                    what[0][:200], " (%s:%d)" % (what[1], what[2]) if what[1] else ""))
            self.repair(hit)
        return self.give_up("no form of the harness compiled in %d rounds" % ROUNDS)

    def repair(self, hit):
        self.moved = set()          # types whose maker changed in this round
        for key, found in hit.items():
            if key[0] == "type":
                if not self.types.next(key[1]):
                    self.types.state[key[1]] = 99
            elif key[0] == "foreign":
                self.foreign[key[1]] = 1
        lacking = {}
        for key, found in hit.items():
            if key[0] != "fn":
                continue
            only = all("ApAny` is not satisfied" in w for w, _ in found)
            missing = []
            for what, body in found:
                m = re.search(r"the trait bound `(.*): (?:\w+::)*ApAny` is not satisfied", what)
                if m:
                    missing.append((m[1], re.findall(r"required for `(.*?)` to implement", body)))
            lacking[key] = only, missing, found[0][0]
        for key, (only, missing, what) in lacking.items():
            _, name, h = key
            fixed = False
            if only:
                for t, chain in missing:
                    way = self.another_way(t, chain)
                    if not way:
                        fixed = False
                        break
                    fixed = True
            if fixed:
                continue
            self.jobs[name].remove(h)
            if missing:
                what = "no value can be made for the type %s" % still(missing[0][0]).replace("'static ", "")
            self.dropped[name] = what
            if not self.jobs[name]:
                self.results[name] = refused(self.dropped[name][:220] if missing else "the harness does not compile: %s" % self.dropped[name][:200])

    def another_way(self, t, chain):
        """Another maker for the missing type or for one that holds it. Asked by several harnesses in one round, the answer is one."""
        for x in [t] + chain:
            base = re.sub(r"<.*", "", x.lstrip("&").replace("'static ", "").replace("mut ", "").strip())
            key = base if base in self.types.kinds else None
            if key:
                if self.types.state[key] < 90 and (self.types.state[key] == 0 or self.types.snippet(key)):
                    if key in self.moved:
                        return True
                    if self.types.next(key) and self.types.snippet(key):
                        self.moved.add(key)
                        return True
                    self.types.state[key] = 99
                continue
            if re.fullmatch(r"(?:\w+::)+\w+(?:<.*>)?", still(x)) and not re.match(r"(std|core|alloc)::", x) and "::" in x and "_" != x:
                name = re.sub(r"'_\b", "'static", x)
                if self.foreign.get(name, 0) == 0:
                    if name in self.moved:
                        return True
                    if name not in self.foreign:
                        self.foreign[name] = 0
                        self.moved.add(name)
                        return True
        return False

    def give_up(self, why):
        for name, left in self.jobs.items():
            if name not in self.results:
                self.results[name] = {"status": "inconclusive", "reason": "Kani was not asked: " + why, "build": True}
        self.jobs = {}
        return False


def verdicts(session, names, unwind, seconds, more=()):
    """{function: Kani's text for its harness} of one run."""
    c = session.crate
    made = harnesses(session)
    paths = {made[session.jobs[n][0]][0]: n for n in names if session.jobs[n][0] in made}
    if not paths:
        return {n: None for n in names}, "no harnesses matched", 1
    folder = os.path.join(c.home, "target", "result_output_dir")
    shutil.rmtree(folder, ignore_errors=True)
    args = [x for p in paths for x in ("--harness", p)]
    code, out = session.kani(120 + (seconds + 5) * len(paths), "--exact", *args, "--default-unwind", str(unwind), "-Z", "unstable-options",
                             "--harness-timeout", "%ds" % seconds, "--output-into-files", *more)
    got = {n: None for n in names}
    for p, n in paths.items():
        try:
            with open(os.path.join(folder, p), encoding="utf-8", errors="replace") as fh:
                got[n] = fh.read()
        except OSError:
            got[n] = None
    return got, out, code


def harnesses(session):
    """{harness: (its full name, the program Kani made for it)} of the last build."""
    out = {}
    for m in glob.glob(os.path.join(session.crate.home, "target", "kani", "**", "*.kani-metadata.json"), recursive=True):
        try:
            with open(m, encoding="utf-8") as fh:
                for x in json.load(fh).get("proof_harnesses", []):
                    f = x["goto_file"].replace(".symtab.out", ".out")
                    h = x["pretty_name"].split("::")[-1]
                    if h not in out or os.path.isfile(f) and os.path.getmtime(m) > os.path.getmtime(out[h][2]):
                        out[h] = x["pretty_name"], f, m
        except (OSError, ValueError, KeyError):
            continue
    return out


def raw_bytes(v):
    """The bytes of a value in a trace, lowest first."""
    if "elements" in v:
        return b"".join(raw_bytes(e["value"]) for e in v["elements"])
    if "members" in v:
        return b"".join(raw_bytes(e["value"]) for e in v["members"])
    b = v.get("binary")
    return int(b, 2).to_bytes(len(b) // 8, "little") if b and len(b) % 8 == 0 else b"\0"


def values(session, name, check, unwind, seconds):
    """Kani's values for one failed check, as the bytes of every kani::any in order, or None."""
    exe = sorted(glob.glob(os.path.expanduser("~/.kani/kani-*/bin/cbmc")), key=os.path.getmtime)
    goto = harnesses(session).get(session.jobs[name][0], (None, None))[1]
    if not exe or not goto or not os.path.isfile(goto):
        return None
    code, out = session.crate.run([exe[-1], "--no-malloc-may-fail", "--no-undefined-shift-check", "--no-signed-overflow-check", "--nan-check",
                                   "--no-self-loops-to-assumptions", "--no-pointer-primitive-check", "--object-bits", "16", "--unwind", str(unwind),
                                   "--sat-solver", "cadical", "--property", check, "--trace", "--json-ui", goto], seconds)
    try:
        items = json.loads(out[:out.rindex("]") + 1])
    except ValueError:
        return None
    got = b""
    for p in next((x["result"] for x in items if isinstance(x, dict) and "result" in x), []):
        for s in p.get("trace") or []:
            if s.get("stepType") == "assignment" and s.get("lhs", "").startswith("goto_symex$$return_value") and re.search(r"any_raw_(internal|array)", s["lhs"]):
                got += raw_bytes(s.get("value") or {})
    return got.hex()


class Real:
    """The crate built by the user's own cargo, with the same harnesses reading Kani's values."""

    def __init__(self, session, names):
        self.session, self.ready, c = session, False, session.crate
        if not c.lib or not c.options.get("real", True):
            return
        copy = os.path.join(c.home, "real")
        files, _ = assemble(c, session.snips(names, real=True), real=True)
        hs = [session.jobs[n][0] for n in names]
        block = ("unsafe extern" if c.edition >= "2024" else "extern") + ' "C" { %s }' % " ".join("fn %s();" % h for h in hs)
        main = ("#![allow(warnings)] extern crate %s as ap_lib; %s fn main() { ap_lib::ap_support::ap_linked(); match std::env::args().nth(1).as_deref() { %s _ => {} } }" % (
            c.name, block, " ".join('Some("%s") => unsafe { %s() },' % (h, h) for h in hs)))
        files[c.start] = files[c.start].rstrip()[:-1] + " pub fn ap_linked() {} }\n"
        man = os.path.join(c.root, "Cargo.toml")
        manifest = dict(c.manifests)
        manifest[man] += '\n[[example]]\nname = "ap_real"\npath = "ap_real.rs"\n'
        files[os.path.join(c.root, "ap_real.rs")] = main
        c.sync(copy, dict(manifest, **files))
        c.same_lock(copy)
        env = dict(c.env, RUSTC_BOOTSTRAP=c.name)
        args = [backends.find_tool("cargo"), "build", "--offline", "--example", "ap_real", "--target-dir", os.path.join(c.home, "target-real"),
                "--message-format", "short"] + (["--features", ",".join(c.features)] if c.features else [])
        code, self.out = c.run(args, REAL, c.inside(c.root, copy), env)
        self.exe = os.path.join(c.home, "target-real", "debug", "examples", "ap_real")
        self.ready = code == 0 and os.path.isfile(self.exe)

    def run(self, name, data, seed=None):
        """(what the real function did, [values as text], whether a value has private fields filled in), or None."""
        if not self.ready:
            return None
        with tempfile.TemporaryDirectory() as d:
            env = dict(self.session.crate.env, ANYPROOF_VALUES=data, RUST_BACKTRACE="0")
            env.pop("ANYPROOF_SEED", None)
            if seed is not None:
                env["ANYPROOF_SEED"] = str(seed)
            code, out = self.session.crate.run([self.exe, self.session.jobs[name][0]], 2 if seed else 10, d, env)
        if code is None or "ANYPROOF call" not in out:
            return None
        shown = re.findall(r"^ANYPROOF value (\w+) = (.*)$", out, re.M)
        private = re.search(r"^ANYPROOF private (\d+)", out, re.M)
        after = out.split("ANYPROOF call", 1)[1]
        m = re.search(r"panicked at (.*?):(\d+):\d+:\n(.*)", after)
        broken = re.search(r"^ANYPROOF broken anyproof ensures (\d+)", after, re.M)
        what = None
        if broken and "ANYPROOF returned" in after:
            what = ("ensures", int(broken[1]))
        elif m and "ANYPROOF returned" not in after and "ap_support" not in after:
            what = ("panic", m[1], int(m[2]), m[3])
        return what, shown, bool(private and int(private[1]))


def judge(session, name, text, unwind, seconds):
    """A result from what Kani said about one harness; `whole` marks a run in which nothing was left out so far."""
    spec, h = session.wanted[name] or {}, session.jobs[name][0]
    checks = parse(text or "")
    if not checks or "VERIFICATION:-" not in text:
        if text and re.search(r"out of memory|std::bad_alloc|CBMC failed", text) and "timed out" not in text:
            return {"status": "inconclusive", "reason": "Kani's checker stopped without a result (memory or a fault of its own)"}
        return {"status": "inconclusive", "reason": "Kani did not finish within %d seconds" % seconds, "slow": True}
    covers = {c[2]: c[1] for c in checks if c[2].startswith("anyproof ") and not c[2].startswith("anyproof ensures")}
    if covers.get("anyproof requires") in ("UNSATISFIABLE", "UNREACHABLE"):
        return {"status": "inconclusive", "reason": "Kani found no input that meets the requires clauses" if spec.get("requires") else
                "Kani could make no input for this function"}
    # a cover is UNSATISFIABLE only in a run that was complete: elsewhere a limit counts when it was met, here unless it was excluded
    limit = lambda b: covers.get("anyproof limit %d" % b)
    limits = [b for b in list(LIMITS) + [PRIVATE] if (limit(b) == "SATISFIED" if "VERIFICATION:- FAILED" in text else limit(b) not in ("UNSATISFIABLE", "UNREACHABLE"))]
    assumed = [LIMITS[b].replace("at most 4", "at most %d" % SMALL) if session.crate.small else LIMITS[b] for b in limits if b != PRIVATE] + session.said.get(h, [])
    failed = [c for c in checks if c[1] == "FAILURE"]
    loops = [c for c in failed if re.search(r"\.(unwind|recursion)\b", c[0]) or c[2].startswith(("unwinding assertion", "recursion unwinding"))]
    blind = [c for c in failed if ".unsupported_construct" in c[0] or "is not currently supported by Kani" in c[2] or ".no-body" in c[0]
             or "undefined function should be unreachable" in c[2]]
    real = [c for c in failed if c not in loops and c not in blind]
    fails = []
    base = os.path.relpath(session.crate.path, session.crate.common)
    for c in real:
        what, where = c[2], c[5].split("::")[-1]
        if what.startswith("anyproof ensures "):
            what = "ensures clause violated: " + spec["ensures"][int(what.split()[-1])]
            line = session.fns[name].line
        elif where.startswith("ap_h_") or "anyproof_" in c[5]:
            return {"status": "inconclusive", "reason": "a clause of the contract itself fails to have a value: %s" % what}
        elif "ap_support" in c[5]:
            return {"status": "inconclusive", "reason": "Kani could not make the inputs: %s" % what}
        else:
            mine = base.endswith(c[3]) and bool(c[3])
            line = c[4] if mine else None
            if "Kani doesn't support message formatted at runtime" in what:
                what = "panic"
            if not mine:
                what += " in %s%s" % (c[5] or "other code", " (%s:%s)" % (c[3].split("/src/")[-1], c[4]) if c[3] else "")
        fails.append({"status": "potential_counterexample", "what": what[:200], "line": line, "inputs": None, "check": c[0],
                      "reason": "reported by Kani; not replayed by AnyProof"})
    out = {"assumed": assumed, "limits": limits, "bound": unwind}
    if fails:
        return dict(out, status="potential_counterexample", failures=fails[:12], reason="Kani reports a possible failure%s" % (
            ", given that " + "; ".join(assumed) if assumed else ""))
    if blind:
        what = re.sub(r"\s*(is not currently supported by Kani)?\. Please post.*", "", blind[0][2])
        return {"status": "inconclusive", "reason": "Kani reached something it does not support: %s" % what[:160], "unsupported": True}
    if covers.get("anyproof reachable") != "SATISFIED":
        return {"status": "inconclusive", "reason": "Kani found no input on which the function returns%s" % (
            " within %d loop iterations" % unwind if loops else "")}
    if covers.get("anyproof judged", "SATISFIED") != "SATISFIED":
        return {"status": "inconclusive", "reason": "Kani found no input on which the ensures clauses could be evaluated to their end within %d "
                                                    "loop iterations" % unwind}
    if not loops and "VERIFICATION:- SUCCESSFUL" not in text:
        return {"status": "inconclusive", "reason": "Kani's answer was not understood"}
    bad = [c for c in checks if c[1] not in ("SUCCESS", "UNREACHABLE", "SATISFIED", "UNSATISFIABLE") and not (loops and c[1] in ("UNDETERMINED", "FAILURE"))]
    if bad:
        return {"status": "inconclusive", "reason": "Kani left a check undetermined: %s" % bad[0][2][:120]}
    return dict(out, status="bounded_no_violation", cut=bool(loops), whole=not loops and not assumed)


def bounded(session, name, r, more=()):
    spec = session.wanted[name] or {}
    said = list(more) + r["assumed"]
    r["assumed"] = said
    # only limits on sizes, and no failure with values that this run did not make
    r["within"] = None if r.get("made") else backends.within(r["bound"], said)
    r["reason"] = "Kani found no %s in the function compiled in its crate, %s%s; this is not a proof" % (
        "violation of the contract, panic, overflow or invalid access" if spec.get("ensures") else "panic, overflow or invalid access",
        "with loops followed for %d rounds only" % (r["bound"] - 1) if r.get("cut") else "and every loop ends within %d rounds" % r["bound"],
        ", given that " + "; ".join(said) if said else "")
    return r


def confirm(session, results, unwind, seconds):
    """Kani's failures are tried on the real function."""
    names = [n for n, r in results.items() if r["status"] == "potential_counterexample"]
    if not names:
        return
    todo = {}
    for n in names:
        for f in results[n]["failures"][:2]:
            data = values(session, n, f["check"], unwind, seconds)
            if data is not None:
                todo.setdefault(n, []).append((f, data))
    real = Real(session, list(todo)) if todo else None
    for n, tries in todo.items():
        for f, data in tries:
            got = real.run(n, data)
            if not got:
                continue
            what, shown, private = got
            f["values"] = {k: v[:300] for k, v in shown}
            if what is None:
                f["reason"] = "reported by Kani; the real function did not fail on the values of Kani's trace"
                continue
            text = "panicked: %s" % what[3] if what[0] == "panic" else "ensures clause violated: " + session.wanted[n]["ensures"][what[1]]
            shown_text = ", ".join("%s = %s" % (k, v[:80]) for k, v in shown)
            if private or session.unsafe.get(n):
                f["reason"] = "reported by Kani; the real function failed too (%s) on %s, but %s" % (
                    text, shown_text or "its call", "a value has private fields filled in one by one, and the crate may never make it" if private else
                    "the function is unsafe and its conditions are not stated")
                continue
            f.update(status="counterexample_confirmed", reason="Kani's values were run on the real function, which failed: %s" % text)
            if what[0] == "panic" and session.crate.path.endswith(what[1].split("/src/")[-1]):
                f["line"] = what[2]
            results[n].update(status="counterexample_confirmed", reason="the real function fails%s: %s" % (" on " + shown_text if shown_text else "", text))
            results[n]["failures"] = [f] + [x for x in results[n]["failures"] if x is not f]
            break


def harmless(text):
    """Whether a compiled program calls nothing outside Rust but for memory: no operating system, no C, no assembly. What
    Kani does not support stands in the text as such, and what the checker has a model for (`unlink` is one) as a call to a C name."""
    if not text or "END_FUNCTION" not in text:
        return False
    for m in re.finditer(r"([^\n]*)is not currently supported by Kani", text):
        if not re.search(r"\bcaller_location $|foreign \"Rust\" function `\w*(rust_begin_unwind|rust_alloc_error_handler)` $", m[1]):
            return False
    called = set(re.findall(r"^\s*CALL (?:[^\n]*? := )?([^\s(]+)\(", text, re.M))
    return all(re.match(r"\*|_R|_ZN|__rust_|__KANI_|__CPROVER_|(malloc|calloc|realloc|free|memcpy|memmove|memset|memcmp|strlen_ffi_shim)$", x) for x in called)


def by_chance(session, results):
    """What Kani leaves open is run on inputs made by chance, from the same input makers. This is testing: it can find a
    failure and proves nothing. Only a function whose whole program holds no call to the operating system or to C, by what
    Kani compiled, is run: with inputs made by chance, such a call could do anything."""
    c = session.crate
    names = []
    for n, r in results.items():
        if r["status"] in ("inconclusive", "bounded_no_violation", "potential_counterexample") and session.jobs.get(n) and not session.unsafe.get(n):
            if harmless(program(session, n)):
                names.append(n)
    if not names or c.small or not c.options.get("tests", True):
        return
    real = Real(session, names)
    if real.ready:          # the first start of a new program can take seconds (macOS looks it over)
        c.run([real.exe, "nothing"], 20)
    each = min(CHANCE, CHANCES / len(names))
    for n in names:
        end, count, hung = min(time.time() + each, c.deadline), 0, 0
        for seed in range(1, TRIES + 1) if real.ready else ():
            if time.time() > end or hung > 2:
                break
            before = time.time()
            got = real.run(n, "", seed)
            if not got:
                hung += time.time() - before > 1.9
                continue
            what, shown, private = got
            if what is None:
                count += 1
                continue
            if private:
                continue
            text = "panicked: %s" % what[3] if what[0] == "panic" else "ensures clause violated: " + session.wanted[n]["ensures"][what[1]]
            here = what[0] == "panic" and c.path.endswith(what[1].split("/src/")[-1])
            on = ", ".join("%s = %s" % (k, v[:80]) for k, v in shown)
            results[n].clear()
            results[n].update(status="counterexample_confirmed", reason="the real function fails%s: %s" % (" on " + on if on else "", text), failures=[{
                "what": what[3] if what[0] == "panic" else text, "line": what[2] if here else session.fns[n].line, "status": "counterexample_confirmed",
                "values": {k: v[:300] for k, v in shown}, "reason": "the real function was run on inputs made by chance, and failed: %s" % text}])
            break
        else:
            hung = 0
        if results[n]["status"] != "counterexample_confirmed" and count:
            results[n]["tests"] = {"inputs": count, "method": "inputs made by chance"}
            results[n]["reason"] += "; the real function did not fail on %d inputs made by chance, which is testing and no proof" % count


def check_many(path, wanted, options=None):
    """{function name, as `listed` gives it: result} for functions of one file; `wanted` is {name: contract or None}."""
    options = options or {}
    path = os.path.realpath(path)
    unwind, seconds = int(options.get("unwind") or UNWIND), int(options.get("timeout") or SECONDS)
    try:
        with Crate(path, options) as crate:
            crate.prepare()
            res = _check(crate, wanted, unwind, seconds)
            # code behind a feature that is off by default: the build that has it
            for names, feats in crate.behind(wanted, res):
                crate.features = feats
                crate.prepare()
                for n, r in _check(crate, {n: wanted[n] for n in names}, unwind, seconds).items():
                    res[n] = dict(r, reason="%s (built with the feature %s)" % (r["reason"], ", ".join(feats)))
            slow = {n: wanted[n] for n, r in res.items() if r.pop("slow", None)}
            if slow and not crate.features:
                crate.small = True
                for n, r in _check(crate, {n: w for n, w in slow.items() if res[n]["status"] == "inconclusive"}, min(unwind, 5), seconds).items():
                    if r["status"] != "inconclusive":
                        if res[n].get("tests"):
                            r["tests"] = res[n]["tests"]
                        res[n] = r
            return res
    except No as e:
        return {n: dict(refused(e), build="cannot be built offline" in str(e)) for n in wanted}
    except (OSError, UnicodeDecodeError) as e:
        return {n: refused("%s: %s" % (type(e).__name__, str(e)[:120])) for n in wanted}


def _check(crate, wanted, unwind, seconds):
    s = Session(crate, wanted)
    if not s.build():
        return s.results
    names = [n for n, left in s.jobs.items() if left and n not in s.results]
    got, out, code = verdicts(s, names, unwind, seconds)
    made, why = harnesses(s), ERROR.search(out)
    for n in names:
        if s.jobs[n][0] not in made:
            s.results[n] = refused("the function is not part of this build of the crate (cfg or features)")
        elif got[n] is None and "Verification failed" not in out and "successfully verified" not in out:
            s.results[n] = refused("Kani could not run: %s" % (why[2][:160] if why else out.strip()[-160:]))
    names = [n for n in names if n not in s.results]
    res = {n: judge(s, n, got[n], unwind, seconds) for n in names}
    confirm(s, res, unwind, seconds)
    steady(s, res)
    why = proofs(s, res, unwind, seconds)
    for n, r in res.items():
        if r["status"] == "tool_proved":
            r.update(trust=TRUST, reason="Kani checked every input of the function compiled in its crate, and every loop ends within %d rounds" % unwind,
                     claim="%sno panic, overflow or invalid memory access, for every input%s" % (
                         "the contract, translated to Rust, and " if (wanted[n] or {}).get("ensures") else "",
                         " that meets the requires clauses" if (wanted[n] or {}).get("requires") else ""))
        elif r["status"] == "bounded_no_violation":
            bounded(s, n, r, [why[n]] if why.get(n) else [])
    constructed(s, res, unwind, seconds)
    released(s, res, unwind, seconds)
    by_chance(s, res)
    for n, r in res.items():
        if r["status"] == "potential_counterexample" and s.unsafe.get(n) and not (wanted[n] or {}).get("requires"):
            r.update(status="inconclusive", reason="Kani reports a possible failure, but the function is unsafe and the conditions its callers must "
                                                   "keep are not stated: %s" % r["failures"][0]["what"])
        if r["status"] == "potential_counterexample" and PRIVATE in r.get("limits", ()):
            r["reason"] += "; a value had its private fields filled in one by one, and the crate may never make it"
        for k in ("whole", "cut", "limits", "made"):
            r.pop(k, None)
        for f in r.get("failures", []):
            f.pop("check", None)
    s.results.update(res)
    return s.results


def program(session, name):
    """The program Kani made for a harness, as text, or None."""
    exe = sorted(glob.glob(os.path.expanduser("~/.kani/kani-*/bin/goto-instrument")), key=os.path.getmtime)
    goto = harnesses(session).get(session.jobs[name][0], (None, None))[1]
    if not exe or not goto or not os.path.isfile(goto):
        return None
    code, out = session.crate.run([exe[-1], "--show-goto-functions", goto], 60)
    return out if code == 0 else None


def compiled(session, name):
    """{file of the project: lines} of all code in the program Kani made for a harness, or None."""
    out = program(session, name)
    if out is None:
        return None
    c, got = session.crate, {}
    copy, root = os.path.realpath(c.copy), c.inside(c.root, c.copy)
    for m in re.finditer(r"^\s*// \d+ file (.+?) line (\d+)", out, re.M):
        got.setdefault(m[1], set()).add(int(m[2]))
    found = {}
    for f, lines in got.items():
        for base in (root, c.inside(c.top, c.copy)):        # cargo gives names from the workspace's folder
            full = os.path.realpath(os.path.join(base, f))
            if full.startswith(copy + os.sep) and os.path.isfile(full):
                found.setdefault(os.path.realpath(os.path.join(c.common, os.path.relpath(full, copy))), set()).update(lines)
    here = session.fns[name].node       # the function itself must be there, or the names were not read rightly
    mine = found.get(os.path.realpath(c.path), ())
    return found if any(here.start_point[0] + 1 <= n <= here.end_point[0] + 1 for n in mine) else None


def steady(s, res):
    """No pass for code that is another one in another build."""
    passed = [n for n, r in res.items() if r["status"] == "bounded_no_violation"]
    if not passed:
        return
    from .backends import Kani, find_tool, _version
    cuts = Kani.cuts_floats(_version([find_tool("cargo-kani"), "--version"]))
    wide = rust_builds.crate_wide(s.crate)
    reach = None if wide else rust_builds.Reach(s.crate)
    for n in passed:
        lines = None if wide else compiled(s, n)
        if cuts and "floatbv" in (program(s, n) or "floatbv"):
            why = Kani.CUT
        elif not wide and lines is None:
            why = "the list of what was compiled could not be read"
        else:
            why = wide or reach.why(s.fns[n], " ".join(x.text for x in s.snips([n]) if x.key == ("fn", n, s.jobs[n][0])), lines)
        if why:
            res[n].clear()
            res[n].update(status="inconclusive", reason="Kani found nothing wrong, but that may hold for its own build only: %s" % why)


def released(s, res, unwind, seconds):
    """Every pass is asked for again in a build without debug assertions."""
    passed = {n: s.wanted[n] for n, r in res.items() if r["status"] in ("bounded_no_violation", "tool_proved")}
    if not passed or not s.crate.debug_matters():
        return
    c, top = s.crate, os.path.join(s.crate.top, "Cargo.toml")
    before = c.manifests[top]
    c.manifests[top] = before.replace("debug-assertions = true", "debug-assertions = false")
    try:
        for made in (False, True):
            names = {n: spec for n, spec in passed.items() if bool(res[n].get("made")) == made}
            t = Session(c, names)
            t.foreign = dict(s.foreign)
            if made:
                t.types.prefer_constructors()
            fine = bool(names) and t.build()
            for proved in (False, True):
                part = [n for n in names if fine and t.jobs.get(n) and (res[n]["status"] == "tool_proved") == proved]
                got = verdicts(t, part, unwind, seconds, ("--cbmc-args", "--nondet-static") if proved else ())[0] if part else {}
                for n in part:
                    r = judge(t, n, got[n], unwind, seconds)
                    if r["status"] == "bounded_no_violation" and (r["whole"] or not proved):
                        names[n] = "fine"
            for n, state_ in names.items():
                if state_ != "fine":
                    res[n].clear()
                    res[n].update(status="inconclusive", reason="Kani found nothing wrong with debug assertions on, but not so in a build without them")
    finally:
        c.manifests[top] = before


def proofs(s, res, unwind, seconds):
    """Runs in which nothing was left out become proofs when nothing outside the run was left out either; otherwise why not.
    No pass at all where another value of a variable that outlives a call lets the function fail: that is what a later call sees."""
    ask = [n for n, r in res.items() if r["status"] == "bounded_no_violation"]
    if not ask:
        return {}
    why = {n: s.crate.capped[0] if s.crate.capped else None for n in ask}
    free = verdicts(s, ask, unwind, seconds, ("--cbmc-args", "--nondet-static"))[0] if ask else {}
    for n in ask:
        r = judge(s, n, free.get(n), unwind, seconds)
        if r["status"] == "potential_counterexample":
            res[n].clear()
            res[n].update(status="inconclusive", reason="Kani found nothing wrong at the first call, but with other values of the variables "
                          "outside functions, which a later call may meet, it can fail: %s" % r["failures"][0]["what"])
        elif r["status"] != "bounded_no_violation":
            why[n] = "variables outside functions have their first values"
        elif r["whole"] and res[n]["whole"] and not why[n]:
            res[n]["status"] = "tool_proved"
    return why


def constructed(s, res, unwind, seconds):
    """A value with private fields filled in one by one may be one that the crate never makes. Where that led to a failure,
    Kani is asked again with values that the crate's own constructors make."""
    again = {n: s.wanted[n] for n, r in res.items() if r["status"] == "potential_counterexample" and PRIVATE in r["limits"]}
    if not again:
        return
    t = Session(s.crate, again)
    t.foreign = dict(s.foreign)
    if not t.types.prefer_constructors() or not t.build():
        return
    names = [n for n, left in t.jobs.items() if left and n not in t.results]
    got = verdicts(t, names, unwind, seconds)[0]
    two = {n: judge(t, n, got[n], unwind, seconds) for n in names}
    two = {n: r for n, r in two.items() if r["status"] in ("potential_counterexample", "bounded_no_violation") and PRIVATE not in r["limits"]}
    confirm(t, two, unwind, seconds)
    steady(t, two)
    proofs(t, two, unwind, seconds)
    for n, r in two.items():
        if r["status"] == "tool_proved":
            r["status"] = "bounded_no_violation"        # only for the values that the constructors make
        if r["status"] == "bounded_no_violation":
            r["made"] = True
            bounded(t, n, r, ["with private fields filled in one by one, which the crate may never do, it can fail (%s)" % res[n]["failures"][0]["what"][:100]])
        res[n] = r


def inputs(path):
    """What a stored result rests on besides the file itself: every file of the crate, its workspace and the packages it names by path."""
    try:
        crate = Crate(path, {})
        h = hashlib.sha256()
        for full in sorted(crate.files()):
            with open(full, "rb") as fh:
                h.update(os.path.relpath(full, crate.common).encode() + b"\0" + hashlib.sha256(fh.read()).digest())
        return [("crate", h.hexdigest())]
    except (No, OSError):
        return []


def check(path, func, spec, options=None):
    return check_many(path, {func: spec}, options)[func]
