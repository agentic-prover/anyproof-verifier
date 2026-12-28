"""proptest: property-based testing of a Rust function against its written contract.

The program that is run is the test program of the Rust language plug-in (ap/engine/langplugins/rust.py)
with one thing exchanged: where the plug-in's program takes its inputs from a table, this one takes them
from the tool. The user's file stands unchanged at the top; `ap_one` of the plug-in checks `requires` on an
input, calls the real function, judges a panic and evaluates every `ensures` clause. So a clause, a panic, a
declined input and a refused file mean here exactly what they mean there.

What is counted. An input is counted as tested only when `requires` was true on it, the function returned and
EVERY `ensures` clause had a value and was true. Inputs that do not satisfy `requires`, inputs the function
declined, and inputs on which some clause had no value are counted apart. Each input counts once however
often the tool makes it. No counted input, or a clause that never had a value, is inconclusive.

After the tool's own inputs a second process runs a fixed list: the smallest and the largest value of every
integer type among the parameters, 0, 1 and -1, combined. These are counted and reported apart.

A failure is shrunk by the tool, then given alone, in a new process, to the plug-in's own test program
(`langtest.test(..., given=[input])`) and reported only if it fails there.

The crates are compiled once, from sources kept beside them ($ANYPROOF_TOOLS/<tool>/vendor, Cargo.lock), by
the toolchain in $ANYPROOF_TOOLS/rust-testing; a check compiles one file against them and needs no network.

The functions above `class Proptest` are also used by quickcheck_rs.py, bolero.py and cargo_fuzz.py.
"""
import glob
import itertools
import json
import os
import re
import signal
import subprocess
import tempfile

from .. import procs, backends, langtest
from ..langplugins import rust as plug
from .jqwik import candidates, constants, decode, last_words, open_, reproduced, stated, words

SEED = 20261227
EACH, EDGE_EACH = 10, 3          # seconds one call may take: on the tool's inputs, on the extreme ones
MOST = 8                         # parameters
NEAR = 2 ** 20                   # with a loop or a recursion in the file, generated integers stay within this
# The test tools compile the file with other `cfg` names than the plug-in does, so code chosen by one is refused.
CHOSEN = re.compile(r"\bcfg\b(?!\s*\(\s*test\s*\))")
EMPTY_TABLE = "        match ap_i / %d {\n            _ => unreachable!(),\n        }\n    }\n" % plug.CHUNK
MAIN = "\nfn main() { ap_harness::ap_main() }\n"

RUNTIME = r"""
    // --- the inputs come from a test tool; everything above is the plug-in's own program
    type ApIn = %(store)s;
    type ApOwn = %(owned)s;
    thread_local! { static AP_NOW: std::cell::RefCell<Option<ApIn>> = std::cell::RefCell::new(None); }
    fn ap_case(_: usize) -> ApIn { match AP_NOW.with(|n| n.borrow().clone()) { Some(v) => v, None => unreachable!() } }
    fn ap_store(ap_x: ApOwn) -> ApIn { (%(convert)s) }
    fn ap_leak(s: String) -> &'static str { Box::leak(s.into_boxed_str()) }
    fn ap_arr<T, const N: usize>(v: Vec<T>) -> [T; N] { match v.try_into() { Ok(a) => a, Err(_) => unreachable!() } }
    fn ap_edges() -> Vec<ApIn> { vec![%(edges)s] }

    // an input as text that loses nothing; a float is {"d": its 64 bits}
    pub trait ApEnc { fn ap_enc(&self, o: &mut String); }
    macro_rules! ap_encs { ($($t:ty),*) => { $(impl ApEnc for $t { fn ap_enc(&self, o: &mut String) { o.push_str(&self.to_string()) } })* } }
    ap_encs!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize, bool);
    impl ApEnc for f64 { fn ap_enc(&self, o: &mut String) { o.push_str(&format!("{{\"d\": \"{}\"}}", self.to_bits() as i64)) } }
    impl ApEnc for str { fn ap_enc(&self, o: &mut String) {
        o.push('"');
        for c in self.chars() {
            if c >= ' ' && c <= '~' && c != '"' && c != '\\' { o.push(c); }
            else { let mut u = [0u16; 2]; for w in c.encode_utf16(&mut u).iter() { o.push_str(&format!("\\u{:04x}", w)); } }
        }
        o.push('"');
    } }
    impl ApEnc for String { fn ap_enc(&self, o: &mut String) { self.as_str().ap_enc(o) } }
    impl ApEnc for &'static str { fn ap_enc(&self, o: &mut String) { (**self).ap_enc(o) } }
    impl<T: ApEnc> ApEnc for [T] { fn ap_enc(&self, o: &mut String) {
        o.push('[');
        for (k, x) in self.iter().enumerate() { if k > 0 { o.push_str(", "); } x.ap_enc(o); }
        o.push(']');
    } }
    impl<T: ApEnc> ApEnc for Vec<T> { fn ap_enc(&self, o: &mut String) { self.as_slice().ap_enc(o) } }
    impl<T: ApEnc, const N: usize> ApEnc for [T; N] { fn ap_enc(&self, o: &mut String) { self.as_slice().ap_enc(o) } }

    struct ApSt {
        tried: u64, unmet: u64, declined: u64, partial: u64, full: u64, flaky: u64, held: Vec<u64>, late: bool,
        // no random hasher: this code is instrumented too, and its branches would steer a fuzzer differently every time
        seen: std::collections::HashSet<String, std::hash::BuildHasherDefault<std::collections::hash_map::DefaultHasher>>, first: Option<String>, failed: Option<(String, String, String)>,
        failing: Option<std::time::Instant>, begun: std::time::Instant, log: std::fs::File, hooked: bool,
    }
    thread_local! { static AP_ST: std::cell::RefCell<Option<ApSt>> = std::cell::RefCell::new(None); }
    static AP_AT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    fn ap_env(name: &str) -> String { std::env::var(name).unwrap_or_default() }
    fn ap_edge_run() -> bool { ap_env("ANYPROOF_RUN") == "edges" }

    fn ap_begin() {
        let log = match std::fs::File::create(ap_env("ANYPROOF_LOG")) { Ok(f) => f, Err(_) => std::process::exit(7) };
        let begun = std::time::Instant::now();
        AP_ST.with(|s| *s.borrow_mut() = Some(ApSt { tried: 0, unmet: 0, declined: 0, partial: 0, full: 0, flaky: 0,
            held: vec![0; AP_CLAUSES], late: false, seen: Default::default(), first: None, failed: None, failing: None,
            begun, log, hooked: false }));
        let each: u64 = if ap_edge_run() { %(edge_each)d } else { %(each)d };
        // ends the process when one call does not return; the log says on which input
        let _ = std::thread::Builder::new().spawn(move || loop {
            std::thread::sleep(std::time::Duration::from_millis(100));
            let at = AP_AT.load(std::sync::atomic::Ordering::SeqCst);
            if at != 0 && begun.elapsed().as_millis() as u64 + 1 > at + each * 1000 { eprintln!("ANYPROOF-HUNG"); std::process::exit(5); }
        });
    }

    fn ap_run_one(begun: std::time::Instant) -> (u8, String) {
        let mut said = String::new();
        AP_AT.store(begun.elapsed().as_millis() as u64 + 1, std::sync::atomic::Ordering::SeqCst);
        let code = ap_one(0, &mut |s: &str| said.push_str(s));
        AP_AT.store(0, std::sync::atomic::Ordering::SeqCst);
        (code, said)
    }

    /// 0: requires unmet, or not the same answer twice; 1: no clause failed; 2: declined; 3: failed.
    fn ap_step(v: ApIn) -> u8 { AP_ST.with(|s| {
        let mut s = s.borrow_mut();
        let s = match s.as_mut() { Some(s) => s, None => std::process::exit(7) };
        if !s.hooked {          // after the tool has set its own
            s.hooked = true;
            %(hook)s
        }
        let mut key = String::new();
        key.push('[');
        %(encode)s
        key.push(']');
        {
            use std::io::Seek;
            if s.log.seek(std::io::SeekFrom::Start(0)).is_err() || s.log.write_all(format!("{}\n", key).as_bytes()).is_err() { std::process::exit(7); }
        }
        AP_NOW.with(|n| *n.borrow_mut() = Some(v));
        s.tried += 1;
        let (code, said) = ap_run_one(s.begun);
        if code == 3 {          // a failure is one only if it happens again on a fresh copy
            let told = |t: &str| -> (String, String) {
                let row = t.lines().rev().find(|l| l.starts_with("P ")).unwrap_or("P -1 \"\"").to_string();
                let mut p = row.splitn(3, ' ').skip(1);
                (p.next().unwrap_or("-1").to_string(), p.next().unwrap_or("\"\"").to_string())
            };
            let (clause, outcome) = told(&said);
            let (again, more) = ap_run_one(s.begun);
            if again != 3 || told(&more).0 != clause { s.flaky += 1; return 0; }
            if s.first.is_none() { s.first = Some(key.clone()); s.failing = Some(std::time::Instant::now()); }
            s.failed = Some((key, clause, outcome));
            ap_write(s, "");
            return 3;
        }
        if code == 0 { s.unmet += 1; }
        if code == 2 { s.declined += 1; }
        if code == 1 {
            let now: Vec<u64> = said.lines().rev().find(|l| l.starts_with('R')).unwrap_or("").split_whitespace().skip(1)
                .map(|w| (w == "1") as u64).collect();
            for j in 0..AP_CLAUSES { s.held[j] += now.get(j).copied().unwrap_or(0); }
            let all = now.len() == AP_CLAUSES && now.iter().all(|h| *h == 1);
            if s.seen.insert(key) { if all { s.full += 1; } else { s.partial += 1; } }
        }
        code
    }) }

    /// Enough was run, or the time is over. A failure found is still shrunk, for five seconds.
    fn ap_enough() -> bool { AP_ST.with(|s| {
        let mut s = s.borrow_mut();
        let s = match s.as_mut() { Some(s) => s, None => std::process::exit(7) };
        if let Some(t) = s.failing { return t.elapsed().as_secs() >= 5; }
        if s.full >= %(wanted)d || s.tried >= %(tries)d { return true; }
        if s.begun.elapsed().as_secs() >= %(seconds)d { s.late = true; }
        s.late
    }) }
    fn ap_failed() -> bool { AP_ST.with(|s| s.borrow().as_ref().map_or(false, |s| s.failed.is_some())) }

    fn ap_write(s: &ApSt, error: &str) {
        let mut o = format!("{{\"tried\": {}, \"unmet\": {}, \"declined\": {}, \"partial\": {}, \"full\": {}, \"flaky\": {}, \"late\": {}, \"held\": {:?}",
                            s.tried, s.unmet, s.declined, s.partial, s.full, s.flaky, s.late, s.held);
        if !error.is_empty() { o.push_str(&format!(", \"error\": {}", ap_json(error))); }
        if let (Some((key, clause, outcome)), Some(first)) = (&s.failed, &s.first) {
            o.push_str(&format!(", \"failure\": {{\"inputs\": {}, \"first\": {}, \"clause\": {}, \"outcome\": {}}}", key, first, clause, outcome));
        }
        o.push_str("}\n");
        if std::fs::write(ap_env("ANYPROOF_RESULT"), o).is_err() { std::process::exit(7); }
    }
    fn ap_end(error: &str) -> ! {
        AP_ST.with(|s| if let Some(s) = s.borrow().as_ref() { ap_write(s, error) });
        std::process::exit(0)
    }
    fn ap_run_edges() -> ! {
        for v in ap_edges() { if ap_step(v) == 3 || ap_enough() { break; } }
        ap_end("")
    }
    /// `failed`: whether the tool says that the property failed.
    fn ap_finish(failed: bool, said: &str) -> ! {
        ap_end(if failed != ap_failed() { said } else { "" })
    }
    pub fn ap_start() {
        let t = std::thread::Builder::new().stack_size(AP_STACK).spawn(|| {
            ap_begin();
            if ap_edge_run() { ap_run_edges() }
            ap_tool()
        });
        if let Ok(t) = t { let _ = t.join(); }
        std::process::exit(6)           // the tool ended without a result
    }
"""


def owned(tree):
    """The type the tool generates: that of the plug-in with String for every string."""
    return plug.store(tree).replace("&'static str", "String")


def convert(tree, x, top=True):
    """The Rust expression that makes the plug-in's value of a generated one."""
    base = tree[1]
    if base[0] == "str":
        return x if top or base[1] == "String" else "ap_leak(%s)" % x
    if base[0] in ("vec", "slice", "array"):
        inner = convert(base[1], "x", False)
        if inner == "x":
            return x
        return "%s.map(|x| %s)" % (x, inner) if base[0] == "array" else "%s.into_iter().map(|x| %s).collect()" % (x, inner)
    return x


def extremes(tree):
    base = tree[1]
    if base[0] == "int":
        lo, hi = plug.INTS[base[1]]
        return [lo, hi, 0, 1] + ([-1] if lo else [])
    if base[0] == "bool":
        return [False, True]
    if base[0] == "float":
        return [-1.7976931348623157e308, 1.7976931348623157e308, 0.0, 5e-324]
    if base[0] == "str":
        return ["", "a", "\u00e9"]
    of = extremes(base[1])
    if base[0] == "array":
        return [[of[0]] * base[2], [of[1]] * base[2], (of * (base[2] // len(of) + 1))[:base[2]]]
    return [[of[0]], [of[1]], [], [of[0], of[1]], [of[1], of[1]], [of[0], of[0]]]


def edge_cases(trees, most=64):
    """All combinations when they are few; else the smallest together, the largest together, every value
    of one parameter beside small ones, and the first of the combinations."""
    columns = [extremes(t) for t in trees]
    size = 1
    for c in columns:
        size *= len(c)
    if size <= most:
        return [list(c) for c in itertools.product(*columns)]
    out = [[c[0] for c in columns], [c[1] for c in columns]]
    quiet = [c[2] if len(c) > 2 else c[0] for c in columns]
    for i, c in enumerate(columns):
        out += [quiet[:i] + [v] + quiet[i + 1:] for v in c]
    out += [list(c) for c in itertools.product(*[c[:2] for c in columns[:5]], *[c[:1] for c in columns[5:]])]
    kept = []
    for c in out:
        if repr(c) not in kept:
            kept.append(repr(c))
    return [ast_value(c) for c in kept[:most]]


def ast_value(text):
    import ast
    return ast.literal_eval(text)


def turns(text):
    """A loop, a range, an iterator or a function called more than once: counting to 2^63 does not end."""
    code = re.sub(r"//[^\n]*", "", text)
    names = re.findall(r"\bfn\s+(\w+)", code)
    return bool(langtest.LOOPS.search(code) or ".." in code or any(len(re.findall(r"\b%s\b" % n, code)) > 1 for n in names))


def near(text, t):
    """Values of the integer type t written in the file, their neighbours, and the type's limits."""
    lo, hi = plug.INTS[t]
    if turns(text):
        lo, hi = max(lo, -NEAR), min(hi, NEAR)
    return sorted(set(constants(text.replace("_", ""), lo, hi)) | {lo, hi, lo + 1, hi - 1}, key=lambda v: (abs(v), v))        # shrinking goes to the first


def alphabet(text):
    """The characters strings are mostly made of: a few usual ones and those of the literals in the file."""
    found = re.findall(r"'([ !#-&(-\[\]-~])'", text) + [c for w in words(text) for c in w]
    return ", ".join(plug_char(c) for c in list(dict.fromkeys(list("ab0 9A-z.") + found))[:40])


def plug_char(c):
    return "'\\%s'" % c if c in "'\\" else "'%s'" % c


def expression(tree, text, draw, pick):
    """A Rust expression that makes a value of `tree` from the tool's source `g`: `draw(type)` is the tool's own
    value of a basic type, `pick(n)` a usize below n. Used by the tools without a combinator for this."""
    base = tree[1]
    if base[0] == "int":
        t, (lo, hi) = base[1], plug.INTS[base[1]]
        small = "[%s][%s]" % (", ".join("%d%s" % (v, t) for v in range(max(lo, -10), 11)), pick(11 if lo == 0 else 21))
        known = near(text, t)
        full = draw(t)
        if turns(text) and hi > NEAR:
            full = "(match %s { 0 => %s %% 1001, _ => %s %% %d })" % (pick(2), full, full, NEAR + 1)
        return "(match %s { 0 | 1 | 2 => %s, 3 => [%s][%s], _ => %s })" % (
            pick(8), small, ", ".join("%d%s" % (v, t) for v in known), pick(len(known)), full)
    if base[0] == "bool":
        return draw("bool")
    if base[0] == "float":
        return "(match %s { 0 => { let x = %s; if x.is_finite() { x } else { 0.0 } }, _ => (%s as f64) / 2.0 })" % (
            pick(2), draw("f64"), draw("i8"))
    if base[0] == "str":
        known = words(text)
        return ("(if %s == 7 { String::from([%s][%s]) } else { let n = %s; let mut s = String::new(); for _ in 0..n { s.push("
                "if %s == 7 { %s } else { [%s][%s] }); } s })") % (
                    pick(8), ", ".join(plug.string_literal(w) for w in known), pick(len(known)), pick(13), pick(8), draw("char"),
                    alphabet(text), pick(alphabet(text).count("', '") + 1))
    item = expression(base[1], text, draw, pick)
    size = str(base[2]) if base[0] == "array" else pick(13)
    order = base[0] != "array" and base[1][1][0] in ("int", "str")
    made = "{ let n: usize = %s; let mut l: Vec<%s> = Vec::new(); for _ in 0..n { l.push(%s); }%s l }" % (
        size, owned(base[1]) if base[1][1][0] != "str" else "String", item, " if %s == 0 { l.sort(); }" % pick(4) if order else "")
    return "ap_arr::<_, %d>(%s)" % (base[2], made) if base[0] == "array" else made


def prepare(text, func, spec):
    """The contract as the Rust plug-in reads it, or None when it, or the file, is not one it can run exactly."""
    if CHOSEN.search(text):
        return None
    st = stated(plug.LANGUAGE, text, func, spec)
    if st is None or len(st.params) > MOST:
        return None
    st.trees = [plug.parse_type(t) for _, t in st.fn["params"]]
    return st


def program(st, text, tool, wanted, tries, seconds, main="ap_harness::ap_start()"):
    """The plug-in's program with its table of inputs exchanged, or None when it does not have the form this was
    written for. `tool`: the Rust code of `fn ap_tool() -> !`. No `fn main` is written when `main` is None."""
    unit = plug.LANGUAGE.harness(text, st.fn, [], st.kinds, st.requires, st.ensures)
    helpers = plug.HELPERS
    a, b = helpers.find("std::panic::set_hook("), helpers.find("let mut passed = 0usize;")
    at = unit.rfind("    fn ap_case(ap_i: usize) -> ")
    if at < len(text) or not unit.endswith("}\n" + MAIN) or not 0 <= a < b:
        return None
    rest = unit[at:]
    head = rest.index("{\n") + 2
    if not rest[head:].startswith(EMPTY_TABLE) or rest[head + len(EMPTY_TABLE):] != "}\n" + MAIN:
        return None
    edges = [[plug.shape(v, t) for v, t in zip(c, st.trees)] for c in edge_cases(st.trees)]
    table = {
        "store": "(%s)" % "".join("%s, " % plug.store(t) for t in st.trees),
        "owned": "(%s)" % "".join("%s, " % owned(t) for t in st.trees),
        "convert": "".join("%s, " % convert(t, "ap_x.%d" % i) for i, t in enumerate(st.trees)),
        "edges": ", ".join("(%s)" % "".join("%s, " % plug.value(v, t) for v, t in zip(c, st.trees)) for c in edges),
        "hook": helpers[a:b].strip(), "each": EACH, "edge_each": EDGE_EACH, "wanted": wanted, "tries": tries, "seconds": seconds,
        "encode": " key.push_str(\", \"); ".join("v.%d.ap_enc(&mut key);" % i for i in range(len(st.trees)))}
    return unit[:at] + RUNTIME % table + tool + "}\n" + ("\nfn main() { %s }\n" % main if main else "")


# ------------------------------------------------------------------ running

def folder(tool):
    """The folder of a tool that was built by $ANYPROOF_TOOLS/rust-testing/build.sh, or None."""
    for base in (os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")):
        if base and os.path.isfile(os.path.join(base, tool, "READY")) and toolchain(base):
            return os.path.realpath(os.path.join(base, tool))
    return None


def toolchain(base):
    """The bin folder of the toolchain that the crates were compiled with."""
    got = sorted(glob.glob(os.path.join(base, "rust-testing", "rustup", "toolchains", "*", "bin", "rustc")))
    return os.path.dirname(got[0]) if len(got) == 1 else None


def version(tool):
    d = folder(tool)
    if d is None:
        return None
    with open(os.path.join(d, "READY"), encoding="utf-8") as fh:
        return fh.read().strip() or None


def run(argv, seconds, work, env):
    """(finished process, None) or (None, why). On a timeout everything that was started is stopped."""
    try:
        p = procs.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, text=True,
                             errors="replace", cwd=work, env=env, start_new_session=True)
    except OSError as e:
        return None, "could not run: %s" % e
    try:
        out, err = p.communicate(timeout=seconds)
        return subprocess.CompletedProcess(argv, p.returncode, out, err), None
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return None, "did not finish in %d seconds" % seconds


def environment(work, tool):
    env = plug.LANGUAGE.environment(work)
    env["PATH"] = toolchain(os.path.dirname(folder(tool))) + os.pathsep + env.get("PATH", "")
    return env


def compiled(tool, crate, source, work, flags=(), more=None):
    """Compiles the program with the plug-in's own rustc command and the crate; (command that runs it, None) or (None, why)."""
    d = folder(tool)
    path = os.path.join(work, plug.LANGUAGE.file)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(source)
    deps = os.path.join(d, "target", "release", "deps")
    libs = glob.glob(os.path.join(deps, "lib%s-*.rlib" % crate))
    if len(libs) != 1:
        return None, "%d compiled copies of the crate %s were found" % (len(libs), crate)
    (build, limit), (start, _) = plug.LANGUAGE.command(path, work)
    build = ([os.path.join(toolchain(os.path.dirname(d)), "rustc")] + build[1:-1] + [
        "--extern", "%s=%s" % (crate, libs[0]), "-L", "dependency=" + deps] + list(flags) + build[-1:])
    r, why = run(build, limit, work, dict(environment(work, tool), **(more or {})))
    if r is None or r.returncode != 0:
        return None, "the %s test program could not be compiled: %s" % (tool, why or last_words(r))
    return start, None


def one_run(argv, work, env, seconds, edges):
    """What one process of the test program left: (counters or None, the input it was on or None, process, why)."""
    result, log = os.path.join(work, "result.json"), os.path.join(work, "log.txt")
    for p in (result, log):
        if os.path.exists(p):
            os.remove(p)
    r, why = run(argv, seconds + 60, work, dict(env, ANYPROOF_RESULT=result, ANYPROOF_LOG=log,
                                                 ANYPROOF_RUN="edges" if edges else "tool"))
    got = on = None
    try:
        with open(log, encoding="utf-8") as fh:
            on = decode(json.loads(fh.read().split("\n")[0]))
    except (OSError, ValueError, IndexError):
        pass
    try:
        with open(result, encoding="utf-8") as fh:
            got = json.loads(fh.read())
    except (OSError, ValueError):
        pass
    return got, on, r, why


def judge(tool, st, text, func, spec, start, work, env, seconds, wanted, how, smaller=None):
    """Runs the tool, then the extreme values, and says what was found. `smaller`: a second step of the tool that
    makes a failing input smaller; it returns counters like the first or None."""
    extra, died = "", None
    for edges in (False, True):
        got, on, r, why = one_run(start, work, env, seconds, edges)
        who = "the smallest and largest values that AnyProof runs beside %s" % tool if edges else tool
        if r is None:
            return open_("the %s run %s" % (tool, why))
        shown = json.dumps(dict(zip(st.params, on)))[:300] if on is not None else "an unknown input"
        f = (got or {}).get("failure")
        if f:
            cases = candidates(f)
            if smaller and not edges:
                less = (smaller() or {}).get("failure")
                cases = ([decode(less["inputs"])] if less else []) + cases
            return reproduced(who, st, text, func, spec, cases, f["outcome"])
        if r.returncode == 5 or "ANYPROOF-HUNG" in r.stderr:
            if edges:
                extra = ("Of the smallest and largest values of the parameter types not all were run: one call did not return "
                         "within %d seconds, on %s. " % (EDGE_EACH, shown))
                break
            return open_("one call did not return within %d seconds, and the %s run was ended there. It was running on %s"
                         % (EACH, tool, shown))
        if got is None:
            if "memory allocation of" in r.stderr:
                return open_("the function asked for more memory than the test program may use (4 GB) on %s" % shown)
            if on is not None and len(on) == len(st.params):        # it died inside a call: a stack overflow, an abort
                answer = reproduced(who, st, text, func, spec, [on], "the process stopped")
                if answer["status"] == "inconclusive" and not edges:
                    died = answer       # frames differ in size between the two programs: an extreme value may show it
                    continue
                return died or answer if answer["status"] == "inconclusive" else answer
            return open_("the %s run ended without a result (exit status %d): %s" % (tool, r.returncode, last_words(r)))
        if got.get("error"):
            return open_("the %s run did not complete: %s" % (tool, got["error"]))
        if got.get("flaky"):
            return open_("%s saw a failure that was not repeated on the same input: the function does not answer the same "
                         "way every time" % who)
        if not edges:
            first = got
            texts = spec.get("ensures", [])
            if len(got["held"]) != len(texts):
                return open_("the %s run reported %d clauses and the contract has %d" % (tool, len(got["held"]), len(texts)))
            apart = passed_over(got)
            never = [t for t, n in zip(texts, got["held"]) if not n]
            if never and (got["full"] or got["partial"]):
                return open_("an ensures clause had no value on any generated input, so the contract was not tested: %s"
                             % "; ".join(never))
            if not got["full"]:
                return open_("%s generated %d inputs and none was both accepted by the requires clauses and evaluated: %s" % (
                    tool, got["tried"], "; ".join(apart) or "nothing was run"))
        else:
            extra = ("The smallest and largest values of the parameter types were run too: %d combinations satisfied the requires "
                     "clauses and passed%s. " % (got["full"], "; " + "; ".join(passed_over(got)) if passed_over(got) else ""))
    if died:
        return died
    apart = passed_over(first)
    late = "The time limit of %d seconds ended the run. " % seconds if first["late"] and first["full"] < wanted else ""
    return {"status": "tested_no_violation", "examples": first["full"], "generated": first["tried"], "unmet": first["unmet"],
            "declined": first["declined"], "not_evaluated": first["partial"], "held": first["held"],
            "extremes": got["full"] if got else None,
            "reason": "tested only: %s ran the real function on %d distinct generated inputs that satisfy the requires clauses; "
                      "it did not fail on any%s. %s%s%s%s. Not a proof" % (
                          tool, first["full"], " and every ensures clause was evaluated and held on each" if spec.get("ensures") else
                          " (the contract has no ensures clause, so nothing about the result was checked)",
                          "Of %d inputs generated, %s. " % (first["tried"], "; ".join(apart)) if apart else "", late, extra, how)}


def passed_over(got):
    return [form % n for n, form in (
        (got["unmet"], "%d did not satisfy the requires clauses"),
        (got["declined"], "%d were declined by the function"),
        (got["partial"], "on %d some ensures clause had no value (an index out of range, a number outside i128)")) if n]


def asked(options, key, usual):
    try:
        return max(1, int((options or {}).get(key, usual)))
    except (TypeError, ValueError):
        return usual


LIMITS = ("strings of at most 12 characters, lists of at most 12 elements, finite floats, and integers within 2^20 of zero when "
          "the file has a loop or a call that could count to them")
TRUST = ("generated inputs only (%s), the requires clauses used as a filter, the clauses evaluated by the test program of "
         "AnyProof's Rust plug-in on what the real function did, built with overflow checks as in a debug build; a passing "
         "run says nothing about other inputs" % LIMITS)
HOW = "Inputs were " + LIMITS


# ------------------------------------------------------------------ proptest

TOOL = r"""
    fn ap_tool() -> ! {
        use ::proptest::strategy::Strategy;
        use ::proptest::test_runner::{Config, RngAlgorithm, TestCaseError, TestError, TestRng, TestRunner};
        let mut c = Config::default();
        c.cases = %(tries)d;
        c.max_global_rejects = %(rejects)d;
        c.max_local_rejects = %(rejects)d;
        c.failure_persistence = None;
        c.max_shrink_time = 5000;
        c.max_shrink_iters = 100000;
        let mut seed = [0u8; 32];
        seed[..8].copy_from_slice(&%(seed)du64.to_le_bytes());
        let mut runner = TestRunner::new_with_rng(c, TestRng::from_seed(RngAlgorithm::ChaCha, &seed));
        let got = runner.run(&(%(strategies)s), |v: ApOwn| {
            if ap_enough() { return Ok(()); }
            match ap_step(ap_store(v)) {
                3 => Err(TestCaseError::fail("the contract is broken")),
                1 => Ok(()),
                _ => Err(TestCaseError::reject("not an input of the contract")),
            }
        });
        match got {
            Ok(()) | Err(TestError::Abort(_)) => ap_finish(false, "a call failed and proptest reports no failure"),
            Err(TestError::Fail(why, _)) => ap_finish(true, &format!("proptest reports a failure that no call showed: {}", why)),
        }
    }
"""


def strategy(tree, text):
    base = tree[1]
    if base[0] == "int":
        t, (lo, hi) = base[1], plug.INTS[base[1]]
        parts = ["3 => %s..=10%s" % ("%d%s" % (max(lo, -10), t), t),
                 "1 => ::proptest::sample::select(vec![%s])" % ", ".join("%d%s" % (v, t) for v in near(text, t))]
        if turns(text) and hi > NEAR:
            parts += ["2 => %d%s..=1000%s" % (max(lo, -1000), t, t), "2 => %d%s..=%d%s" % (max(lo, -NEAR), t, NEAR, t)]
        else:
            parts.append("4 => ::proptest::num::%s::ANY" % t)
        return "::proptest::prop_oneof![%s]" % ", ".join(parts)
    if base[0] == "bool":
        return "::proptest::bool::ANY"
    if base[0] == "float":
        return ("::proptest::prop_oneof![1 => (-200i32..=200).prop_map(|x| x as f64 / 2.0), 1 => ::proptest::num::f64::POSITIVE | "
                "::proptest::num::f64::NEGATIVE | ::proptest::num::f64::NORMAL | ::proptest::num::f64::SUBNORMAL | ::proptest::num::f64::ZERO]")
    if base[0] == "str":
        return ("::proptest::prop_oneof![7 => ::proptest::collection::vec(::proptest::prop_oneof![4 => ::proptest::sample::select("
                "vec![%s]), 1 => ::proptest::char::any()], 0..=12)"
                ".prop_map(|v| v.into_iter().collect::<String>()), 1 => ::proptest::sample::select(vec![%s]).prop_map(String::from)]"
                % (alphabet(text), ", ".join(plug.string_literal(w) for w in words(text))))
    of = strategy(base[1], text)
    if base[0] == "array":
        return "::proptest::collection::vec(%s, %d..=%d).prop_map(|v| ap_arr::<_, %d>(v))" % (of, base[2], base[2], base[2])
    plain = "::proptest::collection::vec(%s, 0..=12)" % of
    if base[1][1][0] not in ("int", "str"):
        return plain
    return "::proptest::prop_oneof![3 => %s, 1 => %s.prop_map(|mut v| { v.sort(); v })]" % (plain, plain)


class Proptest(backends.Backend):
    name, langs, method, adapter = "proptest", ("rust",), backends.TESTING, True
    executes_code = True
    trust = TRUST
    install = "the crate proptest from crates.io, compiled once by rust-testing/build.sh in $ANYPROOF_TOOLS"
    EXAMPLES, TRIES, SECONDS = 1000, 20000, 10

    def detect(self):
        return version("proptest")

    def check(self, text, lang, func, spec, options):
        if lang != "rust" or not folder(self.name):
            return None
        st = prepare(text, func, spec)
        if st is None:
            return None
        wanted, seconds = asked(options, "examples", self.EXAMPLES), asked(options, "seconds", self.SECONDS)
        tries = max(self.TRIES, wanted)
        try:
            source = program(st, text, TOOL % {
                "tries": tries, "rejects": 50 * tries, "seed": SEED,
                "strategies": "".join("%s, " % strategy(t, text) for t in st.trees)}, wanted, 50 * tries, seconds)
        except langtest.Unreadable:
            return None
        if source is None:
            return open_("the test program of the Rust plug-in does not have the form this adapter was written for")
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            start, why = compiled(self.name, "proptest", source, work)
            if start is None:
                return open_(why)
            return judge(self.name, st, text, func, spec, start, work, environment(work, self.name), seconds, wanted, HOW)


BACKEND = Proptest()
