"""Zig's built-in fuzzing (`std.testing.fuzz`, run by `zig build test --fuzz=N`). A test, never a proof.

The user's file is compiled unchanged but for the one added line of the Zig language plug-in, in Debug mode, with the LLVM
backend (Zig's own x86 backend writes no coverage counters and the fuzzer then stops with an error). The fuzzer's input is
decoded to values of the declared parameter types, and an input that reaches a new branch is kept and changed further.

As in the plug-in, no ensures clause is evaluated by Zig: the program writes the arguments of each call to a file before the
call, and the result and the arguments after it, and Python evaluates the clauses on those rows, exactly. The requires clauses
are evaluated by Python on the same rows. Those that are comparisons and arithmetic of integers are also written in Zig, to keep
inputs from being called that do not count; that copy is a filter only, and is not trusted for a verdict.

A panic or a signal ends the process: the last row then has no result, and its input is run again alone by the plug-in's own
harness, which decides what it was. The same is done for the input of a failed clause. Integers are small ones, constants of the
file and, unless the function has a loop or calls itself, all values of the type with its smallest and its largest.
"""
import ast
import json
import os
import re
import subprocess
import tempfile

from .. import backends, langtest, procs
from ..langplugins import zig as plug

BUILD = r"""const std = @import("std");
pub fn build(b: *std.Build) void {
    const t = b.addTest(.{ .use_llvm = true, .root_module = b.createModule(.{
        .root_source_file = b.path("unit.zig"), .target = b.graph.host, .optimize = .Debug, .link_libc = true }) });
    const r = b.addRunArtifact(t);
    r.setCwd(b.path("."));
    b.step("test", "the contract").dependOn(&r.step);
}
"""

UNIT = r"""// AnyProof test program (generated)
const std = @import("std");
const source = @import("source.zig");
const Smith = std.testing.Smith;
const clock = struct {
    extern "c" fn time(t: ?*c_long) c_long;
};

var fd: c_int = -1;
var began: c_long = 0;
var rows: usize = 0;
var seen: [1 << 22]bool = @splat(false);
var buffer: [1 << 17]u8 = undefined;
var used: usize = 0;
var memory: [1 << 16]u8 = undefined;
var bad = false;

fn flush() void {
    var done: usize = 0;
    while (done < used) {
        const n = std.c.write(fd, buffer[done..].ptr, used - done);
        if (n <= 0) std.process.abort();
        done += @intCast(n);
    }
    used = 0;
}
fn put(comptime form: []const u8, args: anytype) void {
    if (buffer.len - used < 1024) flush();
    used += (std.fmt.bufPrint(buffer[used..], form, args) catch unreachable).len;
}
@ENC@
fn at(xs: anytype, i: i1024) i1024 {
    if (i < 0 or i >= xs.len) {
        bad = true;
        return 0;
    }
    return xs[@intCast(i)];
}

const ints = [_]i256{ @INTS@ };
const words = [_][]const u8{ @WORDS@ };
const letters: []const u8 = @LETTERS@;
fn int(comptime T: type, s: *Smith) T {
    const how = s.valueRangeAtMost(u8, 0, 7);
    if (how < 3) return std.math.cast(T, @as(i32, s.valueRangeAtMost(u8, 0, 20)) - 10) orelse s.valueRangeAtMost(u8, 0, 1);
    if (how < 5) return std.math.cast(T, ints[s.valueRangeAtMost(u16, 0, ints.len - 1)]) orelse 0;
    if (!@WIDE@ or how == 5) return std.math.cast(T, @as(i32, s.valueRangeAtMost(u16, 0, 2000)) - 1000) orelse 1;
    if (how == 6) return if (s.value(bool)) std.math.maxInt(T) else std.math.minInt(T);
    var b: [16]u8 = undefined;
    s.bytes(&b);
    return @truncate(@as(if (@typeInfo(T).int.signedness == .signed) i128 else u128, @bitCast(b)));
}
fn make(comptime T: type, s: *Smith, a: std.mem.Allocator) T {
    switch (@typeInfo(T)) {
        .bool => return s.value(bool),
        .int => return int(T, s),
        .float => {
            if (s.valueRangeAtMost(u8, 0, 2) < 2) return @as(f64, @floatFromInt(int(i32, s))) / 8.0;
            const d: f64 = @bitCast(s.value(u64));
            return if (std.math.isFinite(d)) d else 0.0;
        },
        .array => |r| {
            var out: T = undefined;
            for (&out) |*x| x.* = make(r.child, s, a);
            return out;
        },
        .pointer => |p| {
            const text = p.child == u8 and p.attrs.@"const";
            if (text and s.valueRangeAtMost(u8, 0, 4) == 0) return words[s.valueRangeAtMost(u16, 0, words.len - 1)];
            const out = a.alloc(p.child, s.valueRangeAtMost(u8, 0, if (text) 12 else 8)) catch unreachable;
            for (out) |*x| x.* = if (!text) make(p.child, s, a) else if (s.value(bool)) letters[s.valueRangeAtMost(u8, 0, letters.len - 1)] else s.valueRangeAtMost(u8, 32, 126);
            return out;
        },
        else => comptime unreachable,
    }
}
fn finish(r: anytype, args: anytype) void {
    put("{{\"r\":", .{});
    enc(r);
    put(",\"out\":", .{});
    row(args);
    put("}}\n", .{});
}

fn one(_: void, s: *Smith) anyerror!void {
    if (rows >= @ROWS@ or (rows > 0 and clock.time(null) - began > @SECONDS@)) return;
    if (fd < 0) {
        var name: [64]u8 = @splat(0);
        _ = std.fmt.bufPrint(name[0..63], "rows-{d}.txt", .{std.c.getpid()}) catch unreachable;
        const path: [*:0]const u8 = @ptrCast(&name);
        fd = std.c.open(path, .{ .ACCMODE = .WRONLY, .CREAT = true, .EXCL = true }, @as(c_uint, 0o600));
        if (fd < 0) std.process.abort();
        began = clock.time(null);
    }
    var fixed = std.heap.FixedBufferAllocator.init(&memory);
    const args = .{ @MAKE@ };
    bad = false;
    if (!(@FILTER@) or bad) return;
    put("{{\"in\":", .{});
    row(args);
    put("}}\n", .{});
    if (used < 60000) {
        const key = std.hash.Wyhash.hash(0, buffer[0..used]) % seen.len;
        if (seen[key]) {
            used = 0;
            return;
        }
        seen[key] = true;
    }
    rows += 1;
    flush();
    const r = source.ap_target(@CALL@);
    if (@typeInfo(@TypeOf(r)) == .error_union) {
        if (r) |x| finish(x, args) else |e| put("{{\"e\":\"{s}\"}}\n", .{@errorName(e)});
    } else finish(r, args);
    flush();
}

test "contract" {
    try std.testing.fuzz({}, one, .{});
}
"""


class Untold(Exception):
    """A requires clause the Zig filter does not state."""


def filtered(n, kinds, places):
    """A requires clause as Zig: comparisons and arithmetic of integers, truth values, len and one index."""
    def number(x):
        if isinstance(x, ast.Constant) and type(x.value) is int and abs(x.value) < 2 ** 130:
            return "@as(i1024, %d)" % x.value
        if isinstance(x, ast.Name) and kinds.get(x.id) == "int":
            return "@as(i1024, %s)" % places[x.id]
        if isinstance(x, ast.UnaryOp) and isinstance(x.op, ast.USub):
            return "(-%s)" % number(x.operand)
        if isinstance(x, ast.BinOp) and type(x.op) in (ast.Add, ast.Sub, ast.Mult) and sum(isinstance(y, ast.Mult) for y in ast.walk(x)) < 6:
            return "(%s %s %s)" % (number(x.left), {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(x.op)], number(x.right))
        if isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id == "len" and isinstance(x.args[0], ast.Name) and \
                re.match(r"str|list:", kinds.get(x.args[0].id, "")):
            return "@as(i1024, %s.len)" % places[x.args[0].id]
        if isinstance(x, ast.Subscript) and isinstance(x.value, ast.Name) and kinds.get(x.value.id) in ("str", "list:int"):
            return "at(%s, %s)" % (places[x.value.id], number(x.slice))
        raise Untold
    if isinstance(n, ast.BoolOp):
        return "(%s)" % (" and " if isinstance(n.op, ast.And) else " or ").join(filtered(v, kinds, places) for v in n.values)
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
        return "!%s" % filtered(n.operand, kinds, places)
    if isinstance(n, ast.Name) and kinds.get(n.id) == "bool":
        return "(%s)" % places[n.id]
    if isinstance(n, ast.Compare):
        words = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!="}
        sides = [number(x) for x in [n.left] + n.comparators]
        return "(%s)" % " and ".join("%s %s %s" % (a, words[type(op)], b) for a, op, b in zip(sides, n.ops, sides[1:]))
    raise Untold


def plain(v, kind):
    """A value read from a row, as the value a report shows and a replay is given."""
    if kind == "str":
        return bytes(v).decode("ascii")
    return [plain(x, kind[5:]) for x in v] if kind.startswith("list:") else v


class ZigFuzz(backends.Backend):
    name, langs, method, adapter = "zig-fuzz", ("zig",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: the bytes of Zig's fuzzer decoded to values of the declared parameter types (finite floats, ASCII "
             "strings of at most 12 characters, slices of at most 8 elements), guided by the branches the function executed in Debug "
             "mode, the requires clauses used as a filter, and the clauses evaluated with exact numbers by AnyProof on what the real "
             "function did; a passing run says nothing about other inputs")
    install = "zig 0.17 (its fuzzer is part of the release); Linux or macOS on a 64-bit machine"
    RUNS, ROWS, SECONDS, WAIT = 300000, 60000, 15, 180

    def detect(self):
        exe = backends.find_tool("zig")
        version = exe and os.name == "posix" and (backends._version([exe, "version"]) or "").strip()
        return "zig %s (built-in fuzzer)" % version if version and re.match(r"0\.17\.", version) else None

    def program(self, text, func, spec, rows, seconds):
        """What `check` needs, or None when the contract cannot be stated exactly."""
        L = plug.LANGUAGE
        if spec.get("raises") or plug.gate(text) or re.search(r"\bap_target\b", text) or any(re.search(p, text, re.M) for p in getattr(L, "refuse", ())):
            return None
        fn = next((f for f in L.functions(text) if f["name"] == func), None)
        kinds = [L.kind(t) if t else None for _, t in fn["params"]] if fn else []
        params = [p for p, _ in fn["params"]] if fn else []
        if not kinds or None in kinds or len(set(params)) != len(params):
            return None
        try:
            req, ens = ([L.expr(langtest.clause_tree(c), params) for c in spec.get(part, []) if not re.match(r"^\s*separate\(", c)]
                        for part in ("requires", "ensures"))
            # the plug-in's own reading of the file and the types; its one case is not used
            L.harness(text, fn, [[langtest.make(k, __import__("random").Random(1), []) for k in kinds]] * 6, kinds, [], ens)
        except (langtest.Unreadable, ValueError, KeyError, TypeError, AttributeError):
            return None
        wide = bool(langtest.at_the_limits(L, text, dict(fn, params=[(p, "i64") for p in params]), ["int"] * len(params), 1, 1))
        found = {int(x.replace("_", "")) for x in re.findall(r"(?<![\w.])\d[\d_]{0,38}(?![\w.])", text)}
        pool = sorted({s * v + k for v in found for s in (1, -1) for k in (-1, 0, 1)} | {0, 1, -1}, key=abs)[:300]
        if not wide:
            pool = [v for v in pool if abs(v) < 10 ** 6]
        words = ["", " ", "a", "0"] + sorted(set(re.findall(r'"([ !#-\[\]-~]{1,40})"', text)))[:100]
        letters = "".join(sorted(set("".join(words) + "".join(re.findall(r"'([ -&(-\[\]-~])'", text)))))[:200]
        quote = lambda s: '"%s"' % s
        places = {p: "args[%d]" % i for i, p in enumerate(params)}
        tests = []
        for c in req:
            for part in (lambda t: t.values if isinstance(t, ast.BoolOp) and isinstance(t.op, ast.And) else [t])(ast.parse(c, mode="eval").body):
                try:
                    tests.append(filtered(part, dict(zip(params, kinds)), places))
                except (Untold, KeyError):
                    pass            # Python evaluates it on the rows
        enc = plug.MAIN % {k: "" for k in ("fields", "rows", "buffers", "copies", "args", "call")}
        a, b, c, d = (enc.find(x) for x in ("fn enc(", "fn finish(", "fn row(", "\nconst Case"))
        if not 0 < a < b < c < d:
            return None
        table = {"ENC": enc[a:b] + enc[c:d], "INTS": ", ".join(map(str, pool)), "WORDS": ", ".join(map(quote, words)), "LETTERS": quote(letters),
                 "WIDE": "true" if wide else "false", "ROWS": rows, "SECONDS": seconds, "FILTER": " and ".join(tests) or "true",
                 "MAKE": ", ".join("make(%s, s, fixed.allocator())" % t for _, t in fn["params"]),
                 "CALL": ", ".join("args[%d]" % i for i in range(len(params)))}
        unit = re.sub(r"@([A-Z]{3,})@", lambda m: str(table[m.group(1)]), UNIT)
        return {"unit.zig": unit, "source.zig": text + "\npub const ap_target = %s;\n" % fn["name"], "build.zig": BUILD}, fn, kinds, req, ens, wide

    def check(self, text, lang, func, spec, options):
        if lang != "zig" or not spec or not (spec.get("requires") or spec.get("ensures")) or not self.detect():
            return None
        runs, seconds = int(options.get("runs") or self.RUNS), int(options.get("seconds") or self.SECONDS)
        made = self.program(text, func, spec, int(options.get("examples") or self.ROWS), seconds)
        if made is None:
            return None                 # never check a different claim from the one written
        files, fn, kinds, req, ens, wide = made
        failed = lambda why: {"status": "inconclusive", "reason": "Zig's fuzzer: %s" % why[:300]}
        said, late, logs = "", False, []
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            for name, body in files.items():
                with open(os.path.join(d, name), "w", encoding="utf-8", newline="") as fh:
                    fh.write(body)
            env = {k: v for k, v in os.environ.items() if not k.startswith("ZIG_")}
            env["ZIG_LOCAL_CACHE_DIR"] = os.path.join(d, ".zig-cache")
            env["ZIG_GLOBAL_CACHE_DIR"] = plug.shared_cache() or os.path.join(d, "global-cache")
            zig = os.path.realpath(backends.find_tool("zig"))
            try:
                r = procs.run([zig, "build", "test", "--fuzz=%d" % runs, "-j2", "--seed=0x1335b6c", "--color", "off"], self.WAIT, d, env)
                said = r.stderr + r.stdout
            except subprocess.TimeoutExpired:
                late = True
            except (OSError, UnicodeDecodeError) as e:
                return failed("zig could not run: %s" % str(e)[:140])
            for name in sorted(n for n in os.listdir(d) if re.match(r"rows-\d+\.txt$", n)):
                with open(os.path.join(d, name), encoding="utf-8", errors="replace") as fh:
                    logs.append(fh.read())
        return self.judge(text, func, spec, fn, kinds, req, ens, wide, logs, said, late, failed)

    def judge(self, text, func, spec, fn, kinds, req, ens, wide, logs, said, late, failed):
        params = [p for p, _ in fn["params"]]
        requires, ensures = ([ast.parse(t, mode="eval").body for t in part] for part in (req, ens))
        seen, held, declined, ran, partly = set(), [0] * len(ens), 0, 0, None

        def report(raw, outcome):
            """The input alone, in a new process, by the plug-in's own harness: its answer is the one that counts."""
            inputs = [plain(plug.decode(v), k) for v, k in zip(raw, kinds)]
            again = langtest.test(plug.LANGUAGE, text, func, spec, given=[inputs])
            f = again.get("failure")
            if not f:
                shown = ", ".join("%s = %s" % (p, json.dumps(v)) for p, v in zip(params, inputs))[:160]
                return failed("a call with %s ended the process or failed, and run again alone it did not show a failure (%s)" % (
                    shown, again.get("why") or "the function declined it, or it passed"))
            broken, outcome = f.get("clause"), f.get("outcome") or outcome
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "line": fn["line"], "inputs": dict(zip(params, inputs)),
                "what": ("ensures clause violated: %s (%s)" % (broken, outcome) if broken else outcome)[:300],
                "reason": "found by Zig's fuzzer after %d passing inputs; it failed again when run alone in a new process" % ran}]}

        for log in logs:
            rows, at = log.split("\n"), 0
            while at < len(rows) and rows[at]:
                try:
                    raw = json.loads(rows[at])["in"]
                    end = json.loads(rows[at + 1]) if at + 1 < len(rows) and rows[at + 1] else None
                except (ValueError, KeyError, TypeError):
                    return failed("the rows of the test program could not be read")
                at += 2
                case = [plug.decode(v) for v in raw]
                env = {"now": dict(zip(params, case)), "old": dict(zip(params, case))}
                try:
                    counts = all(plug.truth(plug.evaluate(t, env)) for t in requires)
                except (plug.NoValue, RecursionError):
                    counts = False
                if end is None:
                    if late:
                        return failed("the run did not end in time; the last call was with %s" % json.dumps(raw)[:200])
                    if not counts:
                        return failed("the function ended the process on an input that does not satisfy the requires clauses, and with it the run")
                    return report(raw, "ends the process")
                if not counts:
                    continue
                if "e" in end:
                    declined += 1
                    continue
                env = {"now": dict(zip(params, [plug.decode(v) for v in end["out"]])), "old": env["old"], "result": plug.decode(end["r"])}
                for j, tree in enumerate(ensures):
                    try:
                        value = plug.truth(plug.evaluate(tree, env))
                    except (plug.NoValue, RecursionError):
                        continue
                    if not value:
                        return report(raw, plug.show(env["result"]))
                    held[j] += 1
                ran += 1
                seen.add(rows[at - 2])
        fuzzed = re.search(r"Runs: \d+ -> (\d+)", said)
        if late or not fuzzed or re.search(r"\berror:", said):
            why = [x.strip() for x in said.split("\n") if "error:" in x] or ["it did not end in time" if late else "it ended without its report"]
            return failed(why[0])
        never = [c for c, k in zip(spec.get("ensures", []), held) if not k]
        if not seen or never:
            return failed("the ensures clause `%s` could not be evaluated on any input" % never[0] if seen else
                          "the function declined every input that satisfies the requires clauses" if declined else
                          "no generated input satisfied the requires clauses")
        partly = ["`%s` on %d" % (c, k) for c, k in zip(spec.get("ensures", []), held) if k < ran]
        return {"status": "tested_no_violation", "examples": len(seen), "declined": declined,
                "reason": "Zig's fuzzer ran the real function, compiled in Debug mode, on %d distinct generated inputs that satisfy the requires "
                          "clauses, and no ensures clause failed%s%s%s. This is a test, not a proof" % (
                              len(seen), "; the function returned an error on %d more" % declined if declined else "",
                              "; some clauses could be evaluated on part of the inputs only: %s" % ", ".join(partly) if partly else "",
                              "; integers were between -1000 and 1000 or constants of the file below a million, because the function has a loop "
                              "or calls itself" if not wide and any("int" in k for k in kinds) else "")}


BACKEND = ZigFuzz()
