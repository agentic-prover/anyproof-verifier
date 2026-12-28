"""FsCheck: property-based testing of a C# method or an F# function against its written contract.

C#. The program is the one of the C# language plug-in (ap/engine/langplugins/csharp.py) with an empty table
of cases: the user's file unchanged, and the harness whose `ApOne` checks `requires` on an input, calls the
real method, judges what it threw and evaluates every `ensures` clause with integers as BigInteger. Its
`Main` is replaced by one that lets FsCheck make the inputs, and two flags are set in it. `Dotnet` below
does this for cscheck.py too.

F#. The F# plug-in leaves the clauses to a Python evaluator with exact integers and fractions, and so does
this adapter, while FsCheck runs: the test program (the plug-in's own, with FsCheck in place of its table)
writes an input, this process answers whether it satisfies `requires`, the program calls the real function
and writes what it did, and the plug-in's `judge` decides. FsCheck is told the answer and shrinks by it.

So a clause, an exception and a refused file mean here what they mean to the plug-in. A stack overflow ends
the process: the input of the call is then read from its log. What is counted as tested, and how a failure
is run again before it is reported, is written in jqwik.py.
"""
import ast
import json
import os
import re
import select
import signal
import subprocess
import tempfile
import time

from .. import procs, backends, langtest
from ..langplugins import csharp as cs, fsharp as fs
from . import jqwik as shared

# ------------------------------------------------------------------ C#, shared with cscheck.py

MEMBERS = r"""
        static bool ApMet, ApThrew, ApLate;
        static long ApTried, ApUnmet, ApDeclined, ApPartial, ApFull, ApFlaky, ApEnd, ApCalled;
        static readonly long[] ApSum = new long[ApHeld.Length];
        static readonly global::System.Collections.Generic.HashSet<string> ApSeen = new global::System.Collections.Generic.HashSet<string>();
        static string ApFirst, ApFailed, ApTold, ApNow, ApFile;
        static readonly long[] ApInts = { %(ints)s };
        static readonly string[] ApWords = { %(words)s };

        static object[] ApList_(%(plain)s ap_x) { return new object[] { %(listed)s }; }
        static void ApJ(global::System.Text.StringBuilder b, object v)
        {
            if (v is string)
            {
                b.Append('"');
                foreach (char c in (string)v)
                {
                    if (c >= ' ' && c <= '~' && c != '"' && c != '\\') b.Append(c);
                    else { b.Append("\\u"); b.Append(((int)c).ToString("x4", ApInv)); }
                }
                b.Append('"');
            }
            else if (v is bool) b.Append((bool)v ? "true" : "false");
            else if (v is double) { b.Append("{\"d\": \""); b.Append(global::System.BitConverter.DoubleToInt64Bits((double)v).ToString(ApInv)); b.Append("\"}"); }
            else if (v is global::System.Collections.IEnumerable)
            {
                bool more = false;
                b.Append('[');
                foreach (object y in (global::System.Collections.IEnumerable)v) { if (more) b.Append(", "); more = true; ApJ(b, y); }
                b.Append(']');
            }
            else b.Append(((global::System.IFormattable)v).ToString(null, ApInv));
        }
        static string ApJ(object v) { var b = new global::System.Text.StringBuilder(); ApJ(b, v); return b.ToString(); }

        // one call of ApOne: 0 requires unmet, 1 returned and no clause failed, 2 declined, 3 failed
        static int ApOnce(%(plain)s ap_x)
        {
            ApRan = 0; ApFail = null; ApMet = false; ApThrew = false;
            global::System.Array.Clear(ApHeld, 0, ApHeld.Length);
            ApOne(0%(typed)s);
            return ApFail != null ? 3 : !ApMet ? 0 : ApThrew ? 2 : 1;
        }
        static string ApClause(string row) { return row.Substring(0, row.IndexOf("\"outcome\"", global::System.StringComparison.Ordinal)); }
        static int ApStep(%(plain)s ap_x)
        {
            string key = ApJ(ApList_(ap_x));
            ApNow = key;
            ApLog.Write("ap-case " + key + "\n");       // the only trace of a call that ends the process
            global::System.Threading.Volatile.Write(ref ApCalled, global::System.Environment.TickCount64);
            ApTried++;
            int r = ApOnce(ap_x);
            if (r == 3)
            {
                string was = ApFail;
                if (ApOnce(ap_x) != 3 || ApClause(ApFail) != ApClause(was)) { ApFlaky++; r = -1; }
                else { if (ApFirst == null) ApFirst = key; ApFailed = key; ApTold = was; }
            }
            else if (r == 0) ApUnmet++;
            else if (r == 2) ApDeclined++;
            else
            {
                long n = 0;
                for (int j = 0; j < ApHeld.Length; j++) { ApSum[j] += ApHeld[j]; n += ApHeld[j]; }
                if (ApSeen.Add(key)) { if (ApRan == 1 && n == ApHeld.Length) ApFull++; else ApPartial++; }
            }
            global::System.Threading.Volatile.Write(ref ApCalled, 0);
            return r;
        }
        // 1 nothing more is to be run
        static bool ApOver()
        {
            if (global::System.Environment.TickCount64 > ApEnd) { if (ApFailed == null) ApLate = true; return true; }
            return ApFailed == null && ApFull >= %(wanted)d;
        }
        static readonly object ApLock = new object();
        static void ApWrite(string error, string hung)
        {
            lock (ApLock)
            {
                string s = "{\"tried\": " + ApJ(ApTried) + ", \"unmet\": " + ApJ(ApUnmet) + ", \"declined\": " + ApJ(ApDeclined) + ", \"partial\": " + ApJ(ApPartial)
                    + ", \"full\": " + ApJ(ApFull) + ", \"flaky\": " + ApJ(ApFlaky) + ", \"late\": " + ApJ(ApLate) + ", \"held\": " + ApJ(ApSum);
                if (error != null) s += ", \"error\": " + ApJ(error.Length > 400 ? error.Substring(0, 400) : error);
                if (hung != null) s += ", \"hung\": " + ApJ(hung);
                if (ApFailed != null) s += ", \"failure\": {\"inputs\": " + ApFailed + ", \"first\": " + ApFirst + ", \"told\": " + ApTold + "}";
                global::System.IO.File.WriteAllText(ApFile, s + "}\n");
            }
        }
        static void ApWatch()
        {
            while (true)
            {
                global::System.Threading.Thread.Sleep(200);
                long at = global::System.Threading.Volatile.Read(ref ApCalled);
                if (at != 0 && global::System.Environment.TickCount64 - at > %(each)d * 1000L) { ApWrite(null, ApNow); global::System.Environment.Exit(5); }
            }
        }
        static bool ApFine(object v)            // a value the plug-in could be given too
        {
            if (v == null) return false;
            if (v is double) return double.IsFinite((double)v);
            if (v is string || !(v is global::System.Collections.IEnumerable)) return true;
            foreach (object y in (global::System.Collections.IEnumerable)v) { if (!ApFine(y)) return false; }
            return true;
        }

        static int Main(string[] ap_args)
        {
            ApFile = ap_args[0];
            ApLog = new global::System.IO.StreamWriter(global::System.Console.OpenStandardError());
            ApLog.AutoFlush = true;
            global::System.Console.SetOut(global::System.IO.TextWriter.Null);
            global::System.Console.SetError(global::System.IO.TextWriter.Null);
            global::System.Console.SetIn(global::System.IO.TextReader.Null);
            var watch = new global::System.Threading.Thread(ApWatch);
            watch.IsBackground = true;
            watch.Start();
            ApEnd = global::System.Environment.TickCount64 + %(seconds)d * 1000L;
            string error = null;
            try { error = ApDrive(); } catch (ApExc e) { error = ApDescribe(e); }
            ApWrite(error, null);
            return 0;
        }
"""


def nested(items, pair):
    return items[0] if len(items) == 1 else pair % (items[0], nested(items[1:], pair))


def plain_type(tree):
    return tree if isinstance(tree, str) else plain_type(tree[1]) + "[]"


def fresh(x, tree, depth=0):
    """A new value of exactly the declared type from the generated one (every sequence is an array there)."""
    if isinstance(tree, str):
        return x
    e = "ap_e%d" % depth
    copy = "global::System.Array.ConvertAll(%s, %s => %s)" % (x, e, fresh(e, tree[1], depth + 1))
    return copy if tree[0] == "Array" else "new %s(%s)" % (cs.type_text(tree, True), copy)


def installed(folder, variable, wanted):
    """The first of the files `wanted` (paths under a package's `lib`) that is installed."""
    places = [os.environ.get(variable)]
    for base in (os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")):
        places += [base and os.path.join(base, folder, "pkg", "lib"), base and os.path.join(base, folder, "lib")]
    return next((os.path.join(d, w) for d in places if d for w in wanted if os.path.isfile(os.path.join(d, w))), None)


def package_version(dll):
    d = os.path.dirname(dll)
    for _ in range(3):
        spec = [n for n in (os.listdir(d) if os.path.isdir(d) else []) if n.endswith(".nuspec")]
        if spec:
            with open(os.path.join(d, spec[0]), encoding="utf-8-sig") as fh:
                m = re.search(r"<version>([^<]+)</version>", fh.read())
            return m.group(1) if m else None
        d = os.path.dirname(d)
    return None


def fsharp_folder():
    csc, ref, _, _ = cs.sdk(backends.find_tool("dotnet"))
    folder = os.path.join(csc.split(os.path.join("", "Roslyn", ""))[0], "FSharp") if csc else ""
    return folder if ref and os.path.isfile(os.path.join(folder, "fsc.dll")) else None


class Dotnet:
    """Runs one C# method under a .NET test library. `using` and `drive` are program text: what the library's
    names need, and `static string ApDrive()`, which runs `ApStep` on the inputs and says what went wrong."""

    def __init__(self, tool, using, drive, dlls, generator, pair, item, each=10, shrink=5):
        self.tool, self.using, self.drive, self.dlls, self.generator, self.pair, self.item = tool, using, drive, dlls, generator, pair, item
        self.each, self.shrink = each, shrink

    def program(self, st, text, wanted, seconds, seed):
        trees = [cs.parse_type(t) for _, t in st.fn["params"]]
        unit = st.lang.harness(text, st.fn, [], st.kinds, st.requires, st.ensures)
        source, split, body = unit.rpartition(cs.SPLIT)
        at = body.find("        static int Main()\n")
        for mark, flag in (("            ApLog.Write(\"ap-in \"", "            ApMet = true;\n"),
                           ("                ApLog.Write(\"ap-out\\n\");\n                if (ApRuntime(ap_e))", "                ApThrew = true;\n")):
            if body.count(mark) != 1:
                return None
            body = body.replace(mark, flag + mark)
        at = body.find("        static int Main()\n")
        if at < 0 or not split:
            return None
        names = ["ap_x" + "".join("." + self.item[1] for _ in range(i)) + ("." + self.item[0] if i < len(trees) - 1 else "")
                 for i in range(len(trees))]
        table = {"plain": nested([plain_type(t) for t in trees], self.pair), "listed": ", ".join(names),
                 "typed": "".join(", " + fresh(n, t) for n, t in zip(names, trees)), "wanted": wanted, "each": self.each,
                 "ints": ", ".join("%dL" % v for v in shared.constants(text, -2 ** 63 + 1, 2 ** 63 - 1)) + ", long.MinValue",
                 "words": ", ".join(cs.string_literal(w) for w in shared.words(text)), "seconds": seconds, "seed": seed,
                 "shrink": self.shrink, "gens": self.generator(trees)}
        first = body.index("    using ApBig =")
        return source + split + body[:first] + self.using + body[first:at] + (MEMBERS + self.drive) % table + "    }\n}\n"

    def check(self, text, func, spec, wanted, seconds, seed, how):
        tool = self.tool
        st = shared.stated(cs.LANGUAGE, text, func, spec)
        if st is None:
            return None
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            try:
                program = self.program(st, text, wanted, seconds, seed)
            except langtest.Unreadable:
                return None
            if program is None:
                return shared.open_("the test program of the C# plug-in does not have the form the %s adapter was written for" % tool)
            path = os.path.join(work, st.lang.file)
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(program)
            (build, limit), _ = st.lang.command(path, work)
            env = st.lang.environment(work)
            # the plug-in's build step joins each name to the reference folder and adds .dll: a full path stays as it is
            r, why = shared.run(build + ["System.Threading", "System.Threading.Thread", "netstandard"]
                                + [d[:-4] for d in self.dlls], limit, work, env)
            if r is None or r.returncode != 0:
                return shared.open_("the %s test program could not be compiled: %s" % (tool, why or shared.last_words(r)))
            for d in self.dlls:
                os.symlink(d, os.path.join(work, os.path.basename(d)))
            r, why = shared.run([backends.find_tool("dotnet"), "exec", "--runtimeconfig", os.path.join(work, "unit.runtimeconfig.json"),
                                 os.path.join(work, "unit.dll"), os.path.join(work, "result.json")], seconds + 60, work, env)
            got = shared.read(work)
        if r is None:
            return shared.open_("the %s run %s" % (tool, why))
        if got is None:
            rows = r.stderr.split("\n")
            marks = [x for x in rows if x.startswith(("ap-case ", "ap-in ", "ap-out"))]
            if "Stack overflow" in r.stderr and marks and marks[-1].startswith("ap-in "):
                case = json.loads([x for x in marks if x.startswith("ap-case ")][-1][len("ap-case "):])
                return shared.reproduced(tool, st, text, func, spec, [shared.decode(case)], "a stack overflow, which ended the process")
            said = [x for x in rows if x.strip() and not x.startswith("ap-")]
            return shared.open_("the %s run ended without a result (exit status %d): %s" % (tool, r.returncode, (said or [""])[0][:200]))
        if got.get("hung"):
            return shared.hung(tool, got, self.each)
        if got.get("error") or r.returncode != 0:
            return shared.open_("the %s run did not complete: %s" % (tool, got.get("error") or "exit status %d" % r.returncode))
        f = got.get("failure")
        if f:
            return shared.reproduced(tool, st, text, func, spec, shared.candidates(f), f["told"]["outcome"])
        return shared.verdict(tool, st, spec, got, wanted, seconds, how)


# ------------------------------------------------------------------ FsCheck, C#

DRIVE = r"""
        static global::FsCheck.Gen<T> ApGen<T>() { return ArbMap.Default.GeneratorFor<T>(); }
        static global::FsCheck.Gen<int> ApGenInt()
        {
            var near = new global::System.Collections.Generic.List<int>();
            foreach (long v in ApInts) { if (v == (int)v) near.Add((int)v); }
            return Gen.Frequency((4, Gen.Choose(-10, 10)), (2, ApGen<int>()), (3, ApGen<global::FsCheck.DoNotSize<int>>().Select(x => x.Item)), (2, Gen.Elements(near.ToArray())));
        }
        static global::FsCheck.Gen<long> ApGenLong()
        {
            return Gen.Frequency((4, Gen.Choose(-10, 10).Select(x => (long)x)), (2, ApGen<long>()), (3, ApGen<global::FsCheck.DoNotSize<long>>().Select(x => x.Item)), (2, Gen.Elements(ApInts)));
        }
        static global::FsCheck.Gen<bool> ApGenBool() { return ApGen<bool>(); }
        static global::FsCheck.Gen<double> ApGenDouble() { return Gen.Frequency((1, Gen.Choose(-1000, 1000).Select(x => x / 8.0)), (1, ApGen<global::FsCheck.NormalFloat>().Select(x => x.Get))); }
        static global::FsCheck.Gen<string> ApGenString()
        {
            return Gen.Frequency((4, Gen.Choose(0, 6).SelectMany(n => Gen.ArrayOf(Gen.Elements("ab0 9A-z.".ToCharArray()), n)).Select(x => new string(x))),
                (3, ApGen<string>().Select(x => x == null ? "" : x.Length > 12 ? x.Substring(0, 12) : x)), (1, Gen.Elements(ApWords)));
        }
        static global::FsCheck.Gen<T[]> ApGenArray<T>(global::FsCheck.Gen<T> of, bool ordered)
        {
            var some = Gen.Choose(0, 12).SelectMany(n => Gen.ArrayOf(of, n));
            if (!ordered) return some;
            return Gen.Frequency((3, some), (1, some.Select(x => { T[] y = (T[])x.Clone(); global::System.Array.Sort(y, global::System.Collections.Generic.Comparer<T>.Create((p, q) =>
                p is string ? string.CompareOrdinal((string)(object)p, (string)(object)q) : global::System.Collections.Generic.Comparer<T>.Default.Compare(p, q))); return y; })));
        }
        static global::FsCheck.Gen<global::System.Tuple<A, B>> ApPair<A, B>(global::FsCheck.Gen<A> a, global::FsCheck.Gen<B> b)
        {
            return a.SelectMany(x => b.Select(y => global::System.Tuple.Create(x, y)));
        }

        sealed class ApRunner : global::FsCheck.IRunner
        {
            public global::FsCheck.TestResult Result;
            public void OnStartFixture(global::System.Type t) { }
            public void OnArguments(int n, global::Microsoft.FSharp.Collections.FSharpList<object> args, global::Microsoft.FSharp.Core.FSharpFunc<int, global::Microsoft.FSharp.Core.FSharpFunc<global::Microsoft.FSharp.Collections.FSharpList<object>, string>> every) { }
            public void OnShrink(global::Microsoft.FSharp.Collections.FSharpList<object> args, global::Microsoft.FSharp.Core.FSharpFunc<global::Microsoft.FSharp.Collections.FSharpList<object>, string> every) { }
            public void OnFinished(string name, global::FsCheck.TestResult result) { Result = result; }
        }

        static string ApDrive()
        {
            var typed = ArbMap.Default.ArbFor<%(plain)s>();
            var inputs = Arb.From(%(gens)s, x => typed.Shrinker(x).Where(y => ApFine(ApList_(y))));
            var contract = Prop.ForAll(inputs, x =>
            {
                if (ApOver()) return ApFailed == null ? true.ToProperty() : true.When(false);
                int r = ApStep(x);
                if (r == 3) ApEnd = global::System.Math.Min(ApEnd, global::System.Environment.TickCount64 + %(shrink)d * 1000L);
                return r == 1 ? true.ToProperty() : r == 3 ? false.ToProperty() : true.When(false);
            });
            var runner = new ApRunner();
            global::FsCheck.Check.One(global::FsCheck.Config.Quick.WithMaxTest(5 * %(wanted)d).WithMaxRejected(30 * %(wanted)d).WithStartSize(1).WithEndSize(100)
                .WithReplay(new global::FsCheck.Replay(new global::FsCheck.Rnd(%(seed)dUL, 11400714819323198485UL), null)).WithParallelRunConfig(null).WithRunner(runner), contract);
            if (runner.Result == null) return "FsCheck reported nothing";
            if (runner.Result.IsFailed != (ApFailed != null)) return "FsCheck and the test program do not agree on whether a call failed: " + runner.Result;
            return null;
        }
"""
USING = "    using FsCheck.Fluent;\n    using System.Linq;\n"
CSHARP_GEN = {"int": "ApGenInt()", "long": "ApGenLong()", "bool": "ApGenBool()", "double": "ApGenDouble()", "string": "ApGenString()"}


def csharp_generator(tree):
    if isinstance(tree, str):
        return CSHARP_GEN[tree]
    return "ApGenArray<%s>(%s, %s)" % (plain_type(tree[1]), csharp_generator(tree[1]),
                                       "true" if isinstance(tree[1], str) and tree[1] != "bool" else "false")


# ------------------------------------------------------------------ FsCheck, F#

FS_DRIVE = r"""
let ints : int64[] = [| @INTS@ |]
let words : string[] = [| @WORDS@ |]
let std<'t> : Gen<'t> = ArbMap.defaults |> ArbMap.generate<'t>
let genInt : Gen<int> =
    Gen.frequency [ 4, Gen.choose (-10, 10); 2, std<int>; 3, (std<DoNotSize<int>> |> Gen.map (fun (DoNotSize x) -> x))
                    2, Gen.elements (ints |> Array.filter (fun v -> v = int64 (int v)) |> Array.map int) ]
let genInt64 : Gen<int64> =
    Gen.frequency [ 4, (Gen.choose (-10, 10) |> Gen.map int64); 2, std<int64>; 3, (std<DoNotSize<int64>> |> Gen.map (fun (DoNotSize x) -> x)); 2, Gen.elements ints ]
let genBigint : Gen<bigint> = Gen.frequency [ 3, Gen.map (fun (a: int64) -> bigint a) genInt64; 1, Gen.map2 (fun (a: int64) (b: int64) -> bigint a * bigint b) genInt64 genInt64 ]
// FsCheck 3.6.1 shrinks a bigint by way of int32 and throws on a larger one
let shrinkBigint (x: bigint) = [ 0I; x / 2I; x - bigint x.Sign ] |> List.distinct |> List.filter (fun y -> abs y < abs x) |> Seq.ofList
let genBool : Gen<bool> = std<bool>
let genFloat : Gen<float> = Gen.frequency [ 1, (Gen.choose (-1000, 1000) |> Gen.map (fun x -> float x / 8.0)); 1, (std<NormalFloat> |> Gen.map (fun x -> x.Get)) ]
let genString : Gen<string> =
    Gen.frequency [ 4, (Gen.choose (0, 6) |> Gen.bind (fun n -> Gen.arrayOfLength n (Gen.elements "ab0 9A-z.")) |> Gen.map String)
                    3, (std<string> |> Gen.map (fun x -> if isNull x then "" elif x.Length > 12 then x.Substring(0, 12) else x)); 1, Gen.elements words ]
let genArray (ordered: bool) (g: Gen<'t>) : Gen<'t[]> =
    let some = Gen.choose (0, 12) |> Gen.bind (fun n -> Gen.arrayOfLength n g)
    if ordered then Gen.frequency [ 3, some; 1, Gen.map Array.sort some ] else some

let rec fine (v: obj) =
    match v with
    | null -> false
    | :? float as d -> Double.IsFinite d
    | :? string as s -> s |> Seq.forall (fun c -> not (Char.IsSurrogate c))     // the plug-in judges no others
    | :? Collections.IEnumerable as xs -> xs |> Seq.cast<obj> |> Seq.forall fine
    | _ -> true

type Runner() =
    member val Result : TestResult option = None with get, set
    interface IRunner with
        member _.OnStartFixture _ = ()
        member _.OnArguments(_, _, _) = ()
        member _.OnShrink(_, _) = ()
        member r.OnFinished(_, result) = r.Result <- Some result

[<EntryPoint>]
let main argv =
    use w = new IO.StreamWriter(Console.OpenStandardOutput())
    use r = new IO.StreamReader(Console.OpenStandardInput())
    w.AutoFlush <- true
    Console.SetOut IO.TextWriter.Null
    Console.SetError IO.TextWriter.Null
    Console.SetIn IO.TextReader.Null
    let ask (line: string) =
        w.WriteLine line
        match r.ReadLine() with
        | null -> exit 9
        | s -> s
    let listed (x: @PLAIN@) : obj list = [ @LISTED@ ]
    let said =
        try
            let typed = ArbMap.defaults |> ArbMap.mergeArb (Arb.fromGenShrink (genBigint, shrinkBigint)) |> ArbMap.arbitrary<@PLAIN@>
            let inputs = Arb.fromGenShrink (@GENS@, fun x -> Arb.toShrink typed x |> Seq.filter (fun y -> listed y |> List.forall fine))
            let property (x: @PLAIN@) =
                let row = args (listed x)
                match ask ("?" + argv.[0] + row) with
                | "stop" -> Prop.ofTestable true
                | "no" -> Prop.filter false true
                | _ ->
                    one w 0 (JsonDocument.Parse(row).RootElement) |> ignore
                    match ask "!" with
                    | "held" -> Prop.ofTestable true
                    | "failed" -> Prop.ofTestable false
                    | _ -> Prop.filter false true
            let runner = Runner()
            Check.One(Config.Quick.WithMaxTest(@TESTS@).WithMaxRejected(@REJECTED@).WithStartSize(1).WithEndSize(100).WithReplay(Some { Rnd = Rnd(@SEED@UL, 11400714819323198485UL); Size = None })
                          .WithParallelRunConfig(None).WithRunner runner, Prop.forAll inputs property)
            match runner.Result with
            | Some(TestResult.Passed _) -> "passed"
            | Some(TestResult.Failed _) -> "failed"
            | Some(TestResult.Exhausted _) -> "exhausted"
            | _ -> "nothing"
        with e -> "error " + e.ToString().Replace("\n", " ").Replace("\r", " ")
    w.WriteLine("=" + argv.[0] + said)
    0
"""
FS_GEN = {"int": "genInt", "int64": "genInt64", "bigint": "genBigint", "bool": "genBool", "float": "genFloat", "string": "genString"}


def fsharp_generator(tree):
    if isinstance(tree, str):
        return FS_GEN[tree]
    return "(genArray %s %s)" % ("true" if isinstance(tree[1], str) and tree[1] != "bool" else "false", fsharp_generator(tree[1]))


class Talk:
    """The lines of a running program, read with a time limit."""

    def __init__(self, argv, work, env):
        self.err = open(os.path.join(work, "stderr.txt"), "w+", encoding="utf-8", errors="replace")
        self.p = procs.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.err, cwd=work, env=env,
                                  start_new_session=True)
        self.rest, self.lines = b"", []

    def line(self, seconds):
        """The next line, "" at the end of the output, None when nothing came in time."""
        end = time.time() + seconds
        while not self.lines:
            left = end - time.time()
            if left <= 0 or not select.select([self.p.stdout], [], [], left)[0]:
                return None
            data = os.read(self.p.stdout.fileno(), 1 << 16)
            if not data:
                return ""
            *whole, self.rest = (self.rest + data).split(b"\n")
            self.lines += [x.decode("utf-8", "replace") for x in whole]
        return self.lines.pop(0)

    def say(self, word):
        try:
            self.p.stdin.write(word.encode() + b"\n")
            self.p.stdin.flush()
        except OSError:
            pass                    # the process ended: seen by the next line()

    def close(self):
        for pipe in (self.p.stdin,):
            try:
                pipe.close()
            except OSError:
                pass
        try:
            self.p.wait(5)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(self.p.pid, signal.SIGKILL)
            except OSError:
                pass
            self.p.wait()
        self.p.stdout.close()
        self.err.seek(0)
        said = self.err.read()
        self.err.close()
        return self.p.returncode, said


class FsCheck(backends.Backend):
    name, langs, method, adapter = "fscheck", ("csharp", "fsharp"), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: FsCheck generators for the declared parameter types (finite doubles, strings of at most "
             "12 characters, sequences of at most 12 elements) and constants written in the file, the requires clauses used "
             "as a filter, the clauses evaluated with exact integers on what the real function did; a passing run says "
             "nothing about other inputs")
    install = ("the NuGet package FsCheck unpacked in $ANYPROOF_TOOLS/fscheck/pkg; the .NET SDK brings the compilers and "
               "FSharp.Core.dll")
    EXAMPLES, SECONDS, EACH, SHRINK_SECONDS, SEED = 1000, 20, 10, 5, 20261227
    HOW = "Doubles were finite, strings at most 12 characters, sequences at most 12 elements"

    @staticmethod
    def dll():
        return installed("fscheck", "ANYPROOF_FSCHECK", [os.path.join(d, "FsCheck.dll") for d in ("net8.0", "netstandard2.1", "netstandard2.0")])

    def detect(self):
        dll = self.dll()
        return "FsCheck " + (package_version(dll) or "of unknown version") if dll and fsharp_folder() else None

    def check(self, text, lang, func, spec, options):
        dll, folder = self.dll(), fsharp_folder()
        if lang not in self.langs or not dll or not folder:
            return None
        wanted, seconds = int(options.get("examples", self.EXAMPLES)), int(options.get("seconds", self.SECONDS))
        if lang == "csharp":
            gens = lambda trees: nested([csharp_generator(t) for t in trees], "ApPair(%s, %s)")
            return Dotnet("FsCheck", USING, DRIVE, [dll, os.path.join(folder, "FSharp.Core.dll")], gens, "global::System.Tuple<%s, %s>",
                                 ("Item1", "Item2"), self.EACH, self.SHRINK_SECONDS).check(text, func, spec, wanted, seconds, self.SEED, self.HOW)
        return self.fsharp(text, func, spec, wanted, seconds, dll, folder)

    # --- F#
    def program(self, st, text, wanted):
        """(the user's file as it is compiled, the test program) or None."""
        meta = json.loads(st.lang.harness(text, st.fn, [], st.kinds, st.requires, st.ensures))
        head, mark, _ = meta["program"].rpartition("\n[<EntryPoint>]\n")
        if not mark or head.count("let one (w: IO.StreamWriter) (i: int) (e: JsonElement) : bool =") != 1 or head.count("open System.Text.Json\n") != 1:
            return None
        trees = [fs.parse_type(t) for _, t in st.fn["params"]]
        names = ["x" + ".Item2" * i + (".Item1" if i < len(trees) - 1 else "") for i in range(len(trees))]
        drive = FS_DRIVE
        pair = "(Gen.map2 (fun a b -> Tuple.Create(a, b)) %s %s)"
        for old, new in (("@INTS@", "; ".join("%dL" % v for v in shared.constants(text, -2 ** 63 + 1, 2 ** 63 - 1)) + "; Int64.MinValue"),
                         ("@WORDS@", "; ".join(json.dumps(w) for w in shared.words(text))),
                         ("@PLAIN@", nested([plain_type(t) for t in trees], "Tuple<%s, %s>")), ("@LISTED@", "; ".join("box %s" % n for n in names)),
                         ("@GENS@", nested([fsharp_generator(t) for t in trees], pair)), ("@TESTS@", str(5 * wanted)),
                         ("@REJECTED@", str(30 * wanted)), ("@SEED@", str(self.SEED))):
            drive = drive.replace(old, new)
        return meta["unit"], head.replace("open System.Text.Json\n", "open System.Text.Json\nopen FsCheck\nopen FsCheck.FSharp\n") + "\n" + drive

    def fsharp(self, text, func, spec, wanted, seconds, dll, folder):
        st = shared.stated(fs.LANGUAGE, text, func, spec)
        if st is None:
            return None
        try:
            made = self.program(st, text, wanted)
        except langtest.Unreadable:
            return None
        if made is None:
            return shared.open_("the test program of the F# plug-in does not have the form the FsCheck adapter was written for")
        dotnet = backends.find_tool("dotnet")
        _, ref, target, version = cs.sdk(dotnet)
        core = os.path.join(folder, "FSharp.Core.dll")
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            env = st.lang.environment(work)
            for name, body in (("unit.fs", made[0]), ("ap_harness.fs", made[1]), ("unit.runtimeconfig.json", json.dumps({"runtimeOptions": {
                    "tfm": target, "framework": {"name": "Microsoft.NETCore.App", "version": version},
                    "configProperties": {"System.GC.HeapHardLimit": 2 ** 31, "System.GC.Concurrent": False, "System.GC.Server": False,
                                         "System.Globalization.Invariant": True}}}))):
                with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
                    fh.write(body)
            refs = [os.path.join(ref, n + ".dll") for n in cs.REFERENCES + ("System.Text.Json", "System.Net.Requests", "System.Net.WebClient",
                                                                          "netstandard")]
            r, why = shared.run([dotnet, "exec", os.path.join(folder, "fsc.dll"), "--nologo", "--noframework", "--targetprofile:netcore",
                                 "--simpleresolution", "--target:exe", "--out:unit.dll", "--optimize+", "--crossoptimize-", "--debug-",
                                 "--nowin32manifest", "-r:" + core, "-r:" + dll] + ["-r:" + x for x in refs if os.path.isfile(x)]
                                + ["unit.fs", "ap_harness.fs"], 120, work, env)
            if r is None or r.returncode != 0:
                return shared.open_("the FsCheck test program could not be compiled: %s" % (why or shared.last_words(r)))
            for d in (dll, core):       # fsc leaves its own copy of FSharp.Core.dll in some cases
                if not os.path.exists(os.path.join(work, os.path.basename(d))):
                    os.symlink(d, os.path.join(work, os.path.basename(d)))
            mark = os.urandom(8).hex() + " "       # what the user's file prints cannot be taken for the program's lines
            talk = Talk([dotnet, "exec", "--runtimeconfig", "unit.runtimeconfig.json", "unit.dll", mark], work, env)
            try:
                got, trouble = self.converse(talk, st, wanted, seconds, mark)
            finally:
                code, said = talk.close()
        f = got.get("failure")
        if trouble == "ended":
            if "Stack overflow" in said and got["running"] is not None:
                f = {"inputs": got["running"], "first": (f or {}).get("first", got["running"]), "outcome": "a stack overflow, which ended the process"}
            else:
                return shared.open_("the FsCheck run ended without a result (exit status %s): %s" % (code, said.strip()[:200]))
        elif trouble == "hung":
            return shared.hung("FsCheck", dict(got, hung=json.dumps(got["running"])), self.EACH)
        elif trouble:
            return shared.open_("the FsCheck run did not complete: %s" % trouble)
        if f:
            return shared.reproduced("FsCheck", st, text, func, spec, shared.candidates(f), f["outcome"])
        return shared.verdict("FsCheck", st, spec, got, wanted, seconds, self.HOW)

    def converse(self, talk, st, wanted, seconds, mark):
        """Answers the program's questions until it ends. (counters, None or what went wrong)."""
        requires = [ast.parse(c, mode="eval").body for c in st.requires]
        ensures = [ast.parse(c, mode="eval").body for c in st.ensures]
        limits = [fs.LIMITS.get(fs.leaf(fs.parse_type(t))) for _, t in st.fn["params"]]
        got = {"tried": 0, "unmet": 0, "declined": 0, "partial": 0, "full": 0, "flaky": 0, "late": False,
               "held": [0] * len(ensures), "running": None}
        seen, end = set(), time.time() + seconds
        while True:
            line = talk.line(60)
            if line is None:
                return got, "FsCheck gave no sign for 60 seconds"
            if line == "":
                return got, "ended"
            if line.startswith("=" + mark):
                said = line[1 + len(mark):]
                if said not in ("passed", "failed", "exhausted"):
                    return got, "FsCheck ended with: " + (said or "nothing")[:300]
                if (said == "failed") != bool(got.get("failure")):
                    return got, "FsCheck reports %s and this process saw %s" % (said, "a failure" if got.get("failure") else "no failure")
                return got, None
            if not line.startswith("?" + mark):
                if not got["tried"]:
                    continue        # printed by a value of the user's file while it was initialised
                return got, "a line of the test program that is not understood: %s" % line[:120]
            failed = got.get("failure")
            if time.time() > end or not failed and got["full"] >= wanted:
                got["late"] = got["late"] or not failed and got["full"] < wanted
                talk.say("stop")
                continue
            got["tried"] += 1
            row = json.loads(line[1 + len(mark):])
            # the plug-in's own reading of requires: exact, and false where a clause has no value
            if not fs.admitted(st.params, [[fs.decode(v) for v in row]], st.kinds, limits, st.requires):
                got["unmet"] += 1
                talk.say("no")
                continue
            talk.say("yes")
            got["running"] = row
            rows = []
            for _ in range(3):
                line = talk.line(self.EACH)
                if line is None:
                    return got, "hung"
                if line == "":
                    return got, "ended"
                if line != "!":
                    try:
                        rows.append(json.loads(line))
                    except ValueError:
                        rows = []
            if len(rows) != 2 or not all(isinstance(x, dict) and "i" in x for x in rows) or "in" not in rows[0] or "st" not in rows[1]:
                return got, "the lines written around a call are not understood (does the function write to a stream it kept?)"
            got["running"] = None
            kind, said, clause = fs.judge(rows, 0, {"params": st.params, "cases": {"0": row}}, ensures)
            if kind == "stop":
                return got, said
            if kind == "err":
                if not failed:
                    end = min(end, time.time() + self.SHRINK_SECONDS)
                got["failure"] = {"inputs": row, "first": failed["first"] if failed else row,
                                  "outcome": said if clause is None else "returns " + said}
                talk.say("failed")
                continue
            if kind == "declined":
                got["declined"] += 1
                talk.say("skip")
                continue
            got["held"] = [a + b for a, b in zip(got["held"], said)]
            key = json.dumps(row)
            if key not in seen:
                seen.add(key)
                got["full" if all(said) else "partial"] += 1
            talk.say("held")


BACKEND = FsCheck()
