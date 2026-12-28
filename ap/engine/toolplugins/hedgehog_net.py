"""Hedgehog for .NET: property-based testing with integrated shrinking of a C# method or an F# function against its contract.

The test programs are those of fscheck.py, with Hedgehog's generators and runner in place of FsCheck's: for C# the harness of
the C# language plug-in, for F# the conversation in which this process evaluates the clauses with exact integers. What an
input, a clause, an exception and a refused file mean, what is counted as tested, and how a failure is run again before it is
reported, is written there and in jqwik.py.

Hedgehog shrinks along the tree that made a value and keeps the first smaller value that fails, so the last failing input is
the smallest it reached. It gives up after 100 discarded inputs; an input that does not satisfy `requires` is therefore
answered as passing here and counted apart. The seed is fixed.
"""
import json
import os
import re

from .. import backends
from . import fscheck

# ------------------------------------------------------------------ C#

DRIVE = r"""
        static global::Hedgehog.Gen<T> ApMix<T>(params (int, global::Hedgehog.Gen<T>)[] of) { return global::Hedgehog.Linq.Gen.Frequency(of); }
        static global::Hedgehog.Gen<int> ApGenInt()
        {
            var near = new global::System.Collections.Generic.List<int>();
            foreach (long v in ApInts) { if (v == (int)v) near.Add((int)v); }
            return ApMix((4, global::Hedgehog.Linq.Gen.Int32(global::Hedgehog.Linq.Range.Constant(0, -10, 10))),
                (4, global::Hedgehog.Linq.Gen.Int32(global::Hedgehog.Linq.Range.ConstantBoundedInt32())), (2, global::Hedgehog.Linq.Gen.Item(near.ToArray())));
        }
        static global::Hedgehog.Gen<long> ApGenLong()
        {
            return ApMix((4, global::Hedgehog.Linq.Gen.Int64(global::Hedgehog.Linq.Range.Constant(0L, -10L, 10L))),
                (4, global::Hedgehog.Linq.Gen.Int64(global::Hedgehog.Linq.Range.ConstantBoundedInt64())), (2, global::Hedgehog.Linq.Gen.Item(ApInts)));
        }
        static global::Hedgehog.Gen<bool> ApGenBool() { return global::Hedgehog.FSharp.GenPrimitives.Gen.@bool; }
        static global::Hedgehog.Gen<double> ApGenDouble()
        {
            return ApMix((1, global::Hedgehog.Linq.Gen.Int32(global::Hedgehog.Linq.Range.Constant(0, -1000, 1000)).Select(x => x / 8.0)),
                (1, global::Hedgehog.Linq.Gen.Double(global::Hedgehog.Linq.Range.Constant(0.0, -1e300, 1e300))));
        }
        static global::Hedgehog.Gen<string> ApText(global::Hedgehog.Gen<char> of, int most) { return of.String(global::Hedgehog.Linq.Range.Constant(0, 0, most)); }
        static global::Hedgehog.Gen<string> ApGenString()
        {
            return ApMix((4, ApText(global::Hedgehog.Linq.Gen.Item("ab0 9A-z.".ToCharArray()), 6)), (3, ApText(global::Hedgehog.FSharp.GenPrimitives.Gen.unicode, 12)),
                (1, global::Hedgehog.Linq.Gen.Item(ApWords)));
        }
        static global::Hedgehog.Gen<T[]> ApGenArray<T>(global::Hedgehog.Gen<T> of, bool ordered)
        {
            var some = of.Array(global::Hedgehog.Linq.Range.Constant(0, 0, 14));
            if (!ordered) return some;
            return ApMix((3, some), (1, some.Select(x => { T[] y = (T[])x.Clone(); global::System.Array.Sort(y, global::System.Collections.Generic.Comparer<T>.Create((p, q) =>
                p is string ? string.CompareOrdinal((string)(object)p, (string)(object)q) : global::System.Collections.Generic.Comparer<T>.Default.Compare(p, q))); return y; })));
        }
        static global::Hedgehog.Gen<global::System.Tuple<A, B>> ApPair<A, B>(global::Hedgehog.Gen<A> a, global::Hedgehog.Gen<B> b)
        {
            return a.Select((x, y) => global::System.Tuple.Create(x, y), b);
        }

        static string ApDrive()
        {
            long calls = 0;
            global::System.Func<%(plain)s, bool> holds = x =>
            {
                calls++;
                if (ApOver() || !ApFine(ApList_(x))) return true;
                int r = ApStep(x);
                if (r == 3) ApEnd = global::System.Math.Min(ApEnd, global::System.Environment.TickCount64 + %(shrink)d * 1000L);
                return r != 3;
            };
            var contract = global::Hedgehog.FSharp.Property.map(global::Microsoft.FSharp.Core.FuncConvert.FromFunc(holds), %(gens)s.ForAll());
            var set = global::Hedgehog.PropertyConfig.withSeed(global::Hedgehog.SeedModule.@from(%(seed)dUL),
                global::Hedgehog.PropertyConfig.withTests(8 * %(wanted)d, global::Hedgehog.PropertyConfig.Default));
            var said = global::Hedgehog.FSharp.Property.reportBoolWith(set, contract);
            if (calls == 0) return "Hedgehog ran nothing";
            if (said.Status.IsFailed != (ApFailed != null) || !said.Status.IsFailed && !said.Status.IsOK)
                return "Hedgehog and the test program do not agree on whether a call failed: " + said.Status;
            return null;
        }
"""

# ------------------------------------------------------------------ F#: the parts of fscheck.py's program that name FsCheck

FS_GENS = r"""let ints : int64[] = [| @INTS@ |]
let words : string[] = [| @WORDS@ |]
let genInt : Gen<int> =
    Gen.frequency [ 4, Gen.int32 (Range.constantFrom 0 -10 10); 4, Gen.int32 (Range.constantBounded ())
                    2, Gen.item (ints |> Array.filter (fun v -> v = int64 (int v)) |> Array.map int) ]
let genInt64 : Gen<int64> =
    Gen.frequency [ 4, Gen.int64 (Range.constantFrom 0L -10L 10L); 4, Gen.int64 (Range.constantBounded ()); 2, Gen.item ints ]
let genBigint : Gen<bigint> = Gen.frequency [ 3, Gen.map (fun (a: int64) -> bigint a) genInt64; 1, Gen.map2 (fun (a: int64) (b: int64) -> bigint a * bigint b) genInt64 genInt64 ]
let genBool : Gen<bool> = Gen.bool
let genFloat : Gen<float> =
    Gen.frequency [ 1, (Gen.int32 (Range.constantFrom 0 -1000 1000) |> Gen.map (fun x -> float x / 8.0)); 1, Gen.double (Range.constantFrom 0.0 -1e300 1e300) ]
let genString : Gen<string> =
    Gen.frequency [ 4, Gen.string (Range.constant 0 6) (Gen.item "ab0 9A-z."); 3, Gen.string (Range.constant 0 12) Gen.unicode; 1, Gen.item words ]
let genArray (ordered: bool) (g: Gen<'t>) : Gen<'t[]> =
    let some = Gen.array (Range.constant 0 14) g
    if ordered then Gen.frequency [ 3, some; 1, Gen.map Array.sort some ] else some

"""

FS_RUN = r"""            let property (x: @PLAIN@) =
                if not (listed x |> List.forall fine) then true else
                let row = args (listed x)
                match ask ("?" + argv.[0] + row) with
                | "stop" | "no" -> true
                | _ ->
                    one w 0 (JsonDocument.Parse(row).RootElement) |> ignore
                    ask "!" <> "failed"
            let config = PropertyConfig.defaults |> PropertyConfig.withTests (@TESTS@ * 1<tests>) |> PropertyConfig.withSeed (Seed.from @SEED@UL)
            let result = @GENS@ |> Gen.map (fun x -> x) |> Property.forAll' |> Property.map property |> Property.reportBoolWith config
            match result.Status with
            | OK -> "passed"
            | Failed _ -> "failed"
            | GaveUp -> "exhausted"
"""


def fs_drive():
    """fscheck.py's F# program with Hedgehog in place of FsCheck, or None when that program has another form."""
    text = fscheck.FS_DRIVE
    marks = ("let ints : int64[]", "let rec fine", "type Runner() =", "[<EntryPoint>]", "            let typed = ArbMap", "        with e ->")
    at = [text.find(m) for m in marks]
    if -1 in at or at != sorted(at) or any(text.count(m) != 1 for m in marks):
        return None
    return text[:at[0]] + FS_GENS + text[at[1]:at[2]] + text[at[3]:at[4]] + FS_RUN + text[at[5]:]


class HedgehogNet(fscheck.FsCheck):
    name = "hedgehog-net"
    trust = ("generated inputs only: Hedgehog generators for the declared parameter types (finite doubles, strings of at most "
             "12 characters, sequences of at most 14 elements) and constants written in the file, the requires clauses used "
             "as a filter, the clauses evaluated with exact integers on what the real function did; a passing run says "
             "nothing about other inputs")
    install = ("the NuGet package Hedgehog unpacked in $ANYPROOF_TOOLS/hedgehog-dotnet/pkg (.NET 8 or later); the .NET SDK brings the "
               "compilers and FSharp.Core.dll")

    @staticmethod
    def dll():
        return fscheck.installed("hedgehog-dotnet", "ANYPROOF_HEDGEHOG_NET", [os.path.join("net8.0", "Hedgehog.dll")])

    def detect(self):
        dll = self.dll()
        return "Hedgehog " + (fscheck.package_version(dll) or "of unknown version") if dll and fscheck.fsharp_folder() else None

    def check(self, text, lang, func, spec, options):
        dll, folder = self.dll(), fscheck.fsharp_folder()
        if lang not in self.langs or not dll or not folder or re.search(r"\bHedgehog\b", text):
            return None                 # with a name of the library a file could put its own class in its place
        wanted, seconds = int(options.get("examples", self.EXAMPLES)), int(options.get("seconds", self.SECONDS))
        if lang == "fsharp":
            got = self.fsharp(text, func, spec, wanted, seconds, dll, folder)
            for row in [got or {}] + (got or {}).get("failures", []):       # the sentences are written in fscheck.py
                if row.get("reason"):
                    row["reason"] = row["reason"].replace("FsCheck", "Hedgehog")
            return got
        gens = lambda trees: fscheck.nested([fscheck.csharp_generator(t) for t in trees], "ApPair(%s, %s)")
        return fscheck.Dotnet("Hedgehog", "    using Hedgehog.Linq;\n", DRIVE, [dll, os.path.join(folder, "FSharp.Core.dll")], gens,
                              "global::System.Tuple<%s, %s>", ("Item1", "Item2"), self.EACH, self.SHRINK_SECONDS).check(
            text, func, spec, wanted, seconds, self.SEED, self.HOW)

    def program(self, st, text, wanted):
        fs, shared, drive = fscheck.fs, fscheck.shared, fs_drive()
        meta = json.loads(st.lang.harness(text, st.fn, [], st.kinds, st.requires, st.ensures))
        head, mark, _ = meta["program"].rpartition("\n[<EntryPoint>]\n")
        if drive is None or not mark or head.count("open System.Text.Json\n") != 1:
            return None
        trees = [fs.parse_type(t) for _, t in st.fn["params"]]
        names = ["x" + ".Item2" * i + (".Item1" if i < len(trees) - 1 else "") for i in range(len(trees))]
        pair = "(Gen.map2 (fun a b -> Tuple.Create(a, b)) %s %s)"
        for old, new in (("@INTS@", "; ".join("%dL" % v for v in shared.constants(text, -2 ** 63 + 1, 2 ** 63 - 1)) + "; Int64.MinValue"),
                         ("@WORDS@", "; ".join(json.dumps(w) for w in shared.words(text))),
                         ("@PLAIN@", fscheck.nested([fscheck.plain_type(t) for t in trees], "Tuple<%s, %s>")),
                         ("@LISTED@", "; ".join("box %s" % n for n in names)),
                         ("@GENS@", fscheck.nested([fscheck.fsharp_generator(t) for t in trees], pair)), ("@TESTS@", str(8 * wanted)),
                         ("@SEED@", str(self.SEED))):
            drive = drive.replace(old, new)
        return meta["unit"], head.replace("open System.Text.Json\n", "open System.Text.Json\nopen Hedgehog\nopen Hedgehog.FSharp\n") + "\n" + drive


BACKEND = HedgehogNet()
