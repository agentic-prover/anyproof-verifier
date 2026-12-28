"""CsCheck: property-based testing of a C# method against its written contract.

The test program is the one of fscheck.py for C# (the harness of the C# language plug-in, with its table of
cases replaced), with CsCheck's generators and `Sample` in place of FsCheck's. CsCheck shrinks by drawing
further random inputs and keeping those that fail and are smaller, so the last failing input is the
smallest one. One thread and a fixed seed: a run can be repeated. What an input, a clause, an exception and
a refused file mean, what is counted as tested, and how a failure is run again before it is reported, is
written in fscheck.py and jqwik.py.
"""
import os

from .. import backends
from . import fscheck

DRIVE = r"""
        static global::CsCheck.Gen<int> ApGenInt()
        {
            var near = new global::System.Collections.Generic.List<int>();
            foreach (long v in ApInts) { if (v == (int)v) near.Add((int)v); }
            return global::CsCheck.Gen.Frequency((4, global::CsCheck.Gen.Int[-10, 10]), (4, global::CsCheck.Gen.Int), (2, global::CsCheck.Gen.OneOf(near.ToArray())));
        }
        static global::CsCheck.Gen<long> ApGenLong()
        {
            return global::CsCheck.Gen.Frequency((4, global::CsCheck.Gen.Long[-10, 10]), (4, global::CsCheck.Gen.Long), (2, global::CsCheck.Gen.OneOf(ApInts)));
        }
        static global::CsCheck.Gen<bool> ApGenBool() { return global::CsCheck.Gen.Bool; }
        static global::CsCheck.Gen<double> ApGenDouble()
        {
            return global::CsCheck.Gen.Frequency((1, global::CsCheck.Gen.Int[-1000, 1000].Select(x => x / 8.0)), (1, global::CsCheck.Gen.Double.Select(x => double.IsFinite(x) ? x : 0.0)));
        }
        static global::CsCheck.Gen<string> ApGenString()
        {
            return global::CsCheck.Gen.Frequency((4, global::CsCheck.Gen.Char["ab0 9A-z."].Array[0, 6].Select(x => new string(x))), (3, global::CsCheck.Gen.String[0, 12]),
                (1, global::CsCheck.Gen.OneOf(ApWords)));
        }
        static global::CsCheck.Gen<T[]> ApGenArray<T>(global::CsCheck.Gen<T> of, bool ordered)
        {
            global::CsCheck.Gen<T[]> some = of.Array[0, 12];
            if (!ordered) return some;
            return global::CsCheck.Gen.Frequency((3, some), (1, some.Select(x => { T[] y = (T[])x.Clone(); global::System.Array.Sort(y, global::System.Collections.Generic.Comparer<T>.Create((p, q) =>
                p is string ? string.CompareOrdinal((string)(object)p, (string)(object)q) : global::System.Collections.Generic.Comparer<T>.Default.Compare(p, q))); return y; })));
        }
        static global::CsCheck.Gen<global::System.Tuple<A, B>> ApPair<A, B>(global::CsCheck.Gen<A> a, global::CsCheck.Gen<B> b)
        {
            return global::CsCheck.Gen.Select(a, b, (x, y) => global::System.Tuple.Create(x, y));
        }

        static string ApDrive()
        {
            long calls = 0;
            string said = null;
            try
            {
                global::CsCheck.Check.Sample(%(gens)s, x =>
                {
                    calls++;
                    if (ApOver() || !ApFine(ApList_(x))) return true;
                    int r = ApStep(x);
                    if (r == 3) ApEnd = global::System.Math.Min(ApEnd, global::System.Environment.TickCount64 + %(shrink)d * 1000L);
                    return r != 3;
                }, iter: 30 * %(wanted)dL, threads: 1, seed: "%(seed)s", print: x => "");
            }
            catch (global::CsCheck.CsCheckException e) { said = e.Message; }
            if (calls == 0) return "CsCheck ran nothing" + (said == null ? "" : ": " + said);
            if ((said != null) != (ApFailed != null)) return "CsCheck and the test program do not agree on whether a call failed: " + (said ?? "it reports none");
            return null;
        }
"""


class CsCheck(backends.Backend):
    name, langs, method, adapter = "cscheck", ("csharp",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: CsCheck generators for the declared parameter types (finite doubles, strings of at most "
             "12 characters, sequences of at most 12 elements) and constants written in the file, the requires clauses used "
             "as a filter, the clauses evaluated with exact integers on what the real method did; a passing run says "
             "nothing about other inputs")
    install = "the NuGet package CsCheck unpacked in $ANYPROOF_TOOLS/cscheck/pkg (its assemblies are for .NET 10 and later)"
    EXAMPLES, SECONDS, EACH, SHRINK_SECONDS = 1000, 20, 10, 5
    SEED = "0N0XIzNsQ0O2"           # CsCheck's own notation

    @staticmethod
    def dll():
        target = fscheck.cs.sdk(backends.find_tool("dotnet"))[2]
        return target and fscheck.installed("cscheck", "ANYPROOF_CSCHECK", [os.path.join(target, "CsCheck.dll")])

    def detect(self):
        dll = self.dll()
        return "CsCheck " + (fscheck.package_version(dll) or "of unknown version") if dll else None

    def check(self, text, lang, func, spec, options):
        dll = self.dll()
        if lang != "csharp" or not dll:
            return None
        gens = lambda trees: fscheck.nested([fscheck.csharp_generator(t) for t in trees], "ApPair(%s, %s)")
        return fscheck.Dotnet("CsCheck", "    using CsCheck;\n", DRIVE, [dll], gens, "global::System.Tuple<%s, %s>", ("Item1", "Item2"),
                              self.EACH, self.SHRINK_SECONDS).check(
            text, func, spec, int(options.get("examples", self.EXAMPLES)), int(options.get("seconds", self.SECONDS)), self.SEED,
            "Doubles were finite, strings at most 12 characters, sequences at most 12 elements")


BACKEND = CsCheck()
