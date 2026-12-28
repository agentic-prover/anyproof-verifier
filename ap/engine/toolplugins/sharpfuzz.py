"""SharpFuzz: coverage-guided fuzzing (afl-fuzz for .NET) of a C# method against its written contract.

The test program is the one of fscheck.py for C# (the harness of the C# language plug-in, with its table of cases replaced).
Its input is what afl-fuzz sends: the bytes are decoded to values of the declared parameter types. The assembly is compiled,
SharpFuzz's own command line instruments the namespace or class the method is in (of the harness only the decoder, because
afl-fuzz refuses a program in which no branch at all is reported), and afl-fuzz (AFL++) runs
the program with SharpFuzz's `Fuzzer.Run`, so an input that reaches a new branch is kept and changed further.

The program counts, and writes its counters to a file, exactly as under FsCheck. When it has seen a failure, or enough inputs,
it writes the file and ends with an exception; afl-fuzz stops at the first crash. afl-fuzz does not shrink. A stack overflow
ends the process before anything is written: the input afl-fuzz saved is then run once more, alone, and read from its log.

A method with a loop, or one that calls itself, gets integers between -1000 and 1000 and the constants of the file below a million only. What
an input, a clause, an exception and a refused file mean, what is counted as tested, and how a failure is run again before it
is reported, is written in fscheck.py and jqwik.py.
"""
import json
import os
import re
import subprocess
import tempfile
import types

from .. import backends, langtest, procs
from . import fscheck

cs, shared = fscheck.cs, fscheck.shared

DRIVE = r"""
        sealed class ApBytes
        {
            readonly byte[] b; int at;
            public ApBytes(byte[] x) { b = x; }
            public int Byte() { return at < b.Length ? b[at++] : 0; }
            public int Below(int n) { return Byte() %% n; }
            public long Whole(int bytes) { long v = 0; for (int i = 0; i < bytes; i++) v = v << 8 | (long)Byte(); return v; }
        }
        static readonly bool ApWide = %(wide)s;
        static long ApDrawLong(ApBytes p, bool narrow)
        {
            int how = p.Below(8);
            if (how < 3) return p.Below(21) - 10;
            if (how < 5)
            {
                long v = ApInts[(int)(p.Whole(2) %% ApInts.Length)];
                return (!narrow || v == (int)v) && (ApWide || global::System.Math.Abs(v / 2) < 500000L) ? v : 0;
            }
            if (!ApWide || how == 5) return p.Whole(2) %% 2001 - 1000;
            if (how == 6) return (int)p.Whole(4);
            return narrow ? (p.Below(2) == 0 ? int.MinValue : int.MaxValue) : p.Whole(8);
        }
        static int ApGenInt(ApBytes p) { return (int)ApDrawLong(p, true); }
        static long ApGenLong(ApBytes p) { return ApDrawLong(p, false); }
        static bool ApGenBool(ApBytes p) { return p.Below(2) == 1; }
        static double ApGenDouble(ApBytes p) { double d = p.Below(3) < 2 ? ApDrawLong(p, true) / 8.0 : global::System.BitConverter.Int64BitsToDouble(p.Whole(8)); return double.IsFinite(d) ? d : 0.0; }
        static string ApGenString(ApBytes p)
        {
            int how = p.Below(8);
            if (how == 0) return ApWords[p.Below(ApWords.Length)];
            var s = new global::System.Text.StringBuilder();
            for (int n = p.Below(13); n > 0; n--)
            {
                char c = (char)(how == 1 ? p.Whole(2) : p.Below(96) + 32);
                s.Append(char.IsSurrogate(c) ? '?' : c);
            }
            return s.ToString();
        }
        static T[] ApGenArray<T>(ApBytes p, global::System.Func<ApBytes, T> of)
        {
            var r = new T[p.Below(9)];
            for (int i = 0; i < r.Length; i++) r[i] = of(p);
            return r;
        }

        static string ApDrive()
        {
            global::SharpFuzz.Fuzzer.Run((global::System.IO.Stream s) =>
            {
                var m = new global::System.IO.MemoryStream();
                s.CopyTo(m);
                var p = new ApBytes(m.ToArray());
                var x = %(gens)s;
                if (ApOver() || ApStep(x) == 3) { ApWrite(null, null); throw new ApExc("the end of the run"); }
            });
            return null;
        }
"""
GEN = {"int": "ApGenInt", "long": "ApGenLong", "bool": "ApGenBool", "double": "ApGenDouble", "string": "ApGenString"}


def decoder(tree):
    """A C# function from ApBytes to a value in plain form (every sequence an array)."""
    if isinstance(tree, str):
        return GEN[tree]
    return "ap_p%d => ApGenArray<%s>(ap_p%d, %s)" % (depth(tree), fscheck.plain_type(tree[1]), depth(tree), decoder(tree[1]))


def depth(tree):
    return 0 if isinstance(tree, str) else 1 + depth(tree[1])


def draw(tree):
    return "%s(p)" % GEN[tree] if isinstance(tree, str) else "ApGenArray<%s>(p, %s)" % (fscheck.plain_type(tree[1]), decoder(tree[1]))


class SharpFuzz(backends.Backend):
    name, langs, method, adapter = "sharpfuzz", ("csharp",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: afl-fuzz's bytes decoded to values of the declared parameter types (finite doubles, strings of "
             "at most 12 characters, sequences of at most 8 elements), guided by the branches the method executed, the requires "
             "clauses used as a filter, the clauses evaluated with exact integers on what the real method did; a passing run says "
             "nothing about other inputs")
    install = ("AFL++ (afl-fuzz on the PATH), the .NET SDK, and the NuGet packages SharpFuzz, SharpFuzz.Common and SharpFuzz.CommandLine "
               "unpacked in $ANYPROOF_TOOLS/sharpfuzz/pkg, /common and /cli")
    WANTED, SECONDS, EACH, SEED = 100000, 20, 10, 20261228

    @staticmethod
    def parts():
        """(SharpFuzz.dll, SharpFuzz.Common.dll, the command line), or None."""
        for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]):
            d = os.path.join(base, "sharpfuzz")
            found = [os.path.join(d, "pkg", "lib", "netstandard2.0", "SharpFuzz.dll"), os.path.join(d, "common", "lib", "netstandard2.0", "SharpFuzz.Common.dll")]
            tools = os.path.join(d, "cli", "tools")
            target = cs.sdk(backends.find_tool("dotnet"))[2]
            cli = target and os.path.join(tools, target, "any", "SharpFuzz.CommandLine.dll")
            if cli and all(os.path.isfile(x) for x in found + [cli]):
                return found + [cli]
        return None

    def detect(self):
        parts = self.parts() if backends.find_tool("afl-fuzz") and backends.find_tool("dotnet") else None
        return "SharpFuzz %s with afl-fuzz" % (fscheck.package_version(parts[0]) or "of unknown version") if parts else None

    def program(self, st, text, wanted, seconds):
        """(the program or None, whether integers are kept small)"""
        as64 = types.SimpleNamespace(name="go", functions=st.lang.functions, int_range=st.lang.int_range)
        fn = dict(st.fn, params=[(p, "int") for p in st.params])        # the core's test for a loop or a recursion
        wide = langtest.at_the_limits(as64, text, fn, ["int"] * len(st.params), self.SEED, 1) is not None
        gens = lambda trees: fscheck.nested([draw(t) for t in trees], "global::System.Tuple.Create(%s, %s)")
        drive = DRIVE.replace("%(wide)s", "true" if wide else "false")
        made = fscheck.Dotnet("SharpFuzz", "", drive, self.parts()[:1], gens, "global::System.Tuple<%s, %s>", ("Item1", "Item2"),
                              self.EACH).program(st, text, wanted, seconds, self.SEED)
        return made, not wide and any("int" in k for k in st.kinds)

    def check(self, text, lang, func, spec, options):
        parts = self.parts()
        if lang != "csharp" or not parts or not backends.find_tool("afl-fuzz") or re.search(r"\bSharpFuzz\b", text):
            return None
        st = shared.stated(cs.LANGUAGE, text, func, spec)
        if st is None:
            return None
        wanted, seconds = int(options.get("examples", self.WANTED)), int(options.get("seconds", self.SECONDS))
        dotnet = backends.find_tool("dotnet")
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            try:
                program, small = self.program(st, text, wanted, seconds)
            except langtest.Unreadable:
                return None
            if program is None:
                return shared.open_("the test program of the C# plug-in does not have the form the SharpFuzz adapter was written for")
            path, out, file = os.path.join(work, st.lang.file), os.path.join(work, "out"), os.path.join(work, "result.json")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(program)
            os.mkdir(os.path.join(work, "in"))
            for i, seed in enumerate((b"\0" * 8, bytes(range(64)), b"\x02\x0b\x05\x01\x0c" * 8)):
                with open(os.path.join(work, "in", "seed%d" % i), "wb") as fh:
                    fh.write(seed)
            (build, limit), _ = st.lang.command(path, work)
            env = st.lang.environment(work)
            env = {k: v for k, v in env.items() if not k.startswith(("AFL_", "__AFL", "SHARPFUZZ", "__SHARPFUZZ", "__LIBFUZZER"))}
            r, why = shared.run(build + ["System.Threading", "System.Threading.Thread", "netstandard", parts[0][:-4]], limit, work, env)
            if r is None or r.returncode != 0:
                return shared.open_("the SharpFuzz test program could not be compiled: %s" % (why or shared.last_words(r)))
            unit = os.path.join(work, "unit.dll")
            prefix = re.sub(r"^global::", "", st.fn["csharp"]["call"]).split(".")[0]
            r, why = shared.run([dotnet, "exec", parts[2], unit, prefix, "ApHarnessNs.ApHarness/ApBytes"], 60, work, env)
            if r is None or r.returncode != 0 or "Common" not in self.names(unit):
                return shared.open_("SharpFuzz could not instrument the assembly: %s" % (why or shared.last_words(r)))
            for d in parts[:2]:
                os.symlink(d, os.path.join(work, os.path.basename(d)))
            run = [os.path.realpath(dotnet), "exec", "--runtimeconfig", os.path.join(work, "unit.runtimeconfig.json"), unit, file]
            afl = dict(env, AFL_SKIP_BIN_CHECK="1", AFL_NO_UI="1", AFL_SKIP_CPUFREQ="1", AFL_NO_AFFINITY="1", AFL_NO_COLOR="1",
                       AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES="1", AFL_BENCH_UNTIL_CRASH="1", AFL_FORKSRV_INIT_TMOUT="60000", AFL_NO_AUTODICT="1")
            try:
                r = procs.run([backends.find_tool("afl-fuzz"), "-i", os.path.join(work, "in"), "-o", out, "-s", "1", "-V", str(seconds + 5),
                               "-t", str((self.EACH + 5) * 1000), "-m", "none", "-G", "200", "--"] + run, seconds + self.EACH + 90, work, afl)
            except subprocess.TimeoutExpired as e:
                return shared.open_("afl-fuzz did not finish in %d seconds" % e.timeout)
            except (OSError, UnicodeDecodeError) as e:
                return shared.open_("afl-fuzz could not run: %s" % str(e)[:140])
            got = shared.read(work)
            if got is None:
                return self.ended(st, text, func, spec, work, out, run, env, r)
        if got.get("hung"):
            return shared.hung("SharpFuzz", got, self.EACH)
        if got.get("error"):
            return shared.open_("the SharpFuzz run did not complete: %s" % got["error"])
        f = got.get("failure")
        if f:
            return shared.reproduced("SharpFuzz", st, text, func, spec, shared.candidates(f), f["told"]["outcome"])
        how = "Doubles were finite, strings at most 12 characters, sequences at most 8 elements"
        if small:
            how += "; integers were constants of the file below a million or between -1000 and 1000, because the method has a loop or calls itself"
        return shared.verdict("SharpFuzz", st, spec, got, wanted, seconds, how)

    @staticmethod
    def names(dll):
        with open(dll, "rb") as fh:
            return "Common" if b"SharpFuzz.Common" in fh.read() else ""

    def ended(self, st, text, func, spec, work, out, run, env, r):
        """No counters were written: the process died, most often of a stack overflow. The saved input is run alone."""
        folder = os.path.join(out, "default", "crashes")
        saved = sorted(n for n in (os.listdir(folder) if os.path.isdir(folder) else []) if n.startswith("id"))
        # a seed that ends the process is refused by afl-fuzz and not saved
        paths = [os.path.join(folder, n) for n in saved[:1]] or [os.path.join(work, "in", n) for n in sorted(os.listdir(os.path.join(work, "in")))]
        for path in paths:
            with open(path, "rb") as fh:
                try:
                    one = procs.call(run, stdin=fh, capture_output=True, timeout=self.EACH + 30, cwd=work, env=env)
                except (OSError, subprocess.TimeoutExpired):
                    continue
            err = one.stderr.decode("utf-8", "replace")
            rows = [x for x in err.split("\n") if x.startswith(("ap-case ", "ap-in ", "ap-out"))]
            if "Stack overflow" in err and rows and rows[-1].startswith("ap-in "):
                case = json.loads([x for x in rows if x.startswith("ap-case ")][-1][len("ap-case "):])
                return shared.reproduced("SharpFuzz", st, text, func, spec, [shared.decode(case)], "a stack overflow, which ended the process")
        said = [x.strip() for x in (r.stdout + "\n" + r.stderr).split("\n") if "ABORT" in x or "rror" in x]
        return shared.open_("the SharpFuzz run ended without a result: %s" % (said or ["afl-fuzz gave no reason"])[0][:200])


BACKEND = SharpFuzz()
