"""kiri_check (pub.dev/packages/kiri_check): property-based testing with shrinking, for Dart. A test, never a proof.

The program is the one of the Dart language plug-in, unchanged but for its last part: the user's file, the exact evaluation of
the clauses, the typed forwarder to the function, and the one function that runs a case and judges it. Where the plug-in has
a table of cases, kiri_check's `forAll` makes the arguments here and shrinks a failing input. So a clause, an exception and a
refused file mean what they mean to the plug-in.

kiri_check runs inside `package:test`, whose report is not read: a property that was falsified can end with only a printed
line. The program keeps its own account and writes it to a file. It also writes each input to a file before the call, so a
call that does not return is known by its input. Integers are kiri_check's own weighted ones (many small, the ends of the
64-bit range as edge cases) and constants of the file; a function with a loop, or one that calls itself, gets integers between
-1000 and 1000 and the constants of the file below a million. The seed is fixed.
"""
import json
import os
import re
import subprocess
import tempfile

from .. import backends, langtest, procs
from ..langplugins import dart as plug

MAIN = r"""
class ApKiriFailed implements Exception {}

void main() {
  final Set<String> apSeen = <String>{};
  final Stopwatch apClock = Stopwatch()..start();
  final ap_io.RandomAccessFile apNow = ap_io.File(@NOW@).openSync(mode: ap_io.FileMode.write);
  bool apBad = false;
  int apBefore = 0;
  int apMade = 0;
  void apWrite(String? apInputs) {
    ap_io.File(@OUT@).writeAsStringSync(ap_conv.jsonEncode(<String, dynamic>{
      "distinct": apSeen.length, "made": apMade, "met": apMet, "ran": apInputs == null ? apRan : apBefore, "held": apHeld,
      "inputs": apInputs == null ? null : ap_conv.jsonDecode(apInputs), "told": apFail == null ? null : ap_conv.jsonDecode(apFail!)}));
  }
  ap_kiri.property("contract", () {
    ap_kiri.forAll(@GEN@, (apV) {
      if (!apBad && (apSeen.length >= @WANTED@ || apClock.elapsedMilliseconds > @SECONDS@000)) return;
      final String apText = ap_conv.jsonEncode(<dynamic>[@ARGS@]);
      apNow.setPositionSync(0);
      apNow.writeStringSync(apText + "\n");
      apMade++;
      apFail = null;
      final int apStart = apRan;
      ap_async.runZoned(() { apOne(0, @ARGS@); },
          zoneSpecification: ap_async.ZoneSpecification(print: (apS, apP, apZ, apL) { }));
      if (apFail != null) {
        if (!apBad) apBefore = apStart;
        apBad = true;
        apWrite(apText);
        throw ApKiriFailed();
      }
      if (apRan > apStart) apSeen.add(apText);
    }, maxExamples: @TRIES@, maxTries: @TRIES@, maxShrinkingTries: 1000, seed: @SEED@, tearDownAll: () { if (!apBad) apWrite(null); });
  });
}
"""


class KiriCheck(backends.Backend):
    name, langs, method, adapter = "kiri-check", ("dart",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: kiri_check's generators for the parameter types (finite doubles, strings of at most 12 "
             "characters, lists of at most 14 elements), the requires clauses used as a filter, and the clauses evaluated with "
             "exact integers by AnyProof's Dart harness; a passing run says nothing about other inputs")
    install = ("dart 3.4 or later, and `dart pub get` run once in $ANYPROOF_TOOLS/kiri_check/pkg, whose pubspec.yaml depends on "
               "kiri_check")
    SEED, WANTED, SECONDS, EACH = 20261228, 1000, 15, 10

    def packages(self):
        """(the package configuration that has kiri_check, its version), or None."""
        for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")]):
            path = os.path.join(base, "kiri_check", "pkg", ".dart_tool", "package_config.json")
            try:
                with open(path, encoding="utf-8") as fh:
                    known = {p["name"]: p["rootUri"] for p in json.load(fh)["packages"]}
            except (OSError, ValueError, KeyError, TypeError):
                continue
            m = re.search(r"kiri_check-([\w.+-]+)/?$", known.get("kiri_check", ""))
            if m and "test" in known:
                return os.path.realpath(path), m.group(1)
        return None

    def detect(self):
        found, exe = self.packages(), backends.find_tool("dart")
        if not found or not exe:
            return None
        dart = re.search(r"\d+\.\d+\.\d+", backends._version([exe, "--version"]) or "")
        return "kiri_check %s%s" % (found[1], " with Dart %s" % dart.group(0) if dart else "")

    def generator(self, tree, pool, wide, words):
        k = "ap_kiri."
        if tree == "bool":
            return k + "boolean()"
        if tree == "int":
            span = "min: (%d), max: %d" % ((-2 ** 63, 2 ** 63 - 1) if wide else (-1000, 1000))
            return "%sfrequency([(4, %sinteger(%s)), (1, %sconstantFrom<int>([%s]))]).map<int>((x) => x as int)" % (k, k, span, k, ", ".join(plug.value(v, "int") for v in pool))
        if tree == "double":
            return ("%sfrequency([(3, %sfloat(min: -1000.0, max: 1000.0)), (1, %sfloat(nan: false, infinity: false)), "
                    "(2, %sconstantFrom<double>([0.0, 1.0, (-1.0), 0.5, 2.5]))]).map<double>((x) => x as double)" % (k, k, k, k))
        if tree == "String":
            return ("%sfrequency([(4, %sstring(minLength: 0, maxLength: 12, characterSet: ap_kiri.CharacterSet.all(ap_kiri.CharacterEncoding.ascii))), "
                    "(1, %sconstantFrom<String>([%s]))]).map<String>((x) => x as String)" % (k, k, k, ", ".join(plug.string_literal(w) for w in words)))
        return "%slist<%s>(%s, minLength: 0, maxLength: 14)" % (k, plug.type_text(tree[1]), self.generator(tree[1], pool, wide, words))

    def program(self, text, func, spec, work, wanted, seconds):
        """(the program, the function, whether integers are kept small), or None when the contract cannot be stated exactly."""
        L = plug.LANGUAGE
        if spec.get("raises") or re.search(r"\bap_\w+|\bpackage:", text) or any(re.search(p, text, re.M) for p in L.refuse):
            return None
        fn = next((f for f in L.functions(text) if f["name"] == func), None)
        kinds = [L.kind(t) if t else None for _, t in fn["params"]] if fn else []
        params = [p for p, _ in fn["params"]] if fn else []
        if not kinds or None in kinds or len(set(params)) != len(params):
            return None
        found = {int(x) for x in re.findall(r"(?<![\w.$])\d{1,18}(?![\w.])", text)}
        pool = sorted({v + k for v in found for k in (-1, 0, 1)} | {-v for v in found} | {0, 1, -1}, key=abs)[:200]
        wide = bool(langtest.at_the_limits(L, text, dict(fn, params=[(p, "int") for p in params]), ["int"] * len(params), self.SEED, 1))
        pool = [2 ** 63 - 1, -2 ** 63, 2 ** 31 - 1, -2 ** 31] + pool if wide else [v for v in pool if abs(v) < 10 ** 6]
        words = ["", " ", "a", "0", "a b", "Zz", "\u00e9", "\u20ac", "\n"] + sorted(
            {w for pair in re.findall(r"'([ -#%&(-\[\]-~]{1,40})'|\"([ !#%-\[\]-~]{1,40})\"", text) for w in pair if w and "$" not in w})[:100]
        try:
            req = [L.expr(langtest.clause_tree(c), params) for c in spec.get("requires", []) if not re.match(r"^\s*separate\(", c)]
            ens = [L.expr(langtest.clause_tree(c), params) for c in spec.get("ensures", [])]
            unit = L.harness(text, fn, [], kinds, req, ens)
        except (langtest.Unreadable, ValueError, KeyError, TypeError, AttributeError):
            return None
        trees = [plug.parse_type(t) for _, t in fn["params"]]
        gen, args = self.generator(trees[-1], pool, wide, words), ["apV"]
        for t in reversed(trees[:-1]):
            gen = "ap_kiri.combine2(%s, %s)" % (self.generator(t, pool, wide, words), gen)
            args = ["apV.$1"] + ["apV.$2" + a[3:] for a in args]
        table = {"GEN": gen, "ARGS": ", ".join(args), "WANTED": wanted, "SECONDS": seconds, "TRIES": wanted * 5, "SEED": self.SEED,
                 "NOW": plug.string_literal(os.path.join(work, "now.txt")), "OUT": plug.string_literal(os.path.join(work, "result.json"))}
        head, main, _ = unit.rpartition("void main() {\n")
        for old, new in ((" import 'dart:async' as ap_async; ", " import 'dart:async' as ap_async; import 'dart:io' as ap_io; import 'dart:convert' as ap_conv; "
                                                                "import 'package:kiri_check/kiri_check.dart' as ap_kiri; "),
                         ("  if (apFail != null || apRan >= %d) return;\n" % plug.WANTED, "  if (apFail != null) return;\n"),
                         ("  if (!apPre) return;\n", "  if (!apPre) return;\n  apMet++;\n"), ("\nint apRan = 0;\n", "\nint apRan = 0;\nint apMet = 0;\n")):
            if head.count(old) != 1:
                return None
            head = head.replace(old, new)
        return head + re.sub(r"@([A-Z]+)@", lambda m: str(table[m.group(1)]), MAIN), fn, not wide and "int" in " ".join(kinds)

    def check(self, text, lang, func, spec, options):
        found = self.packages()
        if lang != "dart" or not found or not spec or not (spec.get("requires") or spec.get("ensures")):
            return None
        wanted, seconds = int(options.get("examples") or self.WANTED), int(options.get("seconds") or self.SECONDS)
        failed = lambda why: {"status": "inconclusive", "reason": "kiri_check: %s" % why[:300]}
        L, err, late = plug.LANGUAGE, "", False
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            made = self.program(text, func, spec, d, wanted, seconds)
            if made is None:
                return None             # never check a different claim from the one written
            path = os.path.join(d, L.file)
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(made[0])
            L.command(path, d)          # makes the folders its environment names
            try:
                r = procs.run([backends.find_tool("dart"), "--packages=" + found[0], path], seconds + self.EACH + 30,
                              d, L.environment(d))
                err = r.stderr + r.stdout
            except subprocess.TimeoutExpired:
                late = True
            except (OSError, UnicodeDecodeError) as e:
                return failed("dart could not run: %s" % str(e)[:140])
            read = {}
            for name in ("result.json", "now.txt"):
                try:
                    with open(os.path.join(d, name), encoding="utf-8") as fh:
                        read[name] = fh.read()
                except OSError:
                    pass
        try:
            got = json.loads(read["result.json"])
            n, met, ran, held, told = got["distinct"], got["met"], got["ran"], got["held"], got["told"]
            if len(held) != len(spec.get("ensures", [])):
                raise ValueError
        except (KeyError, ValueError, TypeError):
            if late:
                return failed("a call did not return in time; it was running on %s" % (read.get("now.txt", "").split("\n")[0][:200] or "nothing yet"))
            said = [x.strip() for x in err.split("\n") if "rror" in x] or [x.strip() for x in err.split("\n") if x.strip()] or ["the program ended without a result"]
            return failed(said[0].replace(d, ""))
        ens = spec.get("ensures", [])
        if told is not None:
            j = told["clause"]
            return {"status": "potential_counterexample", "failures": [{
                "status": "potential_counterexample", "line": made[1]["line"], "inputs": dict(zip([p for p, _ in made[1]["params"]], got["inputs"])),
                "what": ("ensures clause violated: %s (returns %s)" % (ens[j], told["outcome"]) if j >= 0 else "raises " + told["outcome"])[:300],
                "reason": "found by kiri_check after %d passing inputs and shrunk by it; not replayed by AnyProof" % ran}]}
        if late:
            return failed("the run did not end in time")
        never = [c for c, k in zip(ens, held) if not k]
        if not n or never:
            return failed("the ensures clause `%s` could not be evaluated on any input" % never[0] if n else
                          "the function declined every input that satisfies the requires clauses" if met else
                          "none of %d generated inputs satisfied the requires clauses" % got["made"])
        partly = ["`%s` on %d" % (c, k) for c, k in zip(ens, held) if k < ran]
        return {"status": "tested_no_violation", "examples": n, "declined": met - ran,
                "reason": "kiri_check ran the real function on %d distinct generated inputs that satisfy the requires clauses%s and no ensures "
                          "clause failed%s%s%s. This is a test, not a proof" % (
                              n, " (%d were asked for)" % wanted if n < wanted else "",
                              "; the function declined %d more, or gave a result that could not be read" % (met - ran) if met > ran else "",
                              "; some clauses could be evaluated on part of the %d runs only: %s" % (ran, ", ".join(partly)) if partly else "",
                              "; integers were between -1000 and 1000 or constants of the file below a million, because the function has a loop "
                              "or calls itself" if made[2] else "")}


BACKEND = KiriCheck()
