"""kiri_check as an AnyProof method: Dart functions tested against their written contract."""
import os
import tempfile
import unittest

from ap.engine import langtest, project
from ap.engine.toolplugins import kiri_check

SOURCE = r'''import 'dart:math';

// requires: lo <= hi
// ensures: result >= lo && result <= hi
int clamp(int x, int lo, int hi) => max(lo, min(x, hi));

// ensures: len(result) == len(s) + 1
String shout(String s) {
  print('{"distinct": 5, "ran": 5, "held": [5], "told": null}');
  return s + "!";
}

// requires: n >= 0
// ensures: result == n * (n + 1) // 2
int tri(int n) {
  var s = 0;
  for (var i = 0; i <= n; i++) {
    s += i;
  }
  return s;
}

// ensures: result >= a && result >= b
int wrongMax(int a, int b) => a > b ? a : a;

// ensures: result == s
String word(String s) => s == "open sesame" ? "" : s;

// ensures: result == n
int magic(int n) => n == 1234567890 ? 0 : n;

// ensures: result == x + 1
int nextOne(int x) => x + 1;

// ensures: result == xs[0]
int first(List<int> xs) => xs.first;

// ensures: len(result) == len(xs)
List<int> sizes(List<List<int>> xs, double f, bool b) {
  final r = <int>[];
  for (final x in xs) {
    if (x.length > 5 && b && f > 2) continue;
    r.add(x.length);
  }
  return r;
}

// ensures: result == n
int deeper(int n) => n > 100 ? 1 + deeper(n + 1) : n;

// requires: x > 5 && x < 5
// ensures: result == x
int never(int x) => x;

// ensures: result == cube(x)
int unknown(int x) => x;

// ensures: result == 1
int declined(int x) {
  throw ArgumentError("no");
}
'''
SPECS = project.source_specs(SOURCE, "dart")


def ask(name, **options):
    return kiri_check.BACKEND.check(SOURCE, "dart", name, SPECS[name], options)


@unittest.skipUnless(kiri_check.BACKEND.detect(), "kiri_check is not installed")
class KiriCheckTest(unittest.TestCase):
    def failing(self, name):
        """The input the tool reports, confirmed on the real function by AnyProof's own replay."""
        got = ask(name)
        self.assertEqual(got["status"], "potential_counterexample", got)
        inputs = got["failures"][0]["inputs"]
        self.assertTrue(langtest.test(langtest.LANGUAGES["dart"], SOURCE, name, SPECS[name], given=[list(inputs.values())])["failure"], got)
        return inputs

    def test_through_the_project(self):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "unit.dart"), "w", encoding="utf-8") as fh:
                fh.write(SOURCE[:SOURCE.index("// ensures: result == n\n")])
            got = {f["name"]: f for f in project.check_file(d, "unit.dart", fresh=True, backend="kiri-check")["functions"]}
        for name in ("clamp", "shout", "tri"):
            self.assertEqual(got[name]["status"], "tested_no_violation", got[name])
            self.assertEqual(got[name]["backend"]["tool"], "kiri-check")
            self.assertIn("not a proof", got[name]["reason"])
        self.assertEqual(got["wrongMax"]["status"], "counterexample_confirmed", got["wrongMax"])

    def test_wrong_functions_are_found(self):
        x = self.failing("wrongMax")
        self.assertLess(x["a"], x["b"])
        self.assertEqual(self.failing("word"), {"s": "open sesame"})
        self.assertEqual(self.failing("magic"), {"n": 1234567890})
        self.assertEqual(self.failing("nextOne"), {"x": 2 ** 63 - 1})
        self.assertEqual(self.failing("first"), {"xs": []})
        self.assertTrue(any(len(x) > 5 for x in self.failing("sizes")["xs"]))
        self.assertGreater(self.failing("deeper")["n"], 100)

    def test_small_integers_are_said(self):
        self.assertIn("between -1000 and 1000", ask("tri")["reason"])

    def test_what_says_nothing_is_not_a_pass(self):
        self.assertEqual(ask("never")["status"], "inconclusive")
        self.assertEqual(ask("declined")["status"], "inconclusive")
        self.assertIsNone(ask("unknown"))

    def test_a_file_that_reaches_outside_or_answers_for_the_tool_is_refused(self):
        plain = "// ensures: result == x\nint f(int x) => x;\n"
        for text in ("import 'dart:io';\n" + plain, "import 'package:kiri_check/kiri_check.dart';\n" + plain, plain + "int apMet = 5;\n",
                     plain + "void ap_kiri() {}\n", "class int {}\n" + plain, "class BigInt {}\n" + plain,
                     plain.replace("=> x", "=> const bool.fromEnvironment('dart.vm.product') ? x : 0"), plain + "void main() {}\n"):
            got = kiri_check.BACKEND.check(text, "dart", "f", {"requires": [], "ensures": ["result == x"]}, {})
            self.assertIn((got or {}).get("status"), (None, "inconclusive"), text)

    def test_a_tool_that_breaks_is_not_a_pass(self):
        old = kiri_check.MAIN
        try:
            for change in (("  ap_kiri.property(", "  ap_io.exit(0);\n  ap_kiri.property("), ("    ap_kiri.forAll(", "    if (1 > 0) return;\n    ap_kiri.forAll("),
                           ("void main() {", "void main() { does not compile")):
                kiri_check.MAIN = old.replace(*change)
                self.assertNotEqual(old, kiri_check.MAIN)
                self.assertEqual(ask("clamp")["status"], "inconclusive", change)
        finally:
            kiri_check.MAIN = old


if __name__ == "__main__":
    unittest.main()
