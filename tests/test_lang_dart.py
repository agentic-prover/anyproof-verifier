"""Dart 3 is tested against its contracts, not proved. Each tested function is one `dart run`
(about half a second), so the main file below is checked once and its results are shared."""
import re
import unittest

from ap.engine import langtest
from ap.engine.backends import find_tool

DART_FILE = r'''import 'dart:math';

// requires: lo <= hi
// ensures: result >= lo && result <= hi
// ensures: (x >= lo && x <= hi) ==> result == x
int clamp(int x, int lo, int hi) => x < lo ? lo : (x > hi ? hi : x);

/// requires: len(xs) > 0
/// ensures: forall(k, 0, len(xs), xs[k] <= result)
/// ensures: exists(k, 0, len(xs), xs[k] == result)
int maxOf(List<int> xs) {
  var m = xs[0];
  for (final v in xs) {
    m = max(m, v);
  }
  return m;
}

// requires: len(xs) > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
int maxWrong(List<int> xs) {
  var m = 0;
  for (final v in xs) {
    if (v > m) m = v;
  }
  return m;
}

// requires: len(xs) >= 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
int biggest(List<int> xs) => xs.reduce(max);

// requires: i >= 0
// ensures: result == xs[i]
int pick(List<int> xs, int i) => xs[i];

// ensures: result == n
int checked(int n) {
  if (n < 0) throw RangeError.range(n, 0, null, "n");
  return n;
}

// ensures: result == n
int checkedByHelper(int n) {
  RangeError.checkNotNegative(n, "n");
  return n;
}

// ensures: result == n
int argued(int n) {
  if (n < 0) throw ArgumentError.value(n, "n", "is negative");
  return n;
}

// ensures: result == tdiv(a, b)
int quot(int a, int b) => a ~/ b;

// ensures: result >= 0
int down(int n) => n == 0 ? 0 : 1 + down(n - 1);

// ensures: result == a + b
int add(int a, int b) => a + b;

// ensures: result == a * a * a
int cube(int a) => a * a * a;

// ensures: len(result) >= len(parts) - 1
// ensures: len(parts) == 0 ==> result == ""
String joined(List<String> parts, bool dashes) => parts.join(dashes ? "-" : "+");

// ensures: result * 2.0 == x
double half(double x) => x / 2;

// ensures: result == len(rows)
// ensures: all(len(r) >= 0 for r in rows)
int countRows(List<List<int>> rows) {
  var n = 0;
  for (final _ in rows) {
    n++;
  }
  return n;
}

class Arrays {
  // requires: len(xs) > 0 && xs[0] < 1000
  // ensures: len(xs) == len(old(xs))
  // ensures: xs[0] == old(xs[0]) + 1
  // ensures: result == old(xs[0])
  static int bump(List<int> xs) {
    final was = xs[0];
    xs[0] = was + 1;
    return was;
  }

  // ensures: result > 0
  int member(int k) => 1;
}

// ensures: result > 0
int generic<T>(T x) => 1;

// ensures: result >= 0
int nullable(int? x) => x ?? 0;
'''

DART_OUTSIDE = '''import 'dart:io';

// ensures: result >= 0
int size(String path) => File(path).lengthSync();
'''

DART_SIGNATURES = r'''library demo;

import 'dart:collection';

const int limit = 10;
final String label = 'a { b ${limit > 3 ? '}' : "{"} c';

class M {
  static const List<int> table = [1, 2, 3];
  final int n;
  M(this.n);
  M.twice(int k) : n = k * 2;
  factory M.of(int k) => M(k);

  // ensures: result >= 0
  static int inClass(List<int> xs, String s) {
    int helper(int k) => k;
    return helper(xs.length);
  }

  int instance(int x) => x + n;
  int get size => n;
  bool operator ==(Object other) => other is M && other.n == n;
}

enum Colour {
  red,
  green;

  static int count(bool all) => all ? 2 : 1;
}

@Deprecated('use another')
int annotated(int x) => x;
int defaulted(int x, [int y = 3]) => x + y;
int named(int x, {required int y}) => x + y;
int callback(int x, int Function(int) f) => f(x);
int untyped(x) => 1;
int generic<T extends num>(T x) => 1;
int? maybe(int x) => x > 0 ? x : null;
bool nested(List<List<double>> xs, bool b) => b;
Map<String, int> mapped(List<String> keys) => {for (final k in keys) k: 1};
void nothing(List<int> xs) {}
int get answer => 42;
'''


def functions(text):
    from ap.engine import project
    report = project.traced_report(text, "dart", project.source_specs(text, "dart"), 4000)
    return {f["name"]: f for f in report["functions"]}


class DartReader(unittest.TestCase):
    """The signature reader needs no SDK."""

    def test_contract_comments_are_found_at_the_reported_lines(self):
        from ap.engine import project
        specs = project.source_specs(DART_FILE, "dart")
        self.assertEqual(specs["clamp"]["requires"], ["lo <= hi"])
        self.assertEqual(len(specs["clamp"]["ensures"]), 2)
        self.assertEqual(specs["maxOf"]["requires"], ["len(xs) > 0"])          # `///` comments
        self.assertEqual(len(specs["bump"]["ensures"]), 3)                     # a static function of a class
        self.assertEqual(specs["add"], {"ensures": ["result == a + b"]})
        self.assertEqual(specs["member"], {"ensures": ["result > 0"]})
        lang = langtest.LANGUAGES["dart"]
        top = {f["name"]: f for f in lang.functions(DART_FILE)}
        rows = DART_FILE.split("\n")
        self.assertEqual(top["clamp"]["line"], rows.index("int clamp(int x, int lo, int hi) => x < lo ? lo : (x > hi ? hi : x);") + 1)
        self.assertEqual(top["bump"]["line"], rows.index("  static int bump(List<int> xs) {") + 1)
        self.assertEqual(top["bump"]["call"], "Arrays.bump")

    def test_signatures(self):
        lang = langtest.LANGUAGES["dart"]
        got = {f["name"]: f for f in lang.functions(DART_SIGNATURES)}
        kinds = lambda n: [lang.kind(t) if t else None for _, t in got[n]["params"]]
        self.assertEqual(got["inClass"]["call"], "M.inClass")
        self.assertEqual(kinds("inClass"), ["list:int", "str"])
        self.assertEqual(kinds("nested"), ["list:list:float", "bool"])
        self.assertEqual(kinds("annotated"), ["int"])
        self.assertEqual(kinds("count"), ["bool"])                 # a static function of an enum
        self.assertEqual(got["count"]["call"], "Colour.count")
        self.assertEqual(kinds("mapped"), ["list:str"])
        self.assertEqual(got["mapped"]["ret"], "Map<String, int>")
        self.assertEqual(got["nothing"]["ret"], "void")
        for name in ("helper", "M", "twice", "of", "operator", "table", "limit", "label"):
            self.assertNotIn(name, got)                 # local functions, constructors, operators, constants
        for name, why in (("instance", "member of a class"), ("size", "member of a class"), ("defaulted", "optional or named"),
                          ("named", "optional or named"), ("callback", "no simple declared type"),
                          ("untyped", "no simple declared type"), ("generic", "type parameter"),
                          ("maybe", "nullable result type int?"), ("answer", "getter")):
            self.assertIn(None, kinds(name) or [None], name)
            self.assertIn(why, " | ".join(p for p, _ in got[name]["params"]), name)
        self.assertIn("nullable type int?", lang.functions("int f(int? x) => 1;\n")[0]["params"][0][0])

    @unittest.skipUnless(find_tool("dart"), "the Dart SDK is not installed")
    def test_shared_state_is_not_run(self):
        lang = langtest.LANGUAGES["dart"]
        for top in ("int counter = 0;\n", "var seen = <int>[];\n", "final List<int> cache = [];\n", "late int last;\n",
                    "final Map<int, int> memo = {};\n"):
            text = top + "// ensures: result >= 0\nint next(int k) => k;\n"
            self.assertIn("not run on generated inputs", langtest.test(lang, text, "next", {})["skipped"], top)
        text = "class Counter {\n  static int n = 0;\n  static int next(int k) {\n    n += k;\n    return n;\n  }\n}\n"
        self.assertIsNone(lang.functions(text)[0]["params"][0][1])
        self.assertIn("state kept between calls", lang.functions(text)[0]["params"][0][0])
        # constants are not state
        text = "const int limit = 10;\nfinal int base = 3;\nfinal names = const ['a'];\nint next(int k) => k + limit;\n"
        self.assertEqual(lang.functions(text)[0]["params"], [("k", "int")])
        self.assertFalse(any(re.search(p, text, re.M) for p in lang.refuse))

    def test_what_reaches_outside_is_refused_without_the_sdk(self):
        lang = langtest.LANGUAGES["dart"]
        for line in ("import 'dart:io';", "import 'dart:ffi';", "import 'dart:isolate';", "import 'dart:mirrors';",
                     "import 'package:path/path.dart';", "import 'other.dart';", "part 'x.dart';",
                     "int now() => DateTime.now().year;", "int roll() => Random().nextInt(6);",
                     "final sw = Stopwatch();", "Future<int> f() async => 1;", "Stream<int> s() async* {}",
                     "void main() {}", "external int f(int x);", "void f(List<int> xs) { xs.shuffle(); }"):
            self.assertTrue(any(re.search(p, line + "\n", re.M) for p in lang.refuse), line)
        for line in ("import 'dart:math';", "import 'dart:collection';", "import 'dart:math' as math;",
                     "int f(int x) => max(x, 0);"):
            self.assertFalse(any(re.search(p, line + "\n", re.M) for p in lang.refuse), line)


@unittest.skipUnless(find_tool("dart"), "the Dart SDK is not installed")
class Dart(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = functions(DART_FILE)

    def test_statuses(self):
        self.assertEqual({n: f["status"] for n, f in self.got.items()}, {
            "clamp": "tested_no_violation", "maxOf": "tested_no_violation",
            "maxWrong": "counterexample_confirmed", "biggest": "counterexample_confirmed",
            "pick": "counterexample_confirmed", "checked": "tested_no_violation",
            "checkedByHelper": "tested_no_violation", "argued": "tested_no_violation",
            "quot": "counterexample_confirmed", "down": "counterexample_confirmed",
            "add": "counterexample_confirmed", "cube": "counterexample_confirmed",
            "joined": "tested_no_violation", "half": "tested_no_violation", "countRows": "tested_no_violation",
            "bump": "tested_no_violation", "member": "unsupported", "generic": "unsupported", "nullable": "unsupported"})

    def test_passing_is_a_test_and_says_so(self):
        for name in ("clamp", "maxOf", "joined", "half", "countRows"):
            f = self.got[name]
            self.assertIn("not a proof", f["reason"])
            self.assertIn("no proof method", f["reason"])
            self.assertEqual(f["universal"]["tested"]["unread"], [], name)      # every clause was evaluated
            self.assertGreater(f["universal"]["tested"]["ran"], 0)

    def test_wrong_function_fails_on_a_real_input(self):
        fail = self.got["maxWrong"]["universal"]["failures"][0]
        xs = fail["inputs"]["xs"]
        self.assertTrue(xs and all(x < 0 for x in xs))      # only an all-negative list breaks it: 0 is not in it
        self.assertEqual(fail["clause"], "exists(k, 0, len(xs), xs[k] == result)")
        self.assertEqual(fail["outcome"], "returns 0")

    def test_runtime_errors_are_failures(self):
        fail = self.got["biggest"]["universal"]["failures"][0]
        self.assertEqual(fail["inputs"]["xs"], [])          # allowed by requires; `reduce` of nothing throws
        self.assertIsNone(fail["clause"])
        self.assertIn("StateError", fail["outcome"])
        fail = self.got["pick"]["universal"]["failures"][0]     # RangeError thrown by the library's `[]`
        self.assertGreaterEqual(fail["inputs"]["i"], len(fail["inputs"]["xs"]))
        self.assertIsNone(fail["clause"])
        self.assertIn("RangeError", fail["outcome"])
        fail = self.got["quot"]["universal"]["failures"][0]
        self.assertEqual(fail["inputs"]["b"], 0)
        self.assertIsNone(fail["clause"])
        self.assertIn("IntegerDivisionByZeroException", fail["outcome"])
        fail = self.got["down"]["universal"]["failures"][0]
        self.assertLess(fail["inputs"]["n"], 0)             # never reaches 0
        self.assertIn("StackOverflowError", fail["outcome"])

    def test_invalid_argument_errors_of_the_functions_own_code_are_declining(self):
        # RangeError is an ArgumentError: thrown by the function itself (directly or through
        # RangeError.checkNotNegative) it is the function declining a negative input, not a failure
        for name in ("checked", "checkedByHelper", "argued"):
            f = self.got[name]
            self.assertEqual(f["universal"]["tested"]["unread"], [], name)
            self.assertGreater(f["universal"]["tested"]["ran"], 50, name)

    def test_wraparound_is_a_violation(self):
        # generated integers are 32-bit and the Dart int is 64-bit: a cube leaves 64 bits
        fail = self.got["cube"]["universal"]["failures"][0]
        a = fail["inputs"]["a"]
        self.assertFalse(-2 ** 63 <= a ** 3 < 2 ** 63)
        self.assertEqual(fail["clause"], "result == a * a * a")
        self.assertEqual(fail["outcome"], "returns %d" % ((a ** 3 + 2 ** 63) % 2 ** 64 - 2 ** 63))

    def test_wraparound_of_a_sum_at_the_limit(self):
        # inputs at the limit, given as a tool's counterexample is
        lang = langtest.LANGUAGES["dart"]
        text = "// ensures: result == a + b\nint add(int a, int b) => a + b;\n"
        spec = {"ensures": ["result == a + b"]}
        got = langtest.test(lang, text, "add", spec, given=[[2 ** 63 - 1, 1]])
        self.assertEqual(got["failure"]["inputs"], {"a": 2 ** 63 - 1, "b": 1})
        self.assertEqual(got["failure"]["clause"], "result == a + b")
        self.assertEqual(got["failure"]["outcome"], "returns %d" % -2 ** 63)
        got = langtest.test(lang, text, "add", spec, given=[[2 ** 62, 2 ** 62 - 1]])
        self.assertIsNone(got["failure"])
        self.assertEqual(got["ran"], 1)

    def test_old_holds_the_entry_values_of_a_list(self):
        # the function changes xs[0] in place: `xs[0] == old(xs[0]) + 1` holds only if old() is the entry value
        f = self.got["bump"]
        self.assertEqual(f["universal"]["tested"]["unread"], [])
        self.assertGreater(f["universal"]["tested"]["ran"], 0)

    def test_uncallable_functions_are_not_run(self):
        self.assertIn("Not tested either", self.got["generic"]["reason"])
        self.assertIn("type parameter", self.got["generic"]["reason"])
        self.assertIn("member of a class", self.got["member"]["reason"])
        self.assertIn("nullable type int?", self.got["nullable"]["reason"])

    def test_nothing_that_reaches_outside_is_run(self):
        got = functions(DART_OUTSIDE)
        self.assertEqual(got["size"]["status"], "unsupported")
        self.assertIn("not run on generated inputs", got["size"]["reason"])

    def test_a_clause_that_is_never_evaluated_is_not_tested(self):
        lang = langtest.LANGUAGES["dart"]
        text = "// ensures: xs[len(xs)] == result\nint zero(List<int> xs) => 0;\n"
        got = langtest.test(lang, text, "zero", {"ensures": ["xs[len(xs)] == result"]})
        self.assertIsNone(got["failure"])
        self.assertTrue(any("could not be evaluated on any input" in u for u in got["unread"]))
        # what the function prints is not read as the result
        text = "int loud(int a) {\n  print('{\"ran\": 0}');\n  return a;\n}\n"
        got = langtest.test(lang, text, "loud", {"ensures": ["result == a"]})
        self.assertEqual((got["failure"], got["unread"]), (None, []))
        self.assertEqual(got["ran"], 200)


if __name__ == "__main__":
    unittest.main()
