"""Objective-C is tested against its contracts (there is no proof method for it), and the result says so."""
import sys
import unittest

C_PART = r"""#include <stdint.h>
#include <limits.h>
#include <stdlib.h>
#include <assert.h>
#include <stdbool.h>

static const int LIMIT = 100;
typedef struct { int a; } Pair;

// requires: lo <= hi
// ensures: result >= lo && result <= hi
// ensures: (x >= lo && x <= hi) ==> result == x
static int clamp(int x, int lo, int hi) {
    if (x < lo) return lo;
    return x > hi ? hi : x;
}

// ensures: result == a + b
int add(int a, int b) { return a + b; }

// ensures: result == a + b
unsigned int uadd(unsigned int a, unsigned b) { return a + b; }

// ensures: result == a + b
int64_t widened(int a, int b) { return (int64_t)a + b; }

// ensures: result == x
int narrowed(long long x) { return (int)x; }

// requires: s >= 0
// ensures: result >= x
long shifted(int x, int s) { return (long)x << s; }

// ensures: result * b <= a
int quotient(int a, int b) { return a / b; }

// requires: n > 0 && n <= len(a)
// ensures: forall(k, 0, n, a[k] <= result)
// ensures: exists(k, 0, n, a[k] == result)
int max_of(const int *a, int n) {
    int best = a[0];
    for (int i = 1; i < n; i++) if (a[i] > best) best = a[i];
    return best;
}

// requires: n > 0 && n <= len(a)
// ensures: forall(k, 0, n, a[k] <= result)
// ensures: exists(k, 0, n, a[k] == result)
int max_wrong(const int a[], int n) {
    int best = 0;
    for (int i = 0; i < n; i++) if (a[i] > best) best = a[i];
    return best;
}

// requires: n >= 0 && n <= len(a)
// ensures: result >= 0 || result < 0
long one_past(const short *a, int n) {
    long s = 0;
    for (int i = 0; i <= n; i++) s += a[i];
    return s;
}

// ensures: result == 0
int far_away(const int *a) { return a[100000] * 0; }

// requires: i >= 0
// ensures: result == 0
int local(int i) { int t[4] = { 0 }; int *p = t; return p[i]; }

// ensures: result == 0
int below(const signed char *a) { return a[-1] * 0; }

// requires: n >= 0 && n == len(a)
// ensures: forall(k, 0, n, a[k] == old(a)[k] * 2)
// ensures: len(a) == n
void twice_all(double *a, int n) {
    for (int i = 0; i < n; i++) a[i] *= 2;
}

// requires: n >= 0
// ensures: result >= 0
int deep(int n) { volatile int pad[64]; pad[0] = n; return deep(n < 1000 ? n + 1 : n) + pad[0] * 0; }

// ensures: result == x
int asserts(int x) { assert(x < 90); return x; }

// ensures: result
bool positive(int x) { return x > 0; }

// ensures: result == 0
int spins(int x) { volatile int go = 1; while (go) { } return 0; }

// ensures: result == 0
int void_star(void *p, int n) { return 0; }

// ensures: result == 0
int text(const char *p) { return 0; }

// ensures: result == 0
int callback(int (*f)(int), int x) { return 0; }

// ensures: result == 0
int variadic(int n, ...) { return 0; }

// ensures: result == 0
Pair pair(int n) { Pair p = { n }; return p; }

// ensures: result == 0
void nothing(int n) { }

#define add(a, b) 7
#define SQUARE(x) ((x) * (x))

int main(void) { return LIMIT; }
"""

FOUNDATION = r"""#import <Foundation/Foundation.h>

NS_ASSUME_NONNULL_BEGIN
@interface Calc : NSObject
+ (int)add:(int)a to:(int)b;
@end
NS_ASSUME_NONNULL_END

@implementation Calc {
    int _held;
}

// ensures: result == a + b
+ (int)add:(int)a to:(int)b {
    return a + b;
}

// ensures: result == a + b
+ (NSInteger)add:(int)a safelyTo:(int)b { return (NSInteger)a + b; }

// ensures: result == 42
+ (int)answer { return 42; }

// requires: xs.count > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
+ (NSInteger)largest:(NSArray<NSNumber *> *)xs {
    NSInteger best = [xs[0] integerValue];
    for (NSNumber *x in xs) if (x.integerValue > best) best = x.integerValue;
    return best;
}

// ensures: xs.count > 0 ==> result == xs[0]
+ (int)firstCut:(NSArray<NSNumber *> *)xs { return [xs.firstObject intValue]; }

// ensures: result >= 0 || result < 0
+ (NSInteger)first:(NSArray<NSNumber *> *)xs {
    return [[xs objectAtIndex:0] integerValue];
}

// ensures: len(result) == s.length
// ensures: forall(k, 0, len(s), result[k] == s[len(s) - 1 - k])
+ (NSString *)backwards:(NSString *)s {
    NSMutableString *r = [NSMutableString string];
    for (NSInteger i = (NSInteger)s.length - 1; i >= 0; i--) [r appendFormat:@"%C", [s characterAtIndex:(NSUInteger)i]];
    return r;
}

// ensures: result == s + t
+ (NSString *)joinWrong:(NSString *)s with:(nullable NSString *)t {
    return s.length > 3 ? s : [s stringByAppendingString:t];
}

// ensures: len(result) == len(xs)
// ensures: all(result[k] == xs[len(xs) - 1 - k] for k in range(len(xs)))
+ (NSArray<NSString *> *)reversed:(NSArray<NSString *> *)xs { return xs.reverseObjectEnumerator.allObjects; }

// ensures: len(xs) == len(old(xs)) + 1
// ensures: xs[len(xs) - 1] == x
+ (void)push:(long long)x onto:(NSMutableArray<NSNumber *> *)xs { [xs addObject:@(x)]; }

// ensures: result == YES || x <= 0
+ (BOOL)isPositive:(double)x { return x > 0; }

// requires: n < 1000
// ensures: result > 0 && result == n
+ (int)raisesOwn:(int)n {
    if (n <= 0) [NSException raise:NSInvalidArgumentException format:@"n must be positive, not %d", n];
    return n;
}

// ensures: result > 0
+ (int)throwsOwn:(int)n {
    if (n <= 0) @throw [NSException exceptionWithName:NSRangeException reason:@"n" userInfo:nil];
    if (n == 5) [[NSException exceptionWithName:@"Five" reason:@"n" userInfo:nil] raise];
    if (n == 6) @throw @"six";
    return n;
}

// ensures: result > 0
+ (int)alwaysThrows:(int)n { @throw [NSException exceptionWithName:@"No" reason:@"never" userInfo:nil]; }

// ensures: result == n
+ (int)unknownSelector:(int)n {
    id x = @"text";
    return n == 4 ? (int)[x count] : n;
}

// ensures: result == n
+ (int)nilInArray:(int)n {
    NSString *none = n == 3 ? nil : @"a";
    return (int)[NSArray arrayWithObjects:&none count:1].count * n;
}

// ensures: result == n
+ (int)rethrows:(int)n {
    @try { return n < 0 ? [@[][1] intValue] : n; } @catch (NSException *e) { @throw e; }
}

// ensures: result == n
+ (int)asserts:(int)n { NSAssert(n < 50, @"too large: %d", n); return n; }

// ensures: result == nil
+ (nullable NSString *)nilName:(int)n { return nil; }

// ensures: result == t
+ (nullable NSString *)returnsNil:(int)n for:(NSString *)t { return n > 0 ? nil : t; }

// ensures: result == n
- (int)held:(int)n { return n; }

// ensures: result == 0
+ (int)plainArray:(NSArray *)xs { return 0; }

// ensures: result == 0
+ (int)outError:(NSError **)e { return 0; }
@end

// ensures: result == [xs count]
NSUInteger badClause(NSArray<NSNumber *> *xs) { return xs.count; }

// ensures: result == s.length
static NSUInteger measured(NSString *s) { return s.length; }
"""

REFUSED = {
    "reads": ("the file uses", r"""#include <stdio.h>
// ensures: result == n
int reads(int n) { FILE *f = fopen("/etc/passwd", "r"); return n; }
"""),
    "clocked": ("the file uses", r"""#include <time.h>
// ensures: result == n
int clocked(int n) { return n; }
"""),
    "counts": ("keeps state", r"""static int calls = 0;
// ensures: result == n
int counts(int n) { calls++; return n; }
"""),
    "inner": ("keeps state", r"""
// ensures: result == n
int inner(int n) { static int calls; calls++; return n; }
"""),
    "pointed": ("keeps state", r"""const char *names[2];
// ensures: result == n
int pointed(int n) { return n; }
"""),
    # the overflow would go unnoticed
    "blind": ("the file uses", r"""
// ensures: result < 0 || result >= 0
__attribute__((no_sanitize("undefined"))) int blind(int n) { return n * n * n; }
"""),
    # the text would not mean what the reader reads
    "renamed": ("the file uses", r"""#define int long
// ensures: result == a + b
int renamed(int a, int b) { return a + b; }
"""),
}


def installed():
    from ap.engine.backends import find_tool
    return bool(find_tool("clang"))


def run_file(text):
    from ap.engine import project
    report = project.traced_report(text, "objc", project.source_specs(text, "objc"), 4000)
    return {f["name"]: f for f in report["functions"]}


class Runs(unittest.TestCase):
    TEXT = ""

    @classmethod
    def setUpClass(cls):
        cls.got = run_file(cls.TEXT) if cls.TEXT else {}

    def failure(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        return f["universal"]["failures"][0]

    def passes(self, *names):
        for name in names:
            f = self.got[name]
            self.assertEqual(f["status"], "tested_no_violation", f)
            self.assertIn("not a proof", f["reason"])
            self.assertEqual(f["universal"]["tested"]["unread"], [])

    def unsupported(self, name, why):
        f = self.got[name]
        self.assertEqual(f["status"], "unsupported", f)
        self.assertIn(why, f["reason"])


@unittest.skipUnless(installed(), "clang is not installed")
class CPart(Runs):
    """C functions of a file that needs no Foundation: compiled on every system."""
    TEXT = C_PART

    def test_correct_functions(self):
        self.passes("clamp", "widened", "max_of", "twice_all")
        self.assertGreater(self.got["clamp"]["universal"]["tested"]["ran"], 50)
        self.assertGreater(self.got["max_of"]["universal"]["tested"]["ran"], 50)

    def test_signed_overflow_is_a_failure(self):
        fail = self.failure("add")          # and the macro add(a, b) that follows is not what is called
        self.assertFalse(-2 ** 31 <= fail["inputs"]["a"] + fail["inputs"]["b"] < 2 ** 31)
        self.assertIn("signed integer overflow", fail["outcome"])
        self.assertIn("(line 19)", fail["outcome"])
        self.assertIsNone(fail["clause"])

    def test_silent_wraparound_and_a_cut_value_break_the_contract(self):
        fail = self.failure("uadd")
        exact = fail["inputs"]["a"] + fail["inputs"]["b"]
        self.assertGreaterEqual(exact, 2 ** 32)
        self.assertEqual(fail["outcome"], "returns %d" % (exact % 2 ** 32))
        self.assertEqual(fail["clause"], "result == a + b")
        x = self.failure("narrowed")["inputs"]["x"]
        self.assertFalse(-2 ** 31 <= x < 2 ** 31)

    def test_bad_shift_and_division_by_zero(self):
        fail = self.failure("shifted")
        self.assertRegex(fail["outcome"], "shift")
        i = self.failure("quotient")["inputs"]
        self.assertTrue(i["b"] == 0 or (i["a"], i["b"]) == (-2 ** 31, -1) or (i["a"] < 0) != (i["b"] < 0), i)

    def test_wrong_function_over_an_array(self):
        i = self.failure("max_wrong")["inputs"]
        self.assertTrue(0 < i["n"] <= len(i["a"]) and all(x < 0 for x in i["a"][:i["n"]]), i)

    def test_every_access_outside_an_array_is_a_failure(self):
        i = self.failure("one_past")["inputs"]
        self.assertEqual(i["n"], len(i["a"]))
        self.assertIn("overflow", self.failure("one_past")["outcome"])
        for name in ("far_away", "below", "local"):
            self.assertRegex(self.failure(name)["outcome"], "memory error|undefined behaviour")

    def test_an_empty_array_has_nothing_to_read(self):
        from ap.engine import langtest
        text = "// ensures: result == 0\nint first(const signed char *a) { return a[0] * 0; }\n"
        got = langtest.test(langtest.LANGUAGES["objc"], text, "first", {"ensures": ["result == 0"]}, given=[[[4]], [[]]])
        self.assertEqual(got["failure"]["inputs"], {"a": []})

    def test_stack_and_assertion(self):
        self.assertIn("stack", self.failure("deep")["outcome"])
        self.assertGreaterEqual(self.failure("asserts")["inputs"]["x"], 90)
        self.assertIn("Assertion", self.failure("asserts")["outcome"])

    def test_a_truth_value_is_a_clause(self):
        self.assertLessEqual(self.failure("positive")["inputs"]["x"], 0)

    def test_a_call_without_end_is_not_a_result(self):
        self.unsupported("spins", "did not finish")

    def test_what_cannot_be_called_is_unsupported(self):
        for name, why in (("void_star", "type of p"), ("text", "type of p"), ("callback", "parameter 1"),
                          ("variadic", "variadic"), ("pair", "result type"), ("nothing", "has none")):
            self.unsupported(name, why)

    def test_files_that_are_not_run(self):
        for name, (why, text) in REFUSED.items():
            f = run_file(text)[name]
            self.assertEqual(f["status"], "unsupported", f)
            self.assertIn("not run on generated inputs", f["reason"])
            self.assertIn(why, f["reason"])


@unittest.skipUnless(installed() and sys.platform == "darwin", "Foundation is found on macOS only")
class WithFoundation(Runs):
    TEXT = FOUNDATION

    def test_contracts_are_found_by_class_and_selector(self):
        from ap.engine import langtest, project
        specs = project.source_specs(FOUNDATION, "objc")
        self.assertEqual(specs["Calc.add:to:"], {"ensures": ["result == a + b"]})
        self.assertEqual(self.got["Calc.add:to:"]["line"], 14)
        fn = next(f for f in langtest.LANGUAGES["objc"].functions(FOUNDATION) if f["name"] == "Calc.add:to:")
        self.assertEqual(fn["params"], [("a", "int"), ("b", "int")])

    def test_correct_methods_and_functions(self):
        self.passes("Calc.add:safelyTo:", "Calc.answer", "Calc.largest:", "Calc.backwards:", "Calc.reversed:", "Calc.push:onto:",
                    "Calc.isPositive:", "measured")

    def test_overflow_in_a_class_method(self):
        fail = self.failure("Calc.add:to:")
        self.assertIn("signed integer overflow", fail["outcome"])
        self.assertFalse(-2 ** 31 <= fail["inputs"]["a"] + fail["inputs"]["b"] < 2 ** 31)

    def test_wrong_methods(self):
        x = self.failure("Calc.firstCut:")["inputs"]["xs"][0]
        self.assertFalse(-2 ** 31 <= x < 2 ** 31)
        i = self.failure("Calc.joinWrong:with:")["inputs"]
        self.assertTrue(len(i["s"]) > 3 and i["t"])
        self.assertGreater(self.failure("Calc.returnsNil:for:")["inputs"]["n"], 0)
        self.assertEqual(self.failure("Calc.returnsNil:for:")["outcome"], "returns null")

    def test_an_exception_of_the_library_is_a_failure(self):
        fail = self.failure("Calc.first:")
        self.assertEqual(fail["inputs"], {"xs": []})
        self.assertIn("NSRangeException", fail["outcome"])
        self.assertEqual(self.failure("Calc.unknownSelector:")["inputs"], {"n": 4})
        # the same name, NSInvalidArgumentException, but raised by the library
        self.assertEqual(self.failure("Calc.nilInArray:")["inputs"], {"n": 3})
        self.assertIn("NSInvalidArgumentException", self.failure("Calc.nilInArray:")["outcome"])
        self.assertLess(self.failure("Calc.rethrows:")["inputs"]["n"], 0)
        self.assertGreaterEqual(self.failure("Calc.asserts:")["inputs"]["n"], 50)

    def test_an_exception_of_its_own_is_declining(self):
        self.passes("Calc.raisesOwn:", "Calc.throwsOwn:")
        self.unsupported("Calc.alwaysThrows:", "on every input")

    def test_what_cannot_be_called_or_said(self):
        self.unsupported("-Calc.held:", "needs an object")
        self.unsupported("Calc.plainArray:", "type of xs")
        self.unsupported("Calc.outError:", "type of e")
        self.unsupported("badClause", "no clause of the contract could be evaluated")
        self.unsupported("Calc.nilName:", "no clause of the contract could be evaluated")

    def test_text_outside_the_basic_plane_is_not_judged(self):
        from ap.engine import langtest
        lang = langtest.LANGUAGES["objc"]
        for s in ("\U0001F600", "a\u00e9\u4e2d", "a\x00b"):
            got = langtest.test(lang, FOUNDATION, "measured", {"ensures": ["result == len(s)"]}, given=[[s]])
            self.assertIsNone(got.get("failure"), got)
            self.assertEqual(got["ran"], 0 if len(s) == 1 else 1)


@unittest.skipIf(sys.platform == "darwin", "says what happens without Foundation")
class WithoutFoundation(Runs):
    TEXT = FOUNDATION

    def test_foundation_is_named_as_what_is_missing(self):
        if installed():
            for name in ("Calc.add:to:", "measured"):
                self.unsupported(name, "needs Foundation")


class Reading(unittest.TestCase):
    def test_what_keeps_state_between_calls(self):
        from ap.engine.langplugins import objc
        inside = "int f(int x) { %s return x; }"
        for text in ("int n;", "static int n = 3;", "const int *p;", "int (*fp)(int);", "enum E now;", "struct { int n; } c;",
                     "struct T { int n; } t = { 1 };", "static NSMutableArray * const cache;", "_Thread_local int n;",
                     "static id const box = nil;", inside % "static int n;", inside % "static NSArray *a;",
                     inside % "static NSMutableArray *const a;", inside % "if (x) { static int n = 0; n++; }"):
            self.assertIsNotNone(objc.LANGUAGE.state(text), text)
        for text in ("static const int n = 3;", "NSString * const k = @\"a;b\";", "struct T { int n; };", "enum E { A, B };",
                     "typedef NS_ENUM(NSInteger, K) { P, Q };", "int g(int x);", "static int g(const int *a, int n);", "@class K;",
                     "static const int t[2] = { 1, 2 };", inside % "static const int t[] = { 1 }; int n = 0;", "// int n;"):
            self.assertIsNone(objc.LANGUAGE.state(text), text)

    def test_types(self):
        from ap.engine.langplugins import objc
        for t, name in (("long unsigned int", "unsigned long"), ("unsigned", "unsigned int"), ("const long long", "long long"),
                        ("short int", "short"), ("signed char", "signed char"), ("uint8_t", "uint8_t")):
            self.assertEqual(objc.parse_type(t), ("scalar", name), t)
        for t in ("long double", "int **", "char *", "BOOL *", "id", "NSArray *", "NSError **", "unsigned float", "short long",
                  "NSArray<id> *", "NSDictionary<NSString *, NSNumber *> *", "struct x"):
            self.assertIsNone(objc.kind_of(objc.parse_type(t)), t)
        self.assertEqual(objc.LANGUAGE.kind("NSArray<NSArray<NSNumber *> *> *"), "list:list:int")

    def test_heads_of_methods(self):
        from ap.engine import langtest
        text = "@implementation A : NSObject {\n  int x;\n}\n+ (int)go { return 1; }\n+ (int):(int)a with:(int)b { return a; }\n@end\n@implementation A (More)\n+ (id)make:(void (^)(int))f { return 0; }\n@end\n"
        got = [(f["name"], f["line"], [p for p, _ in f["params"]]) for f in langtest.LANGUAGES["objc"].functions(text)]
        self.assertEqual(got, [("A.go", 4, []), ("A.:with:", 5, ["a", "b"]), ("A.make:", 8, ["f"])])

    def test_functions_in_comments_strings_and_interfaces_are_not_read(self):
        from ap.engine import langtest
        text = ('/* int a(int x) { return 0; } */\n// int b(int x) { return 0; }\nstatic const char *s = "int c(int x) {";\n'
                "@interface K : NSObject\n+ (int)d:(int)x;\n@end\nstruct T { int q; };\nint e(int x);\nint f(int x) { if (x) { return 1; } return 0; }\n")
        self.assertEqual([(f["name"], f["line"]) for f in langtest.LANGUAGES["objc"].functions(text)], [("f", 9)])


if __name__ == "__main__":
    unittest.main()
