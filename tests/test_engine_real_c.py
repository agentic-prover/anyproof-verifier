"""C functions of real projects: cut out of files with macros, headers, structs and state around them."""
import json
import os
import random
import re
import shutil
import tempfile
import unittest
from unittest import mock

from ap.engine import api, project, slice_c, slice_c_structs, universal


def results(files, name="a.c"):
    with tempfile.TemporaryDirectory() as d:
        for f, text in files.items():
            os.makedirs(os.path.dirname(os.path.join(d, f)), exist_ok=True)
            with open(os.path.join(d, f), "w") as fh:
                fh.write(text)
        os.makedirs(os.path.join(d, ".git"), exist_ok=True)
        r = project.check_file(d, name, fresh=True, backend="traced")       # these are about AnyProof's own method
        return {f["name"]: f for f in r["functions"]}, r


HEAD = """#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "deep.h"
#define API(type) __attribute__((visibility("default"))) type
#define true ((cJSON_bool)1)
#define KIND(x) ((x)->type & 0xFF)
typedef int cJSON_bool;
static int calls;
enum { SMALL = 3, BIG = SMALL * 1000 };
typedef struct node { struct node *next; int type; long len; unsigned char tag; int b : 3; } Node;
struct pt { int x, y; };
void other(void) { calls++; }
"""
DEEP = "typedef unsigned char Byte;\n#define LIMIT 10u\nstatic inline int twice(int v) { return v / 2 * 2; }\n"


@unittest.skipUnless(shutil.which("clang"), "clang is not installed")
class Cut(unittest.TestCase):
    def verdicts(self, body, files=None, **expected):
        got, whole = results(dict({"a.c": HEAD + body, "include/deep.h": DEEP}, **(files or {})))
        for f, status in expected.items():
            self.assertIn(f, got, whole.get("error"))
            self.assertEqual(got[f]["status"], status, (f, got[f]["reason"], got[f]["universal"].get("cut_refused")))
        return got

    def test_macros_headers_enumerations_and_sizes(self):
        self.verdicts("""
// ensures: result >= 0 and result <= 9
API(int) digit(unsigned v) { return v % LIMIT; }
// ensures: result == 3000 or v <= 3
int big(int v) { return v > SMALL ? BIG : 0; }
// ensures: result == 3001 or v <= 3
int wrong(int v) { return v > SMALL ? BIG : 0; }
// ensures: result == 1
int size(void) { return sizeof(Byte); }
// ensures: result % 2 == 0
int even(int v) { return twice(v); }
// ensures: result == 1 or result == 0
cJSON_bool flag(Byte b) { return b > 7 ? true : 0; }
""", digit="paths_proved", big="paths_proved", wrong="counterexample_confirmed", size="paths_proved", even="paths_proved",
                      flag="paths_proved")

    def test_lines_stay(self):
        got = self.verdicts("\n\nint first(int v) { return v / 2; }\nint second(Byte v) {\n  if (v > 3)\n    return 10 / (v - 4);\n  return 0;\n}\n",
                            second="counterexample_confirmed")
        self.assertEqual(got["second"]["line"], HEAD.count("\n") + 4)

    def test_struct_members_are_inputs(self):
        got = self.verdicts("""
// ensures: result == 0 or item != NULL
int is_one(const Node * const item) { if (item == NULL) { return 0; } return KIND(item) == 1; }
// ensures: result >= 0
int kind(const Node *item) { return item ? item->type > 100 : -1; }
// requires: n->len >= 0 and n->len <= 1000
// ensures: result == n->len + 1
long grow(Node *n) { return n->len + 1; }
// ensures: result == old(n->type)
int take(Node *n) { int t = n->type; n->type = 0; return t; }
// ensures: result == p.x or result == p.y
int by_value(struct pt p, int k) { return k > 0 ? p.x : p.y; }
""", is_one="paths_proved", kind="counterexample_confirmed", grow="paths_proved", take="paths_proved", by_value="paths_proved")
        self.assertIn("item != NULL", json.dumps(got["kind"]["universal"]["failures"]))
        self.assertIn("provided that n is not null", got["grow"]["reason"])
        self.assertNotIn("provided", got["is_one"]["reason"])

    def test_struct_uses_that_are_refused(self):
        self.verdicts("""
// ensures: result == n->type
int after(Node *n) { int t = n->type; n->type = 0; return t; }
// ensures: result == 1
int alias(struct pt *p, struct pt *q) { p->x = 1; q->x = 2; return p->x; }
// ensures: result == 1
int member(struct pt *p, int *q) { p->x = 1; q[0] = 2; return p->x; }
int bits(Node *n) { return n->b; }
int chain(Node *n) { return n->next->type; }
int moved(struct pt *p) { return p[1].x; }
int address(struct pt *p) { int *q = &p->x; q[1] = 3; return p->y; }
int cast(struct pt *p) { return ((int *)p)[1]; }
""", **{k: "unsupported" for k in ("after", "alias", "member", "bits", "chain", "moved", "address", "cast")})

    def test_the_compiler_confirms_the_type_of_a_member(self):
        self.verdicts("struct w { Byte a; unsigned short b; char c; size_t d; };\n"
                      "// ensures: result >= 0 and result <= 65790\nlong sum(const struct w *p) { return p->a + p->b; }\n"
                      "// ensures: result >= -128 and result <= 127\nint letter(const struct w *p) { return p->c; }\n"
                      "// ensures: result >= 0\nsize_t large(const struct w *p) { return p->d + 1; }\n",
                      sum="paths_proved", letter="paths_proved", large="paths_proved")
        real = slice_c_structs.members
        with mock.patch.object(slice_c_structs, "members", lambda body: {k: t if k != "a" else real(body)["b"] for k, t in real(body).items()}):
            with tempfile.TemporaryDirectory() as d:
                path = os.path.join(d, "a.c")
                with open(path, "w") as fh:
                    fh.write("struct w { unsigned char a; unsigned short b; };\n\nint f(const struct w *p) { return p->a; }\n")
                with self.assertRaises(universal.Refused):          # were the type taken wrongly, the compiler would object
                    slice_c.cut(open(path).read(), "f", 3, path)

    def test_state_and_outside_code_are_refused(self):
        self.verdicts("""
int counted(int v) { return v + calls; }
int kept(Byte v) { static int n; n += v; return n; }
int outside(Byte v) { return v ? (int)strlen("abc") : 0; }
int reached(Byte v) { other(); return v; }
""", **{k: "unsupported" for k in ("counted", "kept", "outside", "reached")})

    def test_a_file_that_notices_the_checker(self):
        self.verdicts("""
// ensures: result == 1
int noticed(Byte v) {
#ifdef __OPTIMIZE__
  return 2;
#else
  return 1;
#endif
}
#ifdef __SANITIZE_ADDRESS__
#define ANSWER 1
#else
#define ANSWER 2
#endif
// ensures: result == 1
int hidden(Byte v) { return ANSWER; }
// ensures: result == 1
int placed(Byte v) { return __COUNTER__ ? 2 : 1; }
// ensures: result == 1
int timed(Byte v) { return __TIME__[0] ? 1 : 2; }
""", noticed="unsupported", hidden="unsupported", placed="unsupported", timed="unsupported")

    def test_names_mean_what_the_project_says(self):
        tricks = {
            "a type that looks like another one": ("typedef unsigned char int32;\n",
                                                   "// ensures: result == 300\nint f(int v) { return (int32)300; }\n"),
            "a macro for a keyword": ("#define long short\n", "// ensures: result == 70000\nint f(int v) { return (long)70000; }\n"),
            "a macro for a function": ("#define twice(x) 7\n", "// ensures: result % 2 == 0\nint f(int v) { return twice(v); }\n"),
            "a definition under a condition": ("#if LIMIT > 5\n#define K 2\n#else\n#define K 1\n#endif\n",
                                               "// ensures: result == 1\nint f(int v) { return K; }\n"),
        }
        for what, (before, after) in tricks.items():
            with self.subTest(what):
                got = self.verdicts(before + after)
                self.assertNotEqual(got["f"]["status"], "paths_proved", got["f"])

    def test_the_build_description_of_the_project(self):
        text = "#include \"k.h\"\n// ensures: result == K\nint f(int v) { return K; }\n// ensures: result == 5\nint g(int v) { return K; }\n"
        rows = [{"directory": ".", "file": "a.c", "command": "cc -DK=5 -Iinc -c a.c"}]
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "inc"))
            rows[0]["directory"] = d
            for f, t in {"a.c": text, "inc/k.h": "int other(void);\n", "compile_commands.json": json.dumps(rows)}.items():
                with open(os.path.join(d, f), "w") as fh:
                    fh.write(t)
            got = {f["name"]: f for f in project.check_file(d, "a.c", fresh=True)["functions"]}
            self.assertEqual(got["g"]["status"], "paths_proved", got["g"])
            self.assertIn("K=5", " ".join(got["g"]["universal"]["trusted"]))
            rows[0]["command"] = "cc -DK=6 -funsigned-char -Iinc -c a.c"
            with open(os.path.join(d, "compile_commands.json"), "w") as fh:
                json.dump(rows, fh)
            got = {f["name"]: f for f in project.check_file(d, "a.c")["functions"]}     # the stored result is not reused
            self.assertEqual(got["g"]["status"], "unsupported", got["g"])

    def test_a_changed_header_is_noticed(self):
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "include"))
            os.makedirs(os.path.join(d, ".git"))
            with open(os.path.join(d, "a.c"), "w") as fh:
                fh.write('#include <k.h>\n// ensures: result == 5\nint f(B v) { return K; }\n')
            for k, status in ((5, "paths_proved"), (6, "counterexample_confirmed")):
                with open(os.path.join(d, "include", "k.h"), "w") as fh:
                    fh.write("typedef unsigned char B;\n#define K %d\n" % k)
                self.assertEqual(project.check_file(d, "a.c")["functions"][0]["status"], status)


FORMS = """
int f0(unsigned char a, signed char b) { return a + b; }
unsigned char f1(int a, int b) { return (unsigned char)(a ^ b); }
short f2(short a, unsigned short b) { return (short)(a * 3 + b); }
long f3(int a, unsigned b) { return a > 0 ? a : b; }
long f4(signed char a, long b) { return b ? a : 5000000000L; }
int f5(unsigned char a, int b) { return ~a & b; }
int f6(signed char a, unsigned short b) { return -a - b; }
unsigned f7(unsigned char a, unsigned b) { return (a << 3) | (b >> 5); }
int f8(int a, int b) { switch (a % 5) { case 0: return 1; case 1: b = 2; case 2: b++; break; case -1: case -2: return -9; default: b = 7; } return b % 100; }
int f9(unsigned char a, short b) { static const signed char T[6] = {1, -2, 3, 4}; return a < 6 ? b > 0 : a; }
int f10(unsigned char a, signed char b) { a += b; b -= 3; a++; --b; return a * 1000 + b; }
int f11(int a, unsigned b) { return (a < 0) == (b > 7) ? (a < b) : 2; }
int f12(unsigned short a, short b) { a <<= 3; b >>= 2; return a - b; }
int f13(unsigned a, int b) { switch (a) { case 1: return 1; case 3u: return 2; } return b > 0; }
int f14(short a, int b) { return (a ? b ? (char)300 : a : 2) + 1; }
"""


@unittest.skipUnless(shutil.which("clang"), "clang is not installed")
class Agreement(unittest.TestCase):
    """For every new form the traced run and the real function give the same result."""

    def test_new_forms(self):
        text = "static const signed char TABLE[6] = {1, -2, 3, 4};\nint t(unsigned char a, short b) { return TABLE[a] + b; }\n" + \
            FORMS.replace("static const signed char T[6] = {1, -2, 3, 4}; ", "")
        rng, ran = random.Random(7), 0
        for fn in api.parse_source(text, "c"):
            alone = text if fn["name"] == "t" else fn["source"] + "\n"
            with tempfile.TemporaryDirectory() as work:
                mine = next(f for f in api.parse_source(alone, "c") if f["name"] == fn["name"])
                tracer = universal.CTracer(alone, mine, work)
                for _ in range(24):
                    row = []
                    for _, t in fn["params"]:
                        lo, hi = (-(1 << t.width - 1), (1 << t.width - 1) - 1) if t.signed else (0, (1 << t.width) - 1)
                        row.append(rng.choice([lo, hi, hi - 1, 0, 1, 2, 3, 5, 7, rng.randint(lo, hi), rng.randint(max(lo, -9), min(hi, 300))]))
                    a, b = tracer.run(row)["outcome"], tracer.run(row, plain=True)["outcome"]
                    ran += 1
                    self.assertEqual("fail" in a, "fail" in b, (fn["name"], row, a, b))
                    if "fail" not in a:
                        self.assertEqual(int(a["value"]), b["ret"], (fn["name"], row, a, b))
        self.assertEqual(ran, 24 * 16)

    def test_contents_of_a_table(self):
        got, _ = results({"a.c": "static const unsigned char T[8] = {1, 2, 3, 4, 5, 6, 7, 250};\n// requires: i < 8\n// ensures: result == i + 1 or i == 7\n"
                                 "int good(unsigned i) { return T[i]; }\n// requires: i < 8\n// ensures: result == i + 1\nint bad(unsigned i) { return T[i]; }\n"
                                 "int free_index(unsigned i) { return T[i]; }\n"})
        self.assertEqual({k: f["status"] for k, f in got.items()}, {
            "good": "paths_proved", "bad": "counterexample_confirmed", "free_index": "counterexample_confirmed"})


if __name__ == "__main__":
    unittest.main()
