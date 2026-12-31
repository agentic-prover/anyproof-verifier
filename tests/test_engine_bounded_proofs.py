"""A bounded tool's run is a proof only when that run left nothing out; and CBMC on functions inside a project."""
import os
import shutil
import tempfile
import io
import unittest
import unittest.mock
from unittest import mock

from ap.engine import api, backends, cbmc_project, project

C = """static int seen;
// ensures: result >= 0 && result <= 3
int mod4(unsigned a) { int n = 0; while (a & 3) { a--; n++; } return n; }
// ensures: result <= 2
int mod4_wrong(unsigned a) { int n = 0; while (a & 3) { a--; n++; } return n; }
// ensures: result == 0
int slow(int a) { int i = 0; while (i < a) i++; return 0; }
// ensures: result == 0
int late(int a) { int i = 0; while (i < a) i++; return i == 40; }
int deep(int a) { return a > 0 && a < 100 ? deep(a - 1) : 0; }
// ensures: result == 0
int state(void) { return seen; }
void bump(void) { seen++; }
int missing(int);
int gone(int a) { return missing(a) > 0; }
// requires: a > 3 && a < 2
// ensures: result == 1
int never(int a) { return 0; }
"""
JAVA = """public class A {
// ensures: result >= 0 && result <= 3
static int mod4(int a) { int n = 0; while ((a & 3) != 0) { a--; n++; } return n; }
// ensures: result <= 2
static int mod4Wrong(int a) { int n = 0; while ((a & 3) != 0) { a--; n++; } return n; }
// ensures: result == 0
static int slow(int a) { int i = 0; while (i < a) i++; return 0; }
// ensures: result == 0
static int outside(int a) { return Integer.bitCount(a) > 40 ? 1 : 0; }
// ensures: result <= 6
static int size(int[] a) { return a.length; }
// ensures: result == 1
static int lower(int a) { return helper(a); }
static int helper(int a) { return B.other(a); }
}
class B { static int other(int a) { return 1; } }
"""
CPP = """#include <vector>
// requires: n >= 0 && n <= 100000
// ensures: result == n
int count(int n) { int i = 0; while (i < n) i++; return i; }
// requires: n >= 0 && n <= 100000
// ensures: result != 50
int late(int n) { int i = 0; while (i < n) i++; return i; }
// ensures: result <= 4
int size(std::vector<int> a) { return (int)a.size(); }
"""


def ask(text, lang, name, tool):
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, name)
        with open(path, "w") as fh:
            fh.write(text)
        rep = {"functions": [{"function": f["name"], "name": f["name"], "line": f["line"], "status": "unsupported", "reason": ""}
                             for f in api.parse_source(text, lang)]}
        project.hybrid(text, lang, rep, path, project.source_specs(text, lang), tool)
    return {f["name"]: f["status"] for f in rep["functions"]}


class Proofs(unittest.TestCase):
    def same(self, got, **want):
        for name, status in want.items():
            with self.subTest(name):
                self.assertIn(got[name], status if isinstance(status, tuple) else (status,), got)

    @unittest.skipUnless(shutil.which("cbmc"), "cbmc is not installed")
    def test_cbmc(self):
        self.same(ask(C, "c", "a.c", "cbmc"), mod4="tool_proved", mod4_wrong="potential_counterexample" if not shutil.which("clang++")
                  else ("potential_counterexample", "counterexample_confirmed"), slow="bounded_proof",
                  late="bounded_proof", deep="bounded_proof", gone=("unsupported", "inconclusive"), never=("unsupported", "inconclusive"))

    @unittest.skipUnless(shutil.which("cbmc") and shutil.which("goto-harness") and shutil.which("clang"), "cbmc or clang is not installed")
    def test_cbmc_in_a_project(self):
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "a.c")
            with open(path, "w") as fh:
                fh.write(C)
            specs = project.source_specs(C, "c")
            got = {n: cbmc_project.check(path, n, specs.get(n))["status"] for n in (
                "mod4", "mod4_wrong", "slow", "late", "deep", "state", "gone", "never")}
        self.same(got, mod4="tool_proved", mod4_wrong="potential_counterexample", slow="bounded_no_violation", late="bounded_no_violation",
                  deep="bounded_no_violation", state="inconclusive", gone="inconclusive", never="inconclusive")

    @unittest.skipUnless(backends.find_tool("jbmc") and shutil.which("javac"), "jbmc or a JDK is not installed")
    def test_jbmc(self):
        got = ask(JAVA, "java", "A.java", "jbmc")
        # lower calls a class of the same project, whose code JBMC is given and follows
        self.same(got, mod4="tool_proved", mod4Wrong=("potential_counterexample", "counterexample_confirmed"), slow="bounded_proof", size="bounded_proof", lower="tool_proved")
        for name in ("outside", "size"):        # code of the library, a limited array
            self.assertNotEqual(got[name], "tool_proved", got)

    @unittest.skipUnless(backends.find_tool("esbmc"), "esbmc is not installed")
    def test_esbmc_by_induction(self):
        got = ask(CPP, "cpp", "a.cpp", "esbmc")
        self.same(got, count="tool_proved")
        for name in ("late", "size"):
            self.assertEqual(got[name], "bounded_proof", got)


class Limits(unittest.TestCase):
    """The word proof is used for a bounded run only when the tool covered everything inside limits that are named."""

    def test_only_sizes_are_limits(self):
        self.assertEqual("loops and recursion up to 7 rounds", backends.within(8))        # a `while` unwound 8 times ends within 7 rounds
        self.assertIn("at most 4", backends.within(8, ["arrays have at most 4 elements"]))
        for other in ("variables outside functions have their first values", "the class B starts without an error, although it calls x"):
            self.assertIsNone(backends.within(8, ["arrays have at most 4 elements", other]))

    def test_the_label(self):
        base = {"status": "bounded_no_violation", "reason": "T found nothing within 8 rounds; this is not a proof"}
        self.assertEqual("bounded_no_violation", backends.named(base)["status"])            # nothing said: a search that may have stopped
        self.assertEqual("bounded_no_violation", backends.named(dict(base, within=None))["status"])
        self.assertEqual("inconclusive", backends.named(dict(base, status="inconclusive", within="x"))["status"])
        got = backends.named(dict(base, within="loops up to 8 rounds"))
        self.assertEqual("bounded_proof", got["status"])
        self.assertNotIn("not a proof", got["reason"])
        f = {"name": "f", "line": 1, "status": "bounded_proof", "backend": got}
        self.assertIn("only for: loops up to 8 rounds", project.headline(f))
        said = __import__("io").StringIO()
        project.render({"path": "a.c", "functions": [f]}, out=said)        # also without --all
        self.assertIn("only for: loops up to 8 rounds", said.getvalue())

    def test_it_counts_as_bounded_and_never_as_proved(self):
        from ap.engine import methods
        rep = [{"functions": [{"name": "f", "status": "bounded_proof"}], "specs": {"f": {"ensures": ["result == 1"]}}}]
        self.assertEqual(2, project.exit_code(rep, contracts=True))
        self.assertEqual(2, project.exit_code(rep, strict=True))
        self.assertEqual(0, project.exit_code(rep, strict=True, enough="bounded"))
        self.assertNotIn("bounded_proof", methods.ACCEPT["proved"])
        self.assertNotIn("bounded_proof", project.FINAL)

    def test_a_finished_run_of_cbmc_is_told_from_one_that_was_cut(self):
        def run(results, code=10):
            out = mock.Mock(stdout=__import__("json").dumps([{"result": results}]), returncode=code)
            with mock.patch.object(backends.procs, "call", return_value=out):
                return backends.nothing_left_out(["cbmc"], ".", 5, True)
        reach = {"status": "FAILURE", "property": "h.assertion.1", "description": "anyproof reachable"}
        loop = {"status": "FAILURE", "property": "f.unwind.0", "description": "unwinding assertion loop 0"}
        self.assertEqual("all", run([reach]))
        self.assertEqual("cut", run([reach, loop]))
        self.assertIsNone(run([loop]))                                                       # the end was never reached
        self.assertIsNone(run([reach, dict(loop, status="UNKNOWN")]))
        self.assertIsNone(run([reach, {"status": "FAILURE", "property": "f.overflow.1", "description": "overflow"}]))
        self.assertIsNone(run([reach], code=6))


@unittest.skipUnless(shutil.which("cbmc") and shutil.which("goto-harness") and shutil.which("clang"), "cbmc or clang is not installed")
class InAProject(unittest.TestCase):
    TEXT = """#include <stddef.h>
#include <stdlib.h>
#include "ext.h"
typedef unsigned char byte;
struct node { struct node *next; int v; };
struct buf { byte *data; size_t len, cap; double d; };
// ensures: result >= 0
int total(const struct node *p) { int n = 0; while (p && n < 1000) { n++; p = p->next; } return n; }
// ensures: result <= 2
int total_bad(const struct node *p) { int n = 0; while (p && n < 1000) { n++; p = p->next; } return n; }
// requires: b->len < b->cap
// ensures: b->len == old(b->len) + 1 && b->len <= b->cap
void push(struct buf *b) { b->len++; }
// ensures: b->len <= b->cap
void push_bad(struct buf *b) { b->len++; }
int first(const struct node *p) { return p->next->v; }
// requires: n >= 1 && len(a) == n
int last(const int *a, int n) { return a[n - 1]; }
// requires: n >= 1 && len(a) == n
int past(const int *a, int n) { return a[n]; }
size_t slen(const char *s) { size_t n = 0; while (s[n]) n++; return n; }
// ensures: result == 7
int other(void) { return seven(); }
// ensures: result == 8
int other_bad(void) { return seven(); }
// ensures: b->d >= 0
void real(struct buf *b) { b->d = 1; }
// ensures: result >= a
unsigned wraps(unsigned a) { return a + 1; }
// requires: a >= 0
// ensures: result == a // 2
int half(int a) { return a / 2; }
// ensures: result == a // 2
int half_bad(int a) { return a / 2; }
"""
    WANT = dict(total="bounded_no_violation", total_bad="potential_counterexample", push="bounded_no_violation",
                push_bad="potential_counterexample", first="potential_counterexample", last="bounded_no_violation",
                past="potential_counterexample", slen="bounded_no_violation", other=("tool_proved", "bounded_proof", "bounded_no_violation"),
                other_bad="potential_counterexample", real="inconclusive", wraps="potential_counterexample", half="tool_proved",
                half_bad="potential_counterexample")

    def test_structures_strings_arrays_and_other_files(self):
        with tempfile.TemporaryDirectory() as d:
            for name, text in (("a.c", self.TEXT), ("ext.h", "int seven(void);\n"), ("ext.c", '#include "ext.h"\nint seven(void) { return 7; }\n')):
                with open(os.path.join(d, name), "w") as fh:
                    fh.write(text)
            specs = project.source_specs(self.TEXT, "c")
            for name, want in self.WANT.items():
                with self.subTest(name):
                    got = cbmc_project.check(os.path.join(d, "a.c"), name, specs.get(name))
                    self.assertIn(got["status"], want if isinstance(want, tuple) else (want,), got)

    def test_a_structure_by_value_is_no_plain_input(self):
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "a.c")
            with open(path, "w") as fh:
                fh.write("struct s { struct s *n; int v; };\nint f(struct s p) { return p.n && p.n->n && p.n->n->n && p.n->n->n->n && "
                         "p.n->n->n->n->n ? 1 / (p.v - p.v) : 0; }\ntypedef enum { A, B } e;\nint g(e x) { return x == A; }\n")
            self.assertNotEqual(cbmc_project.check(path, "f", None)["status"], "tool_proved")
            self.assertNotEqual(cbmc_project.check(path, "g", None)["status"], "potential_counterexample")

    def test_number_types_named_in_headers_are_numbers(self):
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "a.c")
            with open(path, "w") as fh:
                fh.write('#include <stdint.h>\n#include "t.h"\nint f(int32_t a, mine b) { return a < 5 && b > 3; }\n')
            with open(os.path.join(d, "t.h"), "w") as fh:
                fh.write("typedef unsigned short mine;\n")
            self.assertEqual(cbmc_project.check(path, "f", None)["status"], "tool_proved")

    def test_code_that_is_another_one_in_another_build(self):
        one = "// ensures: result == 1\n"
        cases = {
            "optimised": "#ifdef __OPTIMIZE__\n#define K 2\n#else\n#define K 1\n#endif\nint f(int n) { return K; }\n",
            "a checker": "#ifdef __CPROVER__\nint k(void) { return 1; }\n#else\nint k(void) { return 2; }\n#endif\nint f(int n) { return k(); }\n",
            "a mark of CBMC": "#if defined(__CPROVER) || defined(__CPROVER__) || defined(CBMC) || defined(__GOTO_CC__)\nenum { K = 1 };\n"
                              "#else\nenum { K = 2 };\n#endif\nint f(int n) { return K; }\n",
            "a check switched off": "#pragma CPROVER check push\n#pragma CPROVER check disable \"signed-overflow\"\n"
                                    "int f(int n) { return n + 1 > n || 1; }\n#pragma CPROVER check pop\n",
            "an enumerator": "enum e { A,\n#ifdef __OPTIMIZE__\nX,\n#endif\nB };\nint f(int n) { return B; }\n",
            "a member": "struct s { char a;\n#ifdef __OPTIMIZE__\nlong b;\n#endif\n};\ntypedef struct s S;\nint f(int n) { return sizeof(S); }\n",
            "packing": "#ifdef __OPTIMIZE__\n#pragma pack(1)\n#endif\nstruct s { char a; int b; };\nint f(int n) { return sizeof(struct s) == 8; }\n",
            "a table": "#ifdef __OPTIMIZE__\nstatic const int t[] = {2};\n#else\nstatic const int t[] = {1};\n#endif\nint f(int n) { return t[0]; }\n",
            "a variable of a hidden type": "#ifdef __OPTIMIZE__\n#define L 2\n#else\n#define L 1\n#endif\nstatic struct { int a[L]; } v;\n"
                                           "int f(int n) { return sizeof v == 4; }\n",
            "a counter": "int f(int n) { return __COUNTER__ == 0 ? 1 : 2; }\n",
            "a place": "int f(int n) { return __FILE__[0] == 47 || 1 ? 1 : 2; }\n",
            "a type": "#ifdef __OPTIMIZE__\ntypedef char T;\n#else\ntypedef int T;\n#endif\nint f(int n) { return (T)257 == 257; }\n",
            "a type in a type": "#ifdef __OPTIMIZE__\ntypedef char T;\n#else\ntypedef int T;\n#endif\nstruct s { T a; };\n"
                                "int f(int n) { return sizeof(struct s) == 4; }\n",
            "in a header": "#include \"h.h\"\nint f(int n) { return H; }\n",
            "a function of a header": "#include \"h.h\"\nint f(int n) { return h(); }\n",
            "order in a macro of a header": "#include \"h.h\"\nint f(int n) { int i = 0; return PAIR(i) == PAIR(i) || 1; }\n",
            "order in a function of a header": "#include \"h.h\"\nint f(int n) { return order() || 1; }\n",
        }
        header = ("#ifdef __OPTIMIZE__\n#define H 2\nstatic int h(void) { return 2; }\n#else\n#define H 1\nstatic int h(void) { return 1; }\n"
                  "#endif\n#define PAIR(i) (i++ - i++)\nstatic int order(void) { int i = 0; return i++ - i++; }\n")
        for what, text in cases.items():
            with self.subTest(what), tempfile.TemporaryDirectory() as d:
                for name, body in (("h.h", header), ("a.c", text.replace("int f(", one + "int f("))):
                    with open(os.path.join(d, name), "w") as fh:
                        fh.write(body)
                got = cbmc_project.check(os.path.join(d, "a.c"), "f", {"ensures": ["result == 1"]})
                self.assertIn(got["status"], ("inconclusive", "potential_counterexample"), got["reason"])

    def test_code_that_is_the_same_in_every_build(self):
        text = ("#include <assert.h>\n#include <string.h>\n#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n#ifdef __OPTIMIZE__\nint unused(int n) { return 2; }\n#endif\n"
                "static bool no(void *p) { return p == NULL ? false : true; }\n"
                "int f(int n) { assert(n == n); uint8_t b[4] = {7}; memset(b, 0, sizeof b); return b[1] + 1 + no(NULL); }\n")
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "a.c")
            with open(path, "w") as fh:
                fh.write(text)
            got = cbmc_project.check(path, "f", {"ensures": ["result == 1"]})
            self.assertEqual(got["status"], "tool_proved", got["reason"])

    def test_variables_that_outlive_a_call_take_every_value(self):
        from ap.engine import project
        text = ("static int calls;\nstatic const int fixed = 3;\n"
                "// ensures: result == 0\nint first(int n) { return calls++ == 0 ? 0 : 1; }\n"
                "// ensures: result == 0\nint inner(int n) { static int k; return k++ == 0 ? 0 : 1; }\n"
                "// ensures: result >= 0 and result <= 3\nint any(int n) { calls = calls & 3; return calls; }\n"
                "// ensures: result == 3\nint table(int n) { return fixed; }\n")
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "a.c"), "w") as fh:
                fh.write(text)
            got = {f["name"]: f["status"] for f in project.check_file(d, "a.c", backend="cbmc", fresh=True)["functions"]}
        self.assertNotIn(got["first"], ("tool_proved", "paths_proved", "bounded_proof", "bounded_no_violation"))
        self.assertNotIn(got["inner"], ("tool_proved", "paths_proved", "bounded_proof", "bounded_no_violation"))
        self.assertEqual(got["any"], "tool_proved")
        self.assertIn(got["table"], ("tool_proved", "paths_proved"))

    def test_such_variables_beside_objects(self):
        """With pointers among the parameters the harness generator gives the variables their values."""
        text = ("struct n { struct n *next; int v; };\nstatic int k; static struct n *head; static const int c = 3; static int arr[4];\n"
                "static struct { int q; } w;\nint one(struct n *p) { k = !k; return k ? 0 : 1 / (k - k); }\n"
                "int inner(struct n *p) { static int z; return z == 0 ? 0 : 1 / (z - z); }\nint heads(struct n *p) { return head ? 1 / (k - k) : 0; }\n"
                "int tab(struct n *p) { return arr[2] == 0 ? 0 : 1 / (k - k); }\nint str(struct n *p) { return w.q == 0 ? 0 : 1 / (k - k); }\n"
                "int fixed(struct n *p) { return c == 3 ? 0 : 1 / (k - k); }\nvoid push(struct n **top, struct n *x) { x->next = *top; *top = x; }\n")
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "a.c")
            with open(path, "w") as fh:
                fh.write(text)
            for f, want in dict(one="inconclusive", inner="inconclusive", heads="inconclusive", tab="inconclusive", str="inconclusive",
                                fixed="bounded_no_violation", push="bounded_no_violation").items():
                with self.subTest(f):
                    self.assertEqual(cbmc_project.check(path, f, None)["status"], want)

    def test_a_second_try_with_smaller_limits(self):
        """What the first try had no time for is asked with fewer rounds, and the answer says so."""
        text = ("struct n { struct n *next; int v; };\nint walk(struct n *p) { int s = 0; while (p) { s ^= p->v; p = p->next; } return s; }\n"
                "int late(struct n *p, int a) { int i = 0; while (i < a) i++; return i == 4 ? 1 / (i - 4) : 0; }\n"
                "int far(int a) { int i = 0; while (i < a && i < 4) i++; return i == 4 ? 1 / (i - 4) : 0; }\n")
        real = cbmc_project.procs.call

        def slow(args, **more):
            if args[0] == "cbmc" and args[args.index("--unwind") + 1] == "5":
                raise cbmc_project.subprocess.TimeoutExpired(args, 1)
            return real(args, **more)
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "a.c")
            with open(path, "w") as fh:
                fh.write(text)
            with unittest.mock.patch.object(cbmc_project.procs, "call", slow):
                got = {f: cbmc_project.check(path, f, None) for f in ("walk", "late", "far")}
        self.assertEqual(got["walk"]["status"], "bounded_no_violation", got["walk"])
        self.assertIn("at most 1 deep", got["walk"]["reason"])
        for f in ("late", "far"):
            self.assertEqual(got[f]["status"], "bounded_no_violation", got[f])       # never a proof: rounds were left out
            self.assertIn("1 rounds only", got[f]["reason"])

    def test_what_was_assumed_is_said(self):
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "a.c")
            with open(path, "w") as fh:
                fh.write("struct s { struct s *n; int v; };\nint f(struct s *p, const char *t) { return p->v == t[0]; }\n")
            got = cbmc_project.check(path, "f", None)
        self.assertEqual(got["status"], "bounded_no_violation", got)
        for words in ("not null", "terminated string", "not a proof"):
            self.assertIn(words, got["reason"])


BUFFERS = """#include <stddef.h>
#include <stdint.h>
%s
int enc(const uint8_t *in, size_t n, char *out, size_t cap) {
  size_t i;
  if (cap < 2 * n + %d) return -1;
  for (i = 0; i < n; i++) { out[2*i] = "0123456789abcdef"[in[i] >> 4]; out[2*i+1] = "0123456789abcdef"[in[i] & 15]; }
  out[2*n] = 0;
  return 0;
}
"""


@unittest.skipUnless(shutil.which("cbmc") and shutil.which("goto-harness"), "CBMC is not installed")
class HowLongTheBuffersAre(unittest.TestCase):
    def ask(self, contract, room):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "a.c"), "w") as fh:
                fh.write(BUFFERS % (contract, room))
            report = project.check_file(d, "a.c", fresh=True)
        out = io.StringIO()
        project.render(report, out=out)
        return report["functions"][0], out.getvalue()

    def test_the_missing_lines_are_named(self):
        f, text = self.ask("", 1)
        self.assertEqual(f["status"], "potential_counterexample", f)
        self.assertIn("add '// requires: len(in) >= n' and '// requires: len(out) >= cap'", text)

    def test_with_them_the_right_code_passes_and_the_wrong_fails(self):
        said = "// requires: len(in) >= n && len(out) >= cap"          # `in` is a word of Python
        f = self.ask(said, 1)[0]
        self.assertEqual(f["status"], "bounded_no_violation")
        self.assertIn("no proof here: the list has no StringLiteral", f["reason"])
        f, text = self.ask(said, 0)
        self.assertIn(f["status"], ("potential_counterexample", "counterexample_confirmed"))
        self.assertNotIn("does not say how long", text)


if __name__ == "__main__":
    unittest.main()
