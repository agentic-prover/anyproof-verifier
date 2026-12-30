"""JBMC on methods inside a project: what it is given, what it may call a pass, and what a rerun confirms."""
import os
import re
import shutil
import tempfile
import unittest
from pathlib import Path

from ap.engine import backends, front_ts, jbmc_project

READY = bool(backends.find_tool("jbmc") and shutil.which("javac") and shutil.which("java") and jbmc_project.models())


@unittest.skipUnless(READY, "JBMC with its model library and a JDK are needed")
class Project(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cache = tempfile.TemporaryDirectory()
        cls.before = os.environ.get("ANYPROOF_CACHE")
        os.environ["ANYPROOF_CACHE"] = cls.cache.name

    @classmethod
    def tearDownClass(cls):
        os.environ.pop("ANYPROOF_CACHE")
        if cls.before is not None:
            os.environ["ANYPROOF_CACHE"] = cls.before
        cls.cache.cleanup()

    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name).resolve()

    def write(self, name, text):
        p = self.root / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
        return p

    def ask(self, name, body, spec=None, at=None, head="", tail="", **options):
        """The answer for the method `name` of a class A whose members are `body`."""
        text = "package p;\n%s\npublic class A {\n%s\n}\n%s\n" % (head, body, tail)
        p = self.write("src/main/java/p/A.java", text)
        if at is None:
            at = next(i for i, line in enumerate(text.split("\n"), 1) if " %s(" % name in line)
        return jbmc_project.check(str(p), text, name, at, spec, options)

    def refused(self, res, *words):
        self.assertEqual(res["status"], "inconclusive", res)
        for w in words:
            self.assertIn(w, res["reason"])


class Verdicts(Project):
    def test_a_proof_needs_every_input_and_every_round(self):
        self.assertEqual(self.ask("f", "static int f(int a) { return a & 3; }".replace("static int f", " static int f"),
                                  {"ensures": ["0 <= result && result <= 3"]})["status"], "tool_proved")
        r = self.ask("f", " static int f(int n) { int i = 0; while (i < n) i++; return i; }", {"requires": ["n >= 0"], "ensures": ["result == n"]})
        self.assertEqual(r["status"], "bounded_no_violation", r)
        self.assertIn("5 rounds only", r["reason"])

    def test_an_array_seen_as_an_object_is_no_proof(self):
        for e in ("(Object) new int[1 + c] instanceof Cloneable", "(Object) new int[1 + c] instanceof java.io.Serializable", "(Object) new int[1 + c][2] instanceof Object[]"):
            r = self.ask("f", " static int f(int c) { return %s ? 1 : 0; }" % e, {"requires": ["c == 0"], "ensures": ["result == 0"]})
            self.refused(r, "Object[]")
        self.assertEqual(self.ask("f", " static int f(int c) { return (Object) new int[1 + c] instanceof int[] ? 1 : 0; }", {"requires": ["c == 0"], "ensures": ["result == 1"]})["status"], "tool_proved")

    def test_a_defect_beyond_the_bound_is_no_proof(self):
        r = self.ask("f", " static int f(int n) { int s = 0; for (int i = 0; i < n; i++) { s++; if (i == 50) return 1 / 0; } return s; }")
        self.assertNotEqual(r["status"], "tool_proved")

    def test_a_wrong_contract_is_confirmed_by_a_run(self):
        r = self.ask("f", " static int f(int a) { return a & 3; }", {"ensures": ["result <= 2"]})
        self.assertEqual(r["status"], "potential_counterexample", r)
        self.assertTrue(r["failures"][0]["reran"])
        self.assertEqual(r["failures"][0]["clause"], "result <= 2")

    def test_requires_that_nothing_meets(self):
        self.refused(self.ask("f", " static int f(int a) { return a; }", {"requires": ["a > 3", "a < 2"], "ensures": ["result == 9"]}), "no input")

    def test_a_clause_that_cannot_be_stated_is_not_asked(self):
        self.assertIsNone(self.ask("f", " static int f(int a) { return a; }", {"ensures": ["result == mystery(a)"]}))
        self.assertIsNone(self.ask("f", " static int f(int a) { return a; }", {"raises": ["ValueError: a < 0"]}))

    def test_inputs_with_a_limit_are_never_a_proof(self):
        for body in (" static int f(int[] a) { return a.length; }", " static int f(String s) { return s.length(); }", " int k; int f(int a) { return k; }"):
            self.assertEqual(self.ask("f", body)["status"], "bounded_no_violation", body)

    def test_an_argument_check_is_behaviour(self):
        body = " static void ok(boolean b) { if (!b) throw new IllegalArgumentException(); }\n static char f(String s, int i) { ok(i >= 0 && i < s.length()); return s.charAt(i); }"
        r = self.ask("f", body)
        self.assertEqual(r["status"], "bounded_no_violation", r)
        self.assertIn("throws on purpose", " ".join(r["notes"]))
        r = self.ask("f", body.replace(" && i < s.length()", ""))
        self.assertTrue(r["failures"][0]["reran"], r)
        self.assertIn("StringIndexOutOfBounds", r["failures"][0]["what"])

    def test_what_is_caught_is_no_failure(self):
        r = self.ask("f", " static char f(String s, int i) { try { return s.charAt(i); } catch (IndexOutOfBoundsException e) { return 0; } }")
        self.assertEqual(r["status"], "bounded_no_violation", r)


class Resolution(Project):
    def test_a_neighbour_with_the_name_of_a_library_class(self):
        self.write("src/main/java/p/Math.java", "package p;\nclass Math { static int abs(int a) { return a; } }\n")
        r = self.ask("f", " static int f(int a) { return Math.abs(a); }", {"requires": ["a > -100"], "ensures": ["result >= 0"]})
        self.assertEqual(r["status"], "potential_counterexample", r)
        self.assertTrue(r["failures"][0]["reran"])

    def test_overloads_by_their_whole_signature(self):
        body = " static int f(int a) { return a & 1; }\n static int f(long a) { return 7; }"
        self.assertEqual(self.ask("f", body, {"ensures": ["result <= 1"]}, at=4)["status"], "tool_proved")
        self.assertEqual(self.ask("f", body, {"ensures": ["result <= 1"]}, at=5)["status"], "potential_counterexample")

    def test_a_line_inside_the_method_names_it(self):
        body = " static int f(int a) {\n  return a & 1; }\n static int f(long a) {\n  return 7; }"
        self.assertEqual(self.ask("f", body, {"ensures": ["result <= 1"]}, at=5)["status"], "tool_proved")
        self.refused(self.ask("f", body, at=99), "not found once")

    def test_private_and_inner(self):
        r = self.ask("f", " static class In { private static int f(int a) { return 1 / (a & 1); } }")
        self.assertEqual(r["status"], "potential_counterexample", r)
        self.assertTrue(r["failures"][0]["reran"])

    def test_the_project_is_not_written_to(self):
        self.ask("f", " static int f(int a) { return a; }")
        self.assertEqual([str(p.relative_to(self.root)) for p in self.root.rglob("*") if p.is_file()], ["src/main/java/p/A.java"])

    def test_a_missing_dependency(self):
        self.refused(self.ask("f", " static int f(int a) { return org.gone.B.g(a); }"), "does not compile")

    def test_a_class_without_its_source_is_not_trusted(self):
        # an old build of B says 1; its source is gone
        d = self.root / "old"
        self.write("old/B.java", "package p; public class B { public static int g() { return 1; } }")
        import subprocess
        subprocess.run(["javac", "-d", str(self.root / "target" / "classes"), str(d / "B.java")], check=True, timeout=60)
        shutil.rmtree(d)
        self.write("pom.xml", "<project/>")
        r = self.ask("f", " static int f(int a) { return B.g(); }", {"ensures": ["result == 1"]})
        self.refused(r)

    def test_a_built_class_older_than_its_source(self):
        import subprocess
        b = self.write("src/main/java/p/B.java", "package p; public class B { public static int g() { return 1; } }")
        self.write("pom.xml", "<project/>")
        subprocess.run(["javac", "-d", str(self.root / "target" / "classes"), str(b)], check=True, timeout=60)
        b.write_text("package p; public class B { public static int g() { return 2; } }")
        os.utime(b, (1, 1))         # even when the file times say otherwise
        r = self.ask("f", " static int f(int a) { return B.g(); }", {"ensures": ["result == 1"]})
        self.assertEqual(r["status"], "potential_counterexample", r)


class MissingCode(Project):
    def test_native(self):
        self.refused(self.ask("f", " static native int g();\n static int f(int a) { g(); return a; }"), "A.g")

    def test_models_that_leave_inputs_out(self):
        self.refused(self.ask("f", ' static String f(String a, String b) { return String.join("-", a, b); }'), "String.join")

    def test_what_a_jvm_computes_otherwise(self):
        for body in (" static int f(int a, int b) { return a >> b; }", " static double f(double a, double b) { return a % b; }",
                     " static boolean f(int a) { Integer x = a, y = a; return x == y; }"):
            self.refused(self.ask("f", body), "differently")

    def test_library_code_that_is_another_one(self):
        # JBMC's model of Double.hashCode is `return 0`; its rules for characters and for the text of a double are wrong for some
        self.refused(self.ask("f", " static int f(double d) { return Double.hashCode(d); }", {"ensures": ["result == 0"]}), "Double.hashCode")
        for body in (" static int f(char c) { return Character.digit(c, 16); }", " static String f(double d) { return Double.toString(d); }",
                     ' static String f(double d) { return "x" + d; }', " static boolean f(String s) { return s.equalsIgnoreCase(s); }",
                     " static boolean f(char c) { return g(c); }\n static boolean g(char c) { return Character.isLetterOrDigit(c); }"):
            self.refused(self.ask("f", body), "differently")

    def test_a_shift_within_the_width_is_right(self):
        self.assertEqual(self.ask("f", " static int f(int a, int b) { return a >>> (b & 31); }")["status"], "tool_proved")


class Unsteady(Project):
    CASES = {
        "assert": (" static int f(int a) { int b = a; assert (b = 1) == 1; return b; }", {"ensures": ["result == 1"]}),
        "assert that calls": (" static int[] c = {0};\n static boolean set(int[] x) { x[0] = 1; return true; }\n static int f(int a) { int[] x = new int[1]; assert set(x); return x[0]; }",
                              {"ensures": ["result == 1"]}),
        "static": (" static int n = 1;\n static int f(int a) { return n; }", {"ensures": ["result == 1"]}),
        "first call": (" static int n;\n static int f(int a) { return n++; }", {"ensures": ["result == 0"]}),
        "table": (" static final int[] T = {1, 2};\n static int f(int a) { return T[0]; }", {"ensures": ["result == 1"]}),
        "property": (' static int f(int a) { return System.getProperty("x") == null ? 1 : 2; }', None),
        "boolean property": (' static int f(int a) { return Boolean.getBoolean("x") ? 1 : 2; }', None),
        "environment": (' static int f(int a) { return System.getenv("x") == null ? 1 : 2; }', None),
        "time": (" static long f(int a) { return System.nanoTime(); }", None),
        "random": (" static int f(int a) { return new java.util.Random().nextInt(); }", None),
        "Math.random": (" static double f(int a) { return Math.random(); }", None),
        "identity": (" static int f(int a) { return System.identityHashCode(A.class); }", None),
        "hashCode": (" static int f(int a) { return new Object().hashCode(); }", None),
        "reflection": (" static int f(int a) { return A.class.getDeclaredMethods().length; }", None),
        "locale": (" static String f(String s) { return s.toLowerCase(); }", None),
        "thread": (" static int f(int a) { new Thread().start(); return a; }", None),
        "processors": (" static int f(int a) { return Runtime.getRuntime().availableProcessors(); }", None),
    }

    def test_none_of_these_is_a_pass(self):
        for name, (body, spec) in self.CASES.items():
            with self.subTest(name):
                r = self.ask("f", body, spec)
                self.assertNotIn(r["status"], ("tool_proved", "bounded_proof", "bounded_no_violation"), r)
                self.assertTrue(r["reason"])

    def test_the_same_in_another_file(self):
        self.write("src/main/java/p/B.java", "package p;\nclass B { static int n = 1; static int g() { return n; } }\n")
        self.refused(self.ask("f", " static int f(int a) { return B.g(); }", {"ensures": ["result == 1"]}), "B.n")

    def test_annotations_that_are_not_here(self):
        r = self.ask("f", " static int f(@Nullable Object @Nullable ... a) { return a.length; }", head="import org.jspecify.annotations.Nullable;")
        self.assertEqual(r["status"], "bounded_no_violation", r)
        self.assertIn("annotations", " ".join(r["notes"]))

    def test_two_classes_of_one_name(self):
        self.write("src/main/java/p/B.java", "package p;\nclass B { static int g() { return 1; } }\n")
        self.write("src/main/java/p/C.java", "package p;\nclass C { }\nclass B { static int g() { return 2; } }\n")
        self.refused(self.ask("f", " static int f(int a) { return B.g(); }", {"ensures": ["result == 1"]}))

    def test_a_nested_class_of_the_same_name_is_another_class(self):
        self.write("src/main/java/p/B.java", "package p;\nclass B { static int g() { return 1; } }\n")
        self.write("src/main/java/p/C.java", "package p;\nclass C { static class B { } }\n")
        self.assertEqual(self.ask("f", " static int f(int a) { return B.g(); }", {"ensures": ["result == 1"]})["status"], "tool_proved")

    def test_an_annotation_that_rewrites_code(self):
        self.write("src/main/java/lombok/SneakyThrows.java", "package lombok;\npublic @interface SneakyThrows { }\n")
        self.refused(self.ask("f", " @SneakyThrows\n static int f(int a) { return a; }", head="import lombok.SneakyThrows;"))


class Connection(Project):
    def test_the_adapter_judges_overloads_state_and_reruns(self):
        text = ("public class A {\n  // ensures: result <= 2\n  static int f(int a) { return a & 3; }\n  static int n;\n  static int g(int a) { return n; }\n"
                "  // ensures: result == 1\n  static int h(int a) { return 1; }\n  static int h(long a) { return 2; }\n}\n")
        p = self.write("A.java", text)
        from ap.engine.project import source_specs
        b = backends.Jbmc()
        self.assertTrue(b.detect())
        rows = [{"name": n, "function": n, "line": k, "status": "unsupported", "reason": ""} for n, k in (("f", 3), ("g", 5), ("h", 7), ("h", 8))]
        b.assist_file(text, "java", {"functions": rows, "specs": source_specs(text, "java")}, "6", {"path": str(p)})
        self.assertEqual([r["status"] for r in rows], ["potential_counterexample", "unsupported", "unsupported", "unsupported"])
        self.assertIn("another call", rows[1]["backend"]["reason"])
        self.assertNotIn("backend", rows[2])
        self.assertIn("java", b.compiles_project)

    def test_a_confirmed_failure_in_the_whole_answer(self):
        self.write("src/main/java/p/B.java", "package p;\nclass B { static int[] make(int n) { return new int[n & 3]; } }\n")
        text = "package p;\npublic class A {\n  static int f(int n) { return B.make(n)[0]; }\n}\n"
        self.write("src/main/java/p/A.java", text)
        from ap.engine import project
        r = project.check_file(self.root, "src/main/java/p/A.java", backend="hybrid")
        f = next(e for e in r["functions"] if e["name"] == "f")
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        self.assertEqual(f["found_by"], "jbmc")



ARRAYS = """public class A {
    // requires: all(a[i] <= a[i + 1] for i in range(0, a.length - 1))
    // ensures: result >= -1 && result < a.length
    // ensures: result == -1 || a[result] == key
    // ensures: result != -1 || all(a[i] != key for i in range(0, a.length))
    public static int search(int[] a, int key) { int l = 0, h = a.length - 1; while (l <= h) { int m = (l + h) >>> 1; if (a[m] == key) return m; if (a[m] < key) l = m + 1; else h = m - 1; } return -1; }
    // ensures: result != -1 || all(a[i] != key for i in range(0, a.length))
    public static int unsortedSearch(int[] a, int key) { int l = 0, h = a.length - 1; while (l <= h) { int m = (l + h) >>> 1; if (a[m] == key) return m; if (a[m] < key) l = m + 1; else h = m - 1; } return -1; }
    // requires: a.length > 0
    // ensures: all(result >= a[i] for i in range(0, a.length)) && any(result == a[i] for i in range(0, a.length))
    public static int max(int[] a) { int b = a[0]; for (int x : a) b = Math.max(b, x); return b; }
    // ensures: all(a[i] <= a[i + 1] for i in range(0, a.length - 1))
    public static void sort(int[] a) { for (int i = 1; i < a.length; i++) { int x = a[i], j = i - 1; while (j >= 0 && a[j] > x) { a[j + 1] = a[j]; j--; } a[j + 1] = x; } }
    // ensures: all(a[i] <= a[i + 1] for i in range(0, a.length - 1))
    public static void sortBad(int[] a) { for (int i = 1; i < a.length; i++) if (a[i - 1] > a[i]) { int t = a[i]; a[i] = a[i - 1]; a[i - 1] = t; } }
    // ensures: a[a.length] == 0 || true
    public static int outside(int[] a) { return 0; }
    // ensures: a[-1] == 0 || true
    public static int before(int[] a) { return 0; }
    // ensures: all(i >= 0 for i in range(0, 1000))
    public static int never(int x) { return x; }
    // ensures: old(a[0]) == a[0]
    public static void entry(int[] a) { if (a.length > 0) a[0] = 1; }
    // ensures: all(any(a[i] == b[j] for j in range(0, b.length)) for i in range(0, a.length)) ==> result
    public static boolean nested(long[] a, long[] b) { for (long x : a) { boolean f = false; for (long y : b) f |= x == y; if (!f) return false; } return true; }
    // ensures: all(result != i * i for i in range(0, 4))
    public static int square(short x) { return x * x; }
}
"""


@unittest.skipUnless(READY, "JBMC with its model library and a JDK are needed")
class ContractsOverArrays(unittest.TestCase):
    """Lengths, elements and ranges. A clause that reads outside an array, or whose range is never followed to its end, is no pass."""

    def test_verdicts(self):
        from concurrent.futures import ThreadPoolExecutor
        from ap.engine import project, universal
        lines = ARRAYS.split("\n")
        at = {re.search(r"(\w+)\(", x)[1]: k + 1 for k, x in enumerate(lines) if "public static" in x}
        want = {"search": "bounded_no_violation", "unsortedSearch": "potential_counterexample", "max": "bounded_no_violation", "sort": "bounded_no_violation",
                "sortBad": "potential_counterexample", "outside": "inconclusive", "before": "inconclusive", "never": "inconclusive", "entry": None,
                "nested": "bounded_no_violation", "square": "potential_counterexample"}
        self.assertEqual(set(want), set(at))
        with tempfile.TemporaryDirectory() as d:
            os.mkdir(os.path.join(d, "src"))
            path = os.path.join(d, "src", "A.java")
            with open(path, "w") as fh:
                fh.write(ARRAYS)

            def one(name):
                spec = {k: [universal.c_ops(c) for c in v] for k, v in project.spec_above(lines, at[name], "java").items()}
                return name, jbmc_project.check(path, ARRAYS, name, at[name], spec)
            with ThreadPoolExecutor(3) as ex:
                got = dict(ex.map(one, at))
        for name, status in want.items():
            with self.subTest(name):
                self.assertEqual(status, got[name] and got[name]["status"], got[name])
                if status == "potential_counterexample":
                    self.assertTrue(got[name]["failures"][0].get("reran"), got[name])


if __name__ == "__main__":
    unittest.main()
