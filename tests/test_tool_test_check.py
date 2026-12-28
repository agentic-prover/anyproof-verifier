"""test.check as a chosen method for Clojure: a test, never a proof; a failure is confirmed by running the real function."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import project
from ap.engine.toolplugins import test_check as tool

SOURCE = ''';; requires: len(xs) > 0
;; ensures: exists(k, 0, len(xs), xs[k] == result)
;; ensures: forall(k, 0, len(xs), xs[k] <= result)
;; @param xs integer[]
(defn biggest [xs] (reduce max xs))

;; ensures: result == a - b
(defn sub [^long a ^long b] (unchecked-subtract a b))

;; ensures: result >= 0
(defn size [^long n] (if (= n Long/MIN_VALUE) n (Math/abs n)))

;; ensures: len(result) == len(xs)
;; @param xs integer[]
(defn cap [xs] (vec (take 7 xs)))

;; ensures: result >= 0
(defn root [^long n] (if (neg? n) (throw (IllegalArgumentException. "negative")) n))

;; ensures: result == n
(defn endless [^long n] (loop [] (if (= n 7) (recur) n)))

;; ensures: result == n
(defn noisy [^long n] (println "=passed") (println "!") n)

;; ensures: result == max_len
(defn same [^long max-len] max-len)

;; ensures: result
;; @param s string
;; @param ys string[]
;; @param x double
(defn mixed [s ^Boolean b x ys ^longs zs] (or (= "" s) b (= x x) (empty? ys) (alength zs)))
'''


def ask(name, requires=(), ensures=(), source=SOURCE, **options):
    return tool.BACKEND.check(source, "clojure", name, {"requires": list(requires), "ensures": list(ensures)}, options)


@unittest.skipUnless(tool.BACKEND.detect(), "test.check is not installed")
class TestTestCheck(unittest.TestCase):
    def failure(self, *args, **more):
        got = ask(*args, **more)
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertIn("alone in a new process", got["failures"][0]["reason"])
        return got["failures"][0]

    def through_the_project(self, name):
        part = next(p for p in SOURCE.split("\n\n") if "\n(defn %s " % name in p)
        with tempfile.TemporaryDirectory() as d:
            Path(d, "unit.clj").write_text(part + "\n", encoding="utf-8")
            return project.check_file(d, "unit.clj", fresh=True, backend="test-check")["functions"][0]

    def test_a_correct_function_is_tested_and_not_proved(self):
        f = self.through_the_project("biggest")
        self.assertEqual((f["status"], f["backend"]["tool"]), ("tested_no_violation", "test-check"), f)
        self.assertEqual(f["backend"]["examples"], 1000)
        self.assertIn("1000 distinct generated inputs", f["reason"])
        self.assertIn("not a proof", f["reason"].lower())

    def test_a_failure_is_confirmed(self):
        f = self.through_the_project("size")
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        self.assertEqual(f["universal"]["failures"][0]["inputs"], {"n": -2 ** 63})

    def test_failures_are_shrunk(self):
        self.assertEqual(len(self.failure("cap", [], ["len(result) == len(xs)"])["inputs"]["xs"]), 8)

    def test_a_wraparound_is_found(self):
        i = self.failure("sub", [], ["result == a - b"])["inputs"]
        self.assertFalse(-2 ** 63 <= i["a"] - i["b"] < 2 ** 63)

    def test_declined_inputs_are_not_counted(self):
        got = ask("root", [], ["result >= 0"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        self.assertGreater(got["declined"], 0)

    def test_nothing_evaluated_is_never_a_pass(self):
        for args, words in ((("same", ["max_len > 5 && max_len < 3"], ["result == 12345"]), "none was both accepted"),
                            (("same", [], ["result == max_len // 0"]), "had no value"),
                            (("endless", [], ["result == n"]), "did not return")):
            got = ask(*args)
            self.assertEqual(got["status"], "inconclusive", got)
            self.assertIn(words, got["reason"])

    def test_names_and_types(self):
        for name, ensures in (("same", "result == max_len"), ("noisy", "result == n")):
            got = ask(name, [], [ensures])
            self.assertEqual(got["status"], "tested_no_violation", got["reason"])
        got = ask("mixed", [], ["len(s) >= 0 && len(zs) >= 0 && x == x"])
        self.assertEqual(got["status"], "tested_no_violation", got["reason"])

    def test_names_with_another_meaning(self):
        # the real function is run with the file's own `+` and `count`; the clause means what it always means
        self.failure("f", [], ["result == a + b"], source="(ns demo (:refer-clojure :exclude [+]))\n(defn + [a b] (- a b))\n(defn f [^long a ^long b] (+ a b))\n")
        self.failure("f", [], ["result == len(xs)"],
                     source="(ns demo (:refer-clojure :exclude [count]))\n(defn count [x] 0)\n;; @param xs integer[]\n(defn f [xs] (count xs))\n")
        # a file that would replace the definitions the test is made with
        for space in ("clojure.test.check", "clojure.test.check.generators", "clojure.core", "ap.harness.main"):
            self.assertIsNone(ask("f", [], ["result == a"], source="(ns %s)\n(defn f [^long a] a)\n" % space), space)

    def test_what_cannot_be_stated_or_run_is_not_asked(self):
        self.assertIsNone(ask("same", [], ["result == zz"]))
        self.assertIsNone(ask("same"))
        self.assertIsNone(ask("f", [], ["result >= 0"], source="(defn f [^long n] (count (slurp \"x\")))\n"))
        self.assertIsNone(ask("f", [], ["result >= 0"], source="(def k (atom 0))\n(defn f [^long n] (swap! k inc))\n"))

    def test_a_tool_that_breaks_is_not_a_pass(self):
        self.failure("size", [], ["result >= 0"])           # unbroken, it fails on this
        old = tool.DRIVE
        try:
            for change in (("(let [said (try", "(System/exit 0)\n(let [said (try"), ('"failed" false', '"failed" true'), ("(defn law [values]", "(defn law [values")):
                tool.DRIVE = old.replace(*change)
                self.assertNotEqual(old, tool.DRIVE)
                self.assertEqual(ask("size", [], ["result >= 0"])["status"], "inconclusive", change)
        finally:
            tool.DRIVE = old


if __name__ == "__main__":
    unittest.main()
