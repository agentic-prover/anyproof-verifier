"""Clojure is tested against its contracts, not proved. Each tested function is one run of the JVM
(about a second), two when it fails. Contract comments start with `;`, so the shared patterns of
ap/engine/project.py are used here in the form that accepts it."""
import re
import unittest
from unittest import mock

CLJ_FILE = r'''(ns demo.numbers
  "Numbers; (defn ghost [x] x)"
  (:require [clojure.string :as str]
            [clojure.set :refer [union]]))

(def limits {:low 0 :high 10})

;; requires: lo <= hi
;; ensures: result >= lo && result <= hi
;; ensures: (x >= lo && x <= hi) ==> result == x
(defn clamp
  "Keeps x between two bounds (see [limits])."
  ^long [^long x ^long lo ^long hi]
  (cond (< x lo) lo (> x hi) hi :else x))

;; requires: len(xs) > 0
;; ensures: forall(k, 0, len(xs), xs[k] <= result)
;; ensures: exists(k, 0, len(xs), xs[k] == result)
;; @param xs integer[]
(defn max-of [xs] (reduce max xs))

;; Wrong only when every element is negative.
;; requires: len(xs) > 0
;; ensures: exists(k, 0, len(xs), xs[k] == result)
;; @param xs integer[]
(defn max-wrong [xs] (reduce max 0 xs))

;; requires: i >= 0 && i <= len(xs)
;; ensures: result == xs[i]
;; @param xs string[]
;; @param i integer
(defn pick [xs i] (nth xs i))

;; `+` throws on overflow.
;; ensures: result == a + b
(defn add [^long a ^long b] (+ a b))

;; `unchecked-add` wraps silently.
;; ensures: result == a + b
(defn add-wrapping [^long a ^long b] (unchecked-add a b))

;; ensures: result == x * x * x
(defn cube [^long x] (* x x x))

;; ensures: result == x * x * x
(defn cube-wrapping [^long x] (unchecked-multiply x (unchecked-multiply x x)))

;; ensures: result == x * x * x
(defn- cube-big [^long x] (*' x x x))

;; ensures: len(xs) == len(old(xs))
;; ensures: forall(k, 1, len(xs), xs[k - 1] <= xs[k])
(defn sort-it [^longs xs] (java.util.Arrays/sort xs))

;; Declines in four ways.
;; ensures: result == x_in
(defn choosy [^long x-in]
  {:pre [(not= x-in 5)]}
  (cond (= x-in 1) (throw (IllegalArgumentException. "one"))
        (= x-in 2) (throw (IllegalArgumentException. (:message {:message "two"})))
        (= x-in 3) (throw (ex-info "three" {:x x-in}))
        :else x-in))

;; ensures: result == x
(defn promises [^long x]
  {:pre [(number? x)] :post [(< % 50)]}
  x)

;; ensures: len(result) == len(s) - 2
(defn third [^String s] (subs s 2))

;; ensures: result == n
(defn digit [^long n] (case n 0 0, 1 1))

;; ensures: result == n
(defn parse [^String s] (Long/parseLong s))

;; ensures: result >= 0
(defn bad-call [^long n] (clamp n))

;; ensures: result >= 0
(defn nothing [^long n] (+ n (:missing limits)))

;; ensures: result >= 0
(defn not-a-number [^String s] (inc s))

;; ensures: result == xs[len(xs)]
;; @param xs integer[]
(defn size [xs] (count xs))

;; ensures: result > 0
(defn bare [x] 1)

;; ensures: result > 0
(defn many ([^long x] 1) ([^long x ^long y] 2))

;; ensures: result > 0
(defn rest-of [x & more] 1)

;; ensures: result > 0
(defn taken [{:keys [a]}] 1)

(comment (slurp "notes.txt"))
'''

OUTSIDE = ''';; ensures: result >= 0
(defn size [^String path] (count (%s path)))
'''


def found():
    from ap.engine import backends, langtest
    return all(backends.find_tool(p) for p in langtest.LANGUAGES["clojure"].needs)


def specs(text):
    from ap.engine import project
    with mock.patch.object(project, "CLAUSE", re.compile(project.CLAUSE.pattern.replace("(?:#", "(?:;+|#", 1))), \
            mock.patch.object(project, "LEAD", re.compile(project.LEAD.pattern.replace("(#", "(;|#", 1))):
        return project.source_specs(text, "clojure")


def functions(text):
    from ap.engine import project
    return {f["name"]: f for f in project.traced_report(text, "clojure", specs(text), 4000)["functions"]}


class Reading(unittest.TestCase):
    """The reader and the check of what a file uses need no JVM."""

    def test_contracts_are_found_at_the_readers_lines(self):
        from ap.engine import langtest
        rows = CLJ_FILE.split("\n")
        read = {f["name"]: f for f in langtest.LANGUAGES["clojure"].functions(CLJ_FILE)}
        self.assertNotIn("ghost", read)
        for name, f in read.items():
            self.assertIn(" " + name, rows[f["line"] - 1])
        got = specs(CLJ_FILE)
        self.assertEqual(set(got), set(read))
        self.assertEqual(got["max-wrong"], {"requires": ["len(xs) > 0"], "ensures": ["exists(k, 0, len(xs), xs[k] == result)"]})
        self.assertEqual(read["clamp"]["params"], [("x", "^long"), ("lo", "^long"), ("hi", "^long")])
        self.assertEqual(read["pick"]["params"], [("xs", "string[]"), ("i", "integer")])

    def test_kinds(self):
        from ap.engine import langtest
        kind = langtest.LANGUAGES["clojure"].kind
        self.assertEqual([kind(t) for t in ("integer", "double", "string", "boolean", "integer[]", "double[][]", "^long", "^String", "^longs")],
                         ["int", "float", "str", "bool", "list:int", "list:list:float", "int", "str", "list:int"])
        self.assertEqual([kind(t) for t in ("number", "map", "^Object", "^long[]", "?")], [None] * 5)

    def test_a_file_cannot_take_the_place_of_the_test_program(self):
        # loaded into the namespace of the harness, its own enc-str would hide a wrong result
        from ap.engine import langtest
        from ap.engine.langplugins.clojure import LANGUAGE
        body = "\n;; ensures: result == n\n(defn f [^long n] (unchecked-add n 1))\n"
        fn = {"name": "f", "params": [("n", "long")]}
        LANGUAGE.harness("(ns demo)" + body, fn, [[1]], ["int"], [], [])
        for name in ("ap.harness.main", "ap", "clojure.core", "java.util"):
            with self.assertRaises(langtest.Unreadable, msg=name):
                LANGUAGE.harness("(ns %s)" % name + body, fn, [[1]], ["int"], [], [])

    def test_what_a_file_may_use(self):
        from ap.engine import langtest      # noqa: F401 (first: it registers the plug-ins)
        from ap.engine.langplugins import clojure
        for text in ('(slurp "a")', "(java.io.File. \"a\")", "(System/exit 0)", "(Math/random)", "(.exec r)", "(. x getClass)",
                     "(ns a (:require [clojure.java.io :as io]))", "(ns a (:import (java.io File)))", "(clojure.core/eval '(+ 1 2))",
                     "(def seen (atom 0))", "(let [n (atom 0)] (defn f [] (swap! n inc)))", "(defn f [x] (def y x))",
                     "(clojure.java.shell/sh \"ls\")", "(def xs (long-array 3))", "(Thread/sleep 1)", "(.getClass x)", "(rand-int 3)",
                     "(import 'java.util.Random)", "(import '(java.util Random))", "(defn f [] #'clojure.java.shell/sh)",
                     "(def b (StringBuilder.))", "(map read-string xs)"):
            self.assertIsNotNone(clojure.outside(clojure.read_all(text)), text)
        for text in ('(def s "slurp") ; (slurp)', "(comment (slurp 1))", "#_(slurp 1) (def x 1)", "(Math/abs -1)", "(.length ^String s)",
                     "(ns a (:require [clojure.string :as s])) (s/join xs)", "(defn f [n] (let [a (atom 0)] (swap! a + n) @a))",
                     "(defn f [] (throw (IllegalStateException. \"x\")))", "(defrecord Point [x y]) (defn f [] (Point. 1 2))",
                     "(/ a b)", "(def c \\() (def d [\\\" \\newline])", "(re-find #\"a\\\"(\" s)"):
            self.assertIsNone(clojure.outside(clojure.read_all(text)), text)


@unittest.skipUnless(found(), "java or the Clojure jars are not installed")
class Clojure(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.got = functions(CLJ_FILE)

    def failure(self, name):
        return self.got[name]["universal"]["failures"][0]

    def test_statuses(self):
        want = {n: "tested_no_violation" for n in ("clamp", "max-of", "cube-big", "sort-it", "choosy")}
        want.update({n: "counterexample_confirmed" for n in (
            "max-wrong", "pick", "add", "add-wrapping", "cube", "cube-wrapping", "promises", "third", "digit", "parse", "bad-call", "nothing", "not-a-number")})
        want.update({n: "unsupported" for n in ("size", "bare", "many", "rest-of", "taken")})
        self.assertEqual({n: f["status"] for n, f in self.got.items()}, want, {n: f["reason"] for n, f in self.got.items()})

    def test_passing_is_a_test_and_says_so(self):
        for name in ("clamp", "max-of", "sort-it", "cube-big", "choosy"):
            f = self.got[name]
            self.assertIn("not a proof", f["reason"])
            self.assertEqual(f["universal"]["tested"]["unread"], [])
            self.assertGreater(f["universal"]["tested"]["ran"], 100)

    def test_wrong_function_fails_on_a_real_input(self):
        fail = self.failure("max-wrong")
        self.assertTrue(fail["inputs"]["xs"] and all(x < 0 for x in fail["inputs"]["xs"]))
        self.assertEqual((fail["clause"], fail["outcome"]), ("exists(k, 0, len(xs), xs[k] == result)", "returns 0"))

    def test_runtime_errors_are_failures(self):
        self.assertEqual(self.failure("pick")["inputs"]["i"], len(self.failure("pick")["inputs"]["xs"]))
        for name, word in (("pick", "IndexOutOfBounds"), ("third", "IndexOutOfBounds"), ("cube", "overflow"),
                           ("digit", "No matching clause"), ("parse", "NumberFormatException"), ("bad-call", "ArityException"),
                           ("nothing", "NullPointerException"), ("not-a-number", "ClassCastException"), ("promises", "Assert failed")):
            self.assertIsNone(self.failure(name)["clause"])
            self.assertIn(word, self.failure(name)["outcome"])
        self.assertGreaterEqual(self.failure("promises")["inputs"]["x"], 50)

    def test_silent_wraparound_breaks_a_clause_about_integers(self):
        fail = self.failure("cube-wrapping")
        exact = fail["inputs"]["x"] ** 3
        self.assertFalse(-2 ** 63 <= exact < 2 ** 63)
        self.assertEqual(fail["outcome"], "returns %d" % ((exact + 2 ** 63) % 2 ** 64 - 2 ** 63))

    def test_overflow_at_the_limit_on_a_given_input(self):
        from ap.engine import langtest
        for name, clause, outcome in (("add", None, "raises java.lang.ArithmeticException: long overflow"),
                                      ("add-wrapping", "result == a + b", "returns %d" % -2 ** 63)):
            got = langtest.test(langtest.LANGUAGES["clojure"], CLJ_FILE, name, {"ensures": ["result == a + b"]},
                                given=[[2 ** 63 - 2, 1], [2 ** 63 - 1, 1]])
            self.assertEqual(got["failure"], {"inputs": {"a": 2 ** 63 - 1, "b": 1}, "outcome": outcome, "clause": clause})

    def test_what_is_not_tested_says_why(self):
        for name, why in (("size", "could not be evaluated"), ("bare", "@param x integer"), ("many", "several parameter lists"),
                          ("rest-of", "variadic"), ("taken", "destructuring")):
            self.assertIn(why, self.got[name]["reason"])

    def test_files_that_reach_outside_are_not_run(self):
        f = functions(OUTSIDE % "slurp")["size"]
        self.assertEqual(f["status"], "unsupported")
        self.assertIn("not run on generated inputs: the file uses slurp", f["reason"])


if __name__ == "__main__":
    unittest.main()
