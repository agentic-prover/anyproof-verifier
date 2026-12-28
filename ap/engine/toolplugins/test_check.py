"""test.check: property-based testing with shrinking, for Clojure. A test, never a proof.

The program that is run is the one of the Clojure language plug-in (langplugins/clojure.py) with its table of
inputs exchanged for test.check's generators. The user's file is loaded unchanged after the plug-in's check
of everything it names; the lines that call the function, write down what it did and tell a failure from an
exception of the function's own are the plug-in's text.

Who decides. The plug-in evaluates clauses in Python with exact integers and fractions, and so does this
adapter while test.check runs: the program writes an input, this process answers whether it satisfies
`requires`, the program calls the real function, and the plug-in's `judge` decides. test.check is told the
answer and shrinks by it. The two talk over pipes of their own (see qcheck.py), which the file cannot name.

test.check has no way to discard an input inside a property. An input that is not counted is therefore a
passing trial for test.check, and the numbers reported are those of this process, not test.check's.

A file whose namespace is one of Clojure's own, test.check's or the test program's is not run: its
definitions would replace the ones the test is made with.
"""
import ast
import glob
import json
import os
import re
import tempfile

from .. import backends, langtest
from ..langplugins import clojure as plug, fsharp as fs
from . import jqwik as shared, qcheck as talks

REQUIRE = """(require '[clojure.test.check :as tc] '[clojure.test.check.generators :as gen] '[clojure.test.check.properties :as prop])
"""
DRIVE = r"""
(def ^java.io.BufferedReader answers (java.io.BufferedReader. (java.io.FileReader. ^String (argv 3))))
(defn ask [& parts] (apply emit parts) (or (.readLine answers) (System/exit 9)))
(def ints [@INTS@])
(def words [@WORDS@])
(def g-int (gen/frequency [[5 (gen/choose -10 10)] [2 (gen/elements ints)] [2 gen/large-integer]
                           [1 (gen/elements [Long/MAX_VALUE Long/MIN_VALUE (dec Long/MAX_VALUE) (inc Long/MIN_VALUE)])]]))
(def g-float (gen/one-of [(gen/fmap #(/ (double %) 8.0) (gen/choose -1000 1000)) (gen/double* {:infinite? false :NaN? false})]))
(def g-bool gen/boolean)
(def g-str (gen/frequency [[4 (gen/fmap #(apply str %) (gen/vector (gen/elements "ab0 9A-z.") 0 6))]
                           [3 (gen/fmap #(apply str %) (gen/vector gen/char-ascii 0 12))] [1 (gen/elements words)]]))
(defn g-list [ordered g]
  (let [some-of (gen/vector g 0 12)] (if ordered (gen/frequency [[3 some-of] [1 (gen/fmap #(vec (sort %)) some-of)]]) some-of)))
(defn one [i values]
@CALL@)
(defn law [values]
  (case (ask "?" (enc-str values))
    "stop" true
    "no" true
    "yes" (do (one 0 values)
              (case (ask "!") "held" true "failed" false "skip" true (System/exit 9)))
    (System/exit 9)))
(let [said (try
             (let [r (tc/quick-check @TESTS@ (prop/for-all* [(gen/tuple @GENS@)] law) :seed @SEED@ :max-size 100)]
               (cond (true? (:pass? r)) "passed" (false? (:pass? r)) "failed" :else "nothing"))
             (catch Throwable e (str "error " (.replaceAll (str e) "\\s+" " "))))]
  (emit "=" said))
(.close log)
(System/exit 0)
"""


def jar():
    """The newest released test.check jar, or None."""
    for base in (os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")):
        hits = [h for h in glob.glob(os.path.join(glob.escape(os.path.join(base, "test-check")), "test.check-*.jar"))
                if re.search(r"test\.check-\d+(?:\.\d+)*\.jar$", h)] if base else []
        if hits:
            return max(hits, key=lambda h: [int(x) for x in re.findall(r"\d+", os.path.basename(h))])
    return None


def generator(kind):
    if kind.startswith("list:"):
        return "(g-list %s %s)" % ("true" if kind[5:] in ("int", "str", "float") else "false", generator(kind[5:]))
    return "g-" + kind


def program(st, text, tests, seed):
    """The test program: the plug-in's up to its table of cases, then `DRIVE`. None when it has another form."""
    whole = plug.PROGRAM
    at, start, end = whole.find("\n(loop [cases (seq (:cases meta-data))"), whole.find("        (let [args (mapv "), "          (emit row)\n"
    source = ";; ---- the file, loaded as it is\n"
    if at < 0 or start < at or whole.count(end) != 1 or whole.count(source) != 1:
        return None
    drive = DRIVE
    for old, new in (("@INTS@", " ".join(map(str, shared.constants(text, *plug.LONG)))),
                     ("@WORDS@", " ".join(json.dumps(w) for w in shared.words(text))),
                     ("@CALL@", whole[start:whole.index(end)] + "          (emit row))"), ("@TESTS@", str(tests)),
                     ("@GENS@", " ".join(generator(k) for k in st.kinds)), ("@SEED@", str(seed))):
        drive = drive.replace(old, new)
    return whole[:at].replace(source, REQUIRE + source) + drive


def space(text):
    """The namespace of the file."""
    first = next(iter(plug.read_all(text)), None)
    return first.items[1].text if first is not None and first.head() == "ns" and len(first.items) > 1 else "user"


class TestCheck(backends.Backend):
    name, langs, method, adapter = "test-check", ("clojure",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: test.check generators for the declared parameter types (finite doubles, ASCII strings of "
             "at most 12 characters, sequences of at most 12 elements), constants written in the file and the limits of long, "
             "the requires clauses used as a filter, the clauses evaluated with exact integers on what the real function "
             "did; a passing run says nothing about other inputs")
    install = "the jar org.clojure:test.check from Maven Central in $ANYPROOF_TOOLS/test-check; Clojure's own jars; Java"
    EXAMPLES, SECONDS, EACH, SHRINK_SECONDS, SEED = 1000, 20, 10, 5, 20261227
    HOW = "Doubles were finite, strings ASCII and at most 12 characters, sequences at most 12 elements"

    def detect(self):
        j = jar()
        return "test.check " + re.search(r"check-([\d.]+)\.jar$", j).group(1) if j and plug.jars() and backends.find_tool("java") else None

    def check(self, text, lang, func, spec, options):
        j, jars, java = jar(), plug.jars(), backends.find_tool("java")
        if lang != "clojure" or not j or not jars or not java:
            return None
        st = shared.stated(plug.LANGUAGE, text, func, spec)
        if st is None or re.match(r"(?:clojure|ap|cljs|java|javax)(?:\.|$)", space(text)):
            return None
        wanted, seconds = int(options.get("examples", self.EXAMPLES)), int(options.get("seconds", self.SECONDS))
        try:
            meta = json.loads(st.lang.harness(text, st.fn, [], st.kinds, st.requires, st.ensures))
        except langtest.Unreadable:
            return None                 # the file names something that is not run on generated inputs
        made = program(st, text, 30 * wanted, self.SEED)
        if made is None:
            return shared.open_("the test program of the Clojure plug-in does not have the form the test.check adapter was written for")
        ensures, limits = [ast.parse(c, mode="eval").body for c in st.ensures], [plug.LONG] * len(st.params)
        names = meta["params"]          # as the clauses write them

        def admit(row):
            return bool(fs.admitted(names, [fs.decode(row)], st.kinds, limits, st.requires))

        def decide(row, rows):
            if len(rows) != 2 or not all(isinstance(x, dict) and "i" in x for x in rows) or "in" not in rows[0] or "st" not in rows[1]:
                return "stop", "the lines written around a call are not understood"
            kind, said, clause = fs.judge(rows, 0, {"params": names, "cases": {"0": row}}, ensures)
            return kind, said, clause
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            env = st.lang.environment(work)
            for name, body in (("harness.clj", made), ("meta.edn", meta["edn"])):
                with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
                    fh.write(body)
            talk = talks.Pipes([java, "-XX:+UseSerialGC", "-XX:TieredStopAtLevel=1", "-Xshare:auto", "-XX:-UsePerfData", "-Xmx1g",
                                "-XX:-OmitStackTraceInFastThrow", "-Djava.awt.headless=true", "-cp", os.pathsep.join(jars + [j]),
                                "clojure.main", "harness.clj", "meta.edn", "@LOG@", "0", "@IN@"], work, env)
            got, trouble = {}, "nothing was run"
            try:
                got, trouble = talks.converse("test.check", talk, len(ensures), wanted, seconds, self.EACH, self.SHRINK_SECONDS, admit, decide)
            finally:
                code, said = talk.close()
        told = [x[len("not tested:"):].strip() for x in said.split("\n") if x.startswith("not tested:")]
        if trouble == "ended" and told:
            return shared.open_("test.check was not run: %s" % told[-1][:300])
        return talks.finish("test.check", st, text, func, spec, got, trouble, code, said, wanted, seconds, self.EACH, self.HOW, fs.decode)


BACKEND = TestCheck()
