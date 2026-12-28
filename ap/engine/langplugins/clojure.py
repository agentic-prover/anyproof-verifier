"""Clojure, tested against its contract (no proof method here).

Clojure has no parameter types. The kinds of the parameters are read from comment lines under
the contract lines, or from type hints on the parameters; one of the two is enough, and when both
are there they must agree:

    ;; requires: len(xs) > 0
    ;; ensures: forall(k, 0, len(xs), xs[k] <= result)
    ;; @param xs integer[]
    (defn max-of [xs] (reduce max xs))

    ;; ensures: result == a + b
    (defn add [^long a ^long b] (+ a b))

Comments: `integer`, `double`, `string`, `boolean`, and `T[]`, a vector of T. Hints: `^long`,
`^double`, `^String`, `^Long`, `^Double`, `^Boolean`, and the arrays `^longs` and `^doubles`.
In a clause a parameter `max-len` is written `max_len`, and `even?` is written `even`: `-` is
minus there. Integers are 64-bit `Long`s: `+ - *` throw ArithmeticException on overflow (a
failure), `unchecked-add` and its kind wrap silently (seen by a clause).

What is called: `defn` and `defn-` at the top level of the file with one parameter list of plain
names. Several arities, `& rest`, destructuring, macros and multimethods are not tested.

How. The file is loaded unchanged by `java -cp <the three jars> clojure.main`; no `clj` tool, no
`~/.m2`. One process makes all calls of a function. It writes down arguments, result and
arguments after the call; the clauses are evaluated in Python with exact integers and fractions
(see fsharp.py and lua.py). Vectors, lists, lazy sequences and arrays are sequences in a clause,
`nil` is a value equal only to nil, a ratio is its exact value; keywords, maps and sets have no
value in a clause. A sequence is gone through inside the call, so an error in a lazy one counts.

What counts as a failure (clause -1): ArithmeticException, IndexOutOfBoundsException,
ClassCastException, NullPointerException, ArityException and StackOverflowError of any origin; a
false `:post` condition; `case` and `condp` without a matching clause; and any other exception
raised by library code (`(first 5)`, `(Long/parseLong "a")`). The function declines the input
with an exception that the file's own code throws, `ex-info`, a false `:pre` or a false `assert`.
A failure is run again alone in a new process before it is reported.

What is not run. Clojure can reach all of Java, so the check is a list of what is allowed, not of
what is forbidden: the file may name the classes in CLASSES, the libraries clojure.string and
clojure.set, itself, and clojure.core without the names in DENIED. State made at top level
(`atom`, `ref`, arrays) and `def` inside a function are refused too. `(comment ...)` is ignored.
"""
import ast
import glob
import json
import os
import re
import subprocess
import sys

from ..langtest import Language, Unreadable
from .fsharp import WANTED, admitted, as_json, read_rows, settle, step
from .lua import check
from .. import procs

LIBRARIES = {"clojure.string", "clojure.set", "clojure.core"}
CLASSES = {"Math", "StrictMath", "Long", "Integer", "Short", "Byte", "Double", "Float", "Boolean", "Character", "String", "Number",
           "Object", "StringBuilder", "CharSequence", "Comparable", "Iterable", "BigInteger", "BigDecimal", "BigInt", "Ratio",
           "ArrayList", "ArrayDeque", "LinkedList", "HashMap", "TreeMap", "LinkedHashMap", "HashSet", "TreeSet", "PriorityQueue",
           "Arrays", "Collections", "List", "Map", "Set", "Collection", "Iterator", "Comparator", "Throwable"}
PACKAGES = {"java.lang", "java.util", "java.math", "clojure.lang"}
DENIED = set("""slurp spit eval read read-string read-line read+string load load-file load-string load-reader compile rand rand-int
rand-nth random-sample random-uuid shuffle future future-call pmap pcalls pvalues agent send send-off send-via await await-for
promise add-watch alter-var-root intern in-ns ns-unmap ns-resolve resolve requiring-resolve find-var find-ns the-ns ns-map
ns-publics ns-interns ns-aliases all-ns create-ns remove-ns with-redefs with-redefs-fn var-set push-thread-bindings proxy
gen-class gen-interface seque file-seq line-seq with-open add-classpath tap> add-tap gensym time bean locking monitor-enter
monitor-exit new . .. *in* *assert* *command-line-args* *compile-path* *read-eval* *data-readers* add-lib add-libs sync-deps
stream-seq! stream-into! memfn""".split())
INSIDE = {"def", "defn", "defn-", "defonce", "defmacro", "defmulti", "defmethod", "declare", "extend", "extend-type",
          "extend-protocol", "set!", "require", "use", "import", "alias", "refer"}
STATE = re.compile(r"^(?:atom|ref|volatile!|transient|aclone|amap|into-array|make-array|to-array(?:-2d)?|\w+-array|delay|iterator-seq)$")
METHODS = re.compile(r"\.-?(?:get(?:Class|Method|Declared|Constructor|Field|Resource|Package|Module|Protection|Annotation|Root|RawRoot|"
                     r"Integer|Long|Boolean|Enclosing|Nest|Record|Interfaces|Superclass)\w*|forName|newInstance|invoke\w*|exec|"
                     r"exit|wait|notify\w*|hashCode|load\w*|start|stream|parallel\w*|bindRoot|alterRoot|swapRoot|doReset|"
                     r"setAccessible|asSubclass|arrayType|cast)$")
STATICS = {"Math/random", "StrictMath/random", "Long/getLong", "Integer/getInteger", "Boolean/getBoolean", "Collections/shuffle"}
TYPES = {"integer": "int", "double": "float", "string": "str", "boolean": "bool", "^long": "int", "^Long": "int", "^double": "float",
         "^Double": "float", "^String": "str", "^Boolean": "bool", "^longs": "list:int", "^doubles": "list:float"}
LONG = (-2 ** 63, 2 ** 63 - 1)


# ------------------------------------------------------------------ reading Clojure

class Node:
    """A form: kind is "sym", "kw", "atom" (numbers, strings, characters, patterns), "(", "[", "{", "#{",
    or "pre" for a form behind a reader prefix; `items` are the forms inside, `meta` its hints."""

    def __init__(self, kind, text, at, items=(), meta=()):
        self.kind, self.text, self.at, self.items, self.meta = kind, text, at, list(items), list(meta)

    def head(self):
        return self.items[0].text if self.kind == "(" and self.items and self.items[0].kind == "sym" else None


TOKEN = re.compile(r'[^\s,()\[\]{}";@^`~\\]+')


def read_form(text, i):
    """(the form at or after i, or None at the end or at a closing bracket, the offset after it)."""
    n = len(text)
    while i < n:
        c = text[i]
        if c.isspace() or c == ",":
            i += 1
        elif c == ";" or text.startswith("#!", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("#_", i):
            node, i = read_form(text, i + 2)
            if node is None:
                raise Unreadable("a reader prefix without a form")
        else:
            break
    if i >= n or text[i] in ")]}":
        return None, i
    c, at = text[i], i
    for opening, closing in (("#(", ")"), ("#{", "}"), ("(", ")"), ("[", "]"), ("{", "}")):
        if text.startswith(opening, i):
            items, i = [], i + len(opening)
            while True:
                node, i = read_form(text, i)
                if node is None:
                    break
                items.append(node)
            if i >= n or text[i] != closing:
                raise Unreadable("brackets that do not match")
            return Node("(" if opening == "#(" else opening, "", at, items), i + 1
    if c == '"' or text.startswith('#"', i):
        j = i + (1 if c == '"' else 2)
        while j < n and text[j] != '"':
            j += 2 if text[j] == "\\" else 1
        return Node("atom", text[i:j + 1], at), j + 1
    if c == "\\":
        m = re.match(r"\\(?:u[0-9a-fA-F]{4}|o[0-7]{1,3}|newline|space|tab|backspace|formfeed|return|.)", text[i:], re.S)
        return Node("atom", m.group(0), at), i + m.end()
    if c == "^" or text.startswith("#^", i):
        hint, i = read_form(text, i + (1 if c == "^" else 2))
        node, i = read_form(text, i)
        if hint is None or node is None:
            raise Unreadable("a hint without a form")
        node.meta.insert(0, hint)
        return node, i
    for prefix in ("#=", "#?", "#'", "~@", "'", "@", "`", "~"):
        if text.startswith(prefix, i):
            if prefix in ("#=", "#?"):
                raise Unreadable("not run on generated inputs: the file uses %s" % prefix)
            node, i = read_form(text, i + len(prefix))
            if node is None:
                raise Unreadable("a reader prefix without a form")
            return Node("pre", prefix, at, [node]), i
    m = TOKEN.match(text, i)
    if not m:
        raise Unreadable("the character %r" % c)
    word = m.group(0)
    kind = "kw" if word[0] == ":" else "atom" if re.match(r"[+-]?\d|##", word) else "sym"
    if kind == "sym" and word[0] == "#" and word != "#":        # a tagged literal: #inst "..."
        node, i = read_form(text, m.end())
        return Node("pre", word, at, [node] if node else []), i
    return Node(kind, word, at), m.end()


def read_all(text):
    forms, i = [], 0
    while True:
        node, i = read_form(text, i)
        if node is None:
            if i < len(text):
                raise Unreadable("a closing bracket too many")
            return forms
        forms.append(node)


def walk(node):
    if node.head() == "comment":
        return
    yield node
    for x in node.meta + node.items:
        yield from walk(x)


def plain(name):
    """How a clause writes a Clojure name."""
    return re.sub(r"[?!*']+$", "", name).replace("-", "_")


def outside(forms):
    """What the file names that is not allowed, as text; None when there is nothing."""
    own = {"user"} | {f.items[1].text for f in forms if f.head() == "ns" and len(f.items) > 1}
    nodes = [n for f in forms for n in walk(f)]
    spaces, defined = LIBRARIES | own, set()
    for n in nodes:
        if n.kind == "[" and n.items and n.items[0].text in spaces:
            for a, b in zip(n.items, n.items[1:]):
                if a.text in (":as", ":as-alias"):
                    spaces = spaces | {b.text}
        if n.head() in ("def", "defonce", "defrecord", "deftype", "defprotocol", "definterface") and len(n.items) > 1:
            defined.add(n.items[1].text)

    def a_class(name):
        pack, _, short = name.rpartition(".")
        return (not pack or pack in PACKAGES) and (short in CLASSES or short in defined or re.match(r"^\w*(?:Exception|Error)$", short))
    for n in nodes:
        if n.kind != "sym":
            continue
        t = n.text
        space, slash, name = t.partition("/") if len(t) > 1 and not t.startswith("/") else ("", "", t)
        if slash:
            if t in STATICS or t.rpartition(".")[2] in STATICS or METHODS.match("." + name.lstrip(".")):
                return t
            if space in spaces:
                if name in DENIED:
                    return t
            elif not a_class(space):
                return t
        elif t in DENIED:
            return t
        elif t.startswith("."):
            if METHODS.match(t):
                return t
        elif t.endswith("."):
            if not a_class(t[:-1]):
                return t
        elif "." in t:
            if not (t in LIBRARIES or t in own or t in PACKAGES or a_class(t)):
                return t
        elif re.match(r"^[A-Z]\w\w+$", t) and not a_class(t):
            return t
    for f in forms:
        # what one call could leave behind for the next
        function = f.head() in ("defn", "defn-", "defmacro", "defmethod")
        if f.head() == "comment":
            continue
        for n in (x for item in f.items[1:] for x in walk(item)):
            if function and n.head() in INSIDE:
                return "%s inside a function" % n.head()
            if not function and n.kind == "sym" and (STATE.match(n.text) or n.text.endswith(".") or n.text.endswith("/new")):
                return "%s at top level, which may keep state between calls" % n.text
    return None


PROGRAM = r"""(ns ap.harness.main)
(set! *warn-on-reflection* false)
(def ^java.util.List argv (vec *command-line-args*))
(def meta-data (read-string (slurp (argv 0))))
(def ^java.io.Writer log (java.io.FileWriter. ^String (argv 1)))
(def only (when (> (count argv) 2) (Long/parseLong (argv 2))))

(defn stop [why]
  (.write *err* (str "not tested: " (.replaceAll (str why) "\\s+" " ") "\n"))
  (.flush *err*)
  (System/exit 3))

(defn text [^StringBuilder b ^String s]
  (.append b \")
  (dotimes [i (.length s)]
    (let [c (int (.charAt s i))]
      (if (and (<= 32 c 126) (not= c 34) (not= c 92))
        (.append b (char c))
        (.append b (format "\\u%04x" c)))))
  (.append b \"))

(defn other [^StringBuilder b s] (.append b "{\"x\":") (text b s) (.append b "}"))

(defn enc [^StringBuilder b depth v]
  (cond
    (nil? v) (.append b "null")
    (> depth 8) (other b "a value nested too deeply")
    (instance? Boolean v) (.append b (str v))
    (integer? v) (.append b (str v))
    (ratio? v) (doto b (.append "{\"q\":[") (.append (str (numerator v))) (.append ",") (.append (str (denominator v))) (.append "]}"))
    (decimal? v) (enc b depth (rationalize v))
    (float? v) (doto b (.append "{\"d\":\"") (.append (str (Double/doubleToLongBits (double v)))) (.append "\"}"))
    (string? v) (if (> (count v) 20000) (other b "a string of more than 20000 characters") (text b v))
    (char? v) (text b (str v))
    (or (sequential? v) (instance? java.util.List v) (.isArray (class v)))
    (let [xs (doall (take 10001 v))]
      (if (> (count xs) 10000)
        (other b "a sequence of more than 10000 elements")
        (do (.append b "[")
            (loop [xs (seq xs) first? true]
              (when xs
                (when-not first? (.append b ","))
                (enc b (inc depth) (first xs))
                (recur (next xs) false)))
            (.append b "]"))))
    :else (other b (cond (keyword? v) (str "the keyword " v) (map? v) "a map" (set? v) "a set"
                         :else (str "a value of type " (.getName (class v)))))))

(defn enc-str [v] (let [b (StringBuilder.)] (enc b 0 v) (str b)))
(defn emit [& parts] (.write log (str (apply str parts) "\n")) (.flush log))

;; ---- the file, loaded as it is
(def space (symbol (:space meta-data)))
(def source (:source meta-data))
(def quiet (proxy [java.io.Writer] [] (write ([_]) ([_ _ _])) (flush []) (close [])))
(create-ns 'user)
(binding [*ns* (the-ns 'user)] (clojure.core/refer-clojure))
(try
  (binding [*ns* (the-ns 'user) *read-eval* false *out* quiet *err* quiet *warn-on-reflection* false *command-line-args* nil]
    (clojure.lang.Compiler/load (java.io.StringReader. source) "unit.clj" "unit.clj"))
  (catch Throwable e
    (stop (str "the file could not be loaded: " (.getMessage e) (when-let [c (.getCause e)] (str ": " (.getMessage c)))))))
(def target (some-> (find-ns space) (ns-resolve (symbol (:name meta-data)))))
(when-not (and (var? target) (fn? @target) (= [(:params meta-data)] (map #(mapv str %) (:arglists (meta target)))))
  (stop "the definition found when the file is loaded does not have the parameters that were read"))

;; ---- the conditions of the file, to tell a false :post from a false :pre or assert
(defn same-names [s] (.replaceAll (str s) "\\d+(__\\d+)?(__auto__)?#" "#"))
(def conditions
  (binding [*ns* (find-ns space) *read-eval* false]
    (let [r (java.io.PushbackReader. (java.io.StringReader. source))
          nodes (mapcat #(tree-seq coll? seq %) (take-while #(not= ::end %) (repeatedly #(read {:eof ::end} r))))
          maps (filter map? nodes)
          shown (fn [xs] (set (map #(same-names (str "Assert failed: " (pr-str %))) xs)))
          forms #(let [v (get % %2)] (if (vector? v) v []))]
      {:post (shown (mapcat #(forms % :post) maps))
       :pre (shown (concat (mapcat #(forms % :pre) maps)
                           (keep #(when (and (seq? %) (= 'assert (first %))) (second %)) nodes)))})))

(def own-prefix (namespace-munge space))
(defn own-frame? [^StackTraceElement f]
  (let [c (.getClassName f)]
    (or (.startsWith c (str own-prefix "$")) (.startsWith c (str own-prefix ".")))))
(defn reflective? [^StackTraceElement f]
  (let [c (.getClassName f)] (or (.startsWith c "jdk.internal.reflect.") (.startsWith c "java.lang.reflect."))))
(defn own?
  "made by the file's own code: where the exception was created is the first frame, behind the frames
  of a constructor called by reflection"
  [^Throwable e]
  (let [frames (seq (.getStackTrace e))
        made (drop-while reflective? frames)
        made (if (and (seq made) (< (count made) (count frames)))
               (drop-while #(= "clojure.lang.Reflector" (.getClassName ^StackTraceElement %)) made)
               made)]
    (boolean (and (seq made) (own-frame? (first made))))))

(defn ending [^Throwable e]
  (cond
    (instance? OutOfMemoryError e) "stop"
    (or (instance? ArithmeticException e) (instance? IndexOutOfBoundsException e) (instance? ClassCastException e)
        (instance? NullPointerException e) (instance? clojure.lang.ArityException e) (instance? StackOverflowError e)
        (instance? NegativeArraySizeException e) (instance? ArrayStoreException e)) "err"
    (instance? AssertionError e) (let [m (same-names (.getMessage e))]
                                   (if (and ((:post conditions) m) (not ((:pre conditions) m))) "err" "declined"))
    (instance? clojure.lang.ExceptionInfo e) "declined"
    (and (instance? IllegalArgumentException e) (.startsWith (str (.getMessage e)) "No matching clause")) "err"
    (own? e) "declined"
    (instance? Error e) "stop"
    :else "err"))

(defn describe [^Throwable e]
  (let [s (str "raises " (.getName (class e)) (when-let [m (.getMessage e)] (str ": " (first (.split ^String m "\n")))))]
    (enc-str (subs s 0 (min 250 (count s))))))

(def convert (mapv #(case % "^longs" (fn [v] (long-array v)) "^doubles" (fn [v] (double-array v)) identity) (:types meta-data)))

(loop [cases (seq (:cases meta-data)) ran 0]
  (when (and cases (< ran (long (:wanted meta-data))))
    (let [[i values] (first cases)]
      (if (and only (not= only i))
        (recur (next cases) ran)
        (let [args (mapv #(%1 %2) convert values)
              _ (emit "{\"i\":" i ",\"in\":" (enc-str args) "}")
              row (try
                    (binding [*out* quiet *err* quiet]
                      (let [r (enc-str (apply @target args))]
                        (str "{\"i\":" i ",\"st\":\"ok\",\"r\":" r ",\"out\":" (enc-str args) "}")))
                    (catch Throwable e
                      (str "{\"i\":" i ",\"st\":\"" (ending e) "\",\"msg\":" (describe e) "}")))]
          (emit row)
          (recur (next cases) (if (.contains ^String row "\"st\":\"ok\"") (inc ran) ran)))))))
(.close log)
(System/exit 0)
"""


def jars():
    """[clojure, spec.alpha, core.specs.alpha] of one folder, or None."""
    home = os.path.expanduser("~")
    for base in filter(None, [os.environ.get("ANYPROOF_TOOLS"), os.path.join(home, ".anyproof", "tools")]):
        found = []
        for name in ("clojure", "spec.alpha", "core.specs.alpha"):
            hits = [h for h in glob.glob(os.path.join(glob.escape(os.path.join(base, "clojure")), name + "-*.jar"))
                    if re.match(re.escape(name) + r"-\d+(?:\.\d+)*\.jar$", os.path.basename(h))]
            found += sorted(hits, key=lambda h: [int(x) for x in re.findall(r"\d+", os.path.basename(h))])[-1:]
        if len(found) == 3:
            return found
    return None


def run(path, java, *classpath):
    """Runs the program written by `harness`, judges the calls, prints the JSON line."""
    work = os.path.dirname(os.path.realpath(path))
    with open(path, encoding="utf-8") as fh:
        meta = json.load(fh)
    for name in ("harness.clj", "meta.edn"):
        with open(os.path.join(work, name), "w", encoding="utf-8") as fh:
            fh.write(PROGRAM if name == "harness.clj" else meta["edn"])

    def execute(only):
        log = os.path.join(work, "log.txt" if only is None else "log1.txt")
        try:
            r = procs.call([java, "-XX:+UseSerialGC", "-XX:TieredStopAtLevel=1", "-Xshare:auto", "-XX:-UsePerfData", "-Xmx1g",
                                "-XX:-OmitStackTraceInFastThrow", "-Djava.awt.headless=true", "-cp", os.pathsep.join(classpath),
                                "clojure.main", "harness.clj", "meta.edn", log] + ([] if only is None else [str(only)]),
                               stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=40, cwd=work, stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired:
            return None, "the calls did not finish in 40 seconds (a call may not end)"
        if r.returncode != 0:
            said = [x for x in r.stderr.decode("utf-8", "replace").split("\n") if x.strip()]
            told = [x[len("not tested:"):] for x in said if x.startswith("not tested:")]
            return None, told[-1] if told else "the test program ended abnormally (exit status %d): %s" % (
                r.returncode, " ".join(said[:3])[:200])
        return read_rows(log), None
    return settle(meta, execute)


def edn(v):
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, (list, tuple)):
        return "[%s]" % " ".join(edn(x) for x in v)
    return json.dumps(v) if isinstance(v, str) else repr(v)


class Clojure(Language):
    name = "clojure"
    suffixes = (".clj",)
    file = "unit.json"
    int_range = LONG
    refuse = ()         # `outside` reads the forms: a word in a comment or a string is not a use

    @property
    def needs(self):
        return ("java",) if jars() else ("java", "clojure.jar")

    # --- reading the source ------------------------------------------------------------
    def functions(self, text):
        out, rows = [], text.split("\n")
        for f in read_all(text):
            head = f.head()
            if head not in ("defn", "defn-", "defmacro", "defmulti", "def") or len(f.items) < 2 or f.items[1].kind != "sym":
                continue
            name, rest, why, params = f.items[1].text, f.items[2:], None, []
            line = text.count("\n", 0, f.at) + 1
            if head == "def":
                if not (rest and rest[-1].head() in ("fn", "fn*", "partial", "comp", "memoize")):
                    continue                    # a value
                why = "this (a function made with def: only defn is tested)"
            elif head in ("defmacro", "defmulti"):
                why = "this (%s: only defn is tested)" % head
            else:
                while rest and (rest[0].kind == "atom" and rest[0].text[0] == '"' or rest[0].kind == "{"):
                    rest = rest[1:]
                lists = [x for x in rest if x.kind == "(" and x.items and x.items[0].kind == "["]
                if rest and rest[0].kind == "[":
                    params = self.parameters(rest[0], rows, line)
                elif len(lists) == 1 and lists[0] is rest[0]:
                    params = self.parameters(lists[0].items[0], rows, line)
                else:
                    why = "this (a function with several parameter lists)"
            names = [plain(p) for p, t in params if t]
            if len(set(names)) != len(names) or any("-" in p and set(p.split("-")) <= set(names) for p, _ in params):
                why = why or "this (parameter names that a clause cannot tell apart)"
            out.append({"name": name, "line": line, "params": ([(why, None)] if why else []) + params, "ret": None})
        names = [f["name"] for f in out]
        for f in out:
            if names.count(f["name"]) > 1:
                f["params"] = [("this (a name defined twice in the file)", None)] + f["params"]
        return out

    def parameters(self, vector, rows, line):
        """[(name, type)]: the type is that of the `;; @param` line, or the hint with its `^`."""
        said, i = {}, line - 2
        while i >= 0 and re.match(r"^\s*;", rows[i]):
            m = re.match(r"^\s*;+\s*@param\s+(\S+)\s+(\S+)", rows[i])
            if m:
                said[m.group(1)] = m.group(2) if m.group(1) not in said else "?"
            i -= 1
        out = []
        for p in vector.items:
            if p.kind != "sym":
                out.append(("a parameter (destructuring)", None))
                continue
            if p.text == "&":
                return out + [("& (variadic arguments)", None)]
            hint = next(("^" + m.text for m in p.meta if m.kind in ("sym", "atom")), None)
            told = said.get(p.text)
            if told is None and hint is None:
                out.append(("%s (declare its type with `;; @param %s integer` or a hint such as ^long)" % (p.text, p.text), None))
            elif told and hint and self.kind(told) != self.kind(hint):
                out.append(("%s (its @param line and its hint do not agree)" % p.text, None))
            else:       # the hint decides how the value is built: an array for ^longs
                out.append((p.text, None if p.text == "result" else hint or told))
        return out

    def kind(self, t):
        if t in TYPES:
            return TYPES[t]
        if t.endswith("[]") and not t.startswith("^"):
            inner = self.kind(t[:-2])
            return "list:" + inner if inner else None
        return None

    # --- clauses: checked here, evaluated by `settle` ------------------------------------
    def expr(self, n, params, bound=(), old=False):
        check(n, [plain(p) for p in params], tuple(bound))
        return ast.unparse(n)

    # --- the harness -------------------------------------------------------------------
    def harness(self, source, fn, cases, kinds, requires, ensures):
        forms = read_all(source)
        found = outside(forms)
        if found:
            raise Unreadable("not run on generated inputs: the file uses %s" % found)
        spaces = [i for i, f in enumerate(forms) if f.head() == "ns"]
        if spaces not in ([], [0]):
            raise Unreadable("the ns form is not the first form of the file")
        space = forms[0].items[1].text if spaces else "user"
        # loaded into one of these, the file's definitions would replace those of the harness or of the language
        if not re.fullmatch(r"[A-Za-z][\w.*+!?<>=-]*", space) or space.split(".")[0] in ("ap", "clojure", "cljs", "java", "javax"):
            raise Unreadable("the namespace %s is one that the test program or the language uses" % space)
        params = [p for p, _ in fn["params"]]
        kept = admitted([plain(p) for p in params], cases, kinds, [LONG] * len(params), requires)
        text = "{:space %s :name %s :params %s :types %s :wanted %d\n:source %s\n:cases [\n%s\n]}\n" % (
            edn(space), edn(fn["name"]), edn(params), edn([t for _, t in fn["params"]]), WANTED, edn(source),
            "\n".join("[%d %s]" % (i, edn(c)) for i, c in kept.items()))
        return json.dumps({"params": [plain(p) for p in params], "ensures": list(ensures), "edn": text,
                           "cases": {str(i): as_json(c) for i, c in kept.items()}})

    def command(self, path, work):
        from ..backends import find_tool
        return [(step("clojure", path, find_tool("java") or "java", *(jars() or [])), 100)]

    def environment(self, work):
        env = dict(os.environ)
        for name in ("JAVA_TOOL_OPTIONS", "JDK_JAVA_OPTIONS", "_JAVA_OPTIONS", "CLASSPATH"):
            env.pop(name, None)
        return env


LANGUAGE = Clojure()
