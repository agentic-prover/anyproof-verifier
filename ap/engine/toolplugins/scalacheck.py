"""ScalaCheck: property-based testing of a Scala function against its written contract.

The test program is the one of the Scala language plug-in (ap/engine/langplugins/scala.py) with an empty
table of cases: the user's file unchanged, and the object `ApH`, whose `apOne` checks `requires` on an
input, calls the real function, judges what it threw and evaluates every `ensures` clause with integers as
BigInt. Two counters are added to it. A second file, ApCheck.scala, holds the ScalaCheck property: the
generators for the parameter types, `Prop.forAll` over `apOne`, and the counters written to a file. So a
clause, an exception and a refused file mean here what they mean to the plug-in; in particular
UnsupportedOperationException is a failure and IllegalArgumentException (`require`) is the function
declining the input, whoever threw them.

What is counted as tested, and how a failure is run again before it is reported, is written in jqwik.py.
"""
import os
import re
import tempfile

from .. import backends, langtest
from ..langplugins import scala as plug
from . import jqwik as shared

CHECK = r"""%(package)s
import org.scalacheck.{Arbitrary, Gen, Prop, Test}
import org.scalacheck.rng.Seed

object ApCheck {
  type ApIn = %(plain)s
  val ints: Vector[Long] = Vector(%(ints)s)
  val words: Vector[String] = Vector(%(words)s)
  val clauses: Int = ApH.apHeld.length
  val held: Array[Long] = new Array[Long](clauses)
  val seen: scala.collection.mutable.HashSet[String] = scala.collection.mutable.HashSet.empty
  var tried, unmet, declined, partial, full, flaky: Long = 0L
  var late: Boolean = false
  var first, failed: String = null
  var told: String = null
  var end: Long = 0L
  @volatile var calledAt: Long = 0L
  @volatile var running: String = ""

  def json(v: Any): String = v match {
    case d: Double => "{\"d\": \"" + java.lang.Double.doubleToRawLongBits(d) + "\"}"
    case s: String =>
      val b = new java.lang.StringBuilder("\"")
      s.foreach(c => if (c >= ' ' && c <= '~' && c != '"' && c != '\\') b.append(c) else b.append(String.format("\\u%%04x", Integer.valueOf(c.toInt))))
      b.append('"').toString
    case l: List[?] => l.map(json).mkString("[", ", ", "]")
    case x => String.valueOf(x)
  }

  // one call of the plug-in's `apOne`: 0 requires unmet, 1 returned and no clause failed, 2 declined, 3 failed
  def once(in: ApIn): Int = {
    ApH.apRan = 0; ApH.apFail = null; ApH.apMet = 0; ApH.apBack = 0
    java.util.Arrays.fill(ApH.apHeld, 0)
    ApH.apOne(0%(typed)s)
    if (ApH.apFail != null) 3 else if (ApH.apMet == 0) 0 else if (ApH.apBack == 0) 2 else 1
  }
  def clause(row: String): String = row.substring(0, row.indexOf("\"outcome\""))

  def step(in: ApIn): Int = {
    val key = json(List(%(listed)s))
    running = key
    calledAt = System.nanoTime()
    tried += 1
    var r = once(in)
    if (r == 3) {                       // a failure is one only if it happens again on a fresh copy
      val was = ApH.apFail
      if (once(in) != 3 || clause(ApH.apFail) != clause(was)) { flaky += 1; r = -1 }
      else { if (first == null) first = key; failed = key; told = was }
    } else if (r == 0) unmet += 1
    else if (r == 2) declined += 1
    else {
      var n = 0
      for (j <- 0 until clauses) { held(j) += ApH.apHeld(j); n += ApH.apHeld(j) }
      if (seen.add(key)) { if (ApH.apRan == 1 && n == clauses) full += 1 else partial += 1 }
    }
    calledAt = 0L
    r
  }

  def write(file: String, error: String, hung: String): Unit = synchronized {
    val b = new java.lang.StringBuilder("{")
    b.append("\"tried\": " + tried + ", \"unmet\": " + unmet + ", \"declined\": " + declined + ", \"partial\": " + partial
      + ", \"full\": " + full + ", \"flaky\": " + flaky + ", \"late\": " + late + ", \"held\": " + held.mkString("[", ", ", "]"))
    if (error != null) b.append(", \"error\": " + json(error.take(400)))
    if (hung != null) b.append(", \"hung\": " + json(hung))
    if (failed != null) b.append(", \"failure\": {\"inputs\": " + failed + ", \"first\": " + first + ", \"told\": " + told + "}")
    java.nio.file.Files.writeString(java.nio.file.Path.of(file), b.append("}\n"))
  }

  def ints(wide: Boolean): Gen[Long] = {
    val near = if (wide) ints else ints.filter(v => v == v.toInt)
    Gen.frequency(4 -> Gen.choose(-10L, 10L), 4 -> (if (wide) Arbitrary.arbitrary[Long] else Arbitrary.arbitrary[Int].map(_.toLong)),
      2 -> Gen.oneOf(near))
  }
  val anInt: Gen[Int] = ints(false).map(_.toInt)
  val aLong: Gen[Long] = ints(true)
  val aBoolean: Gen[Boolean] = Gen.oneOf(true, false)
  val aDouble: Gen[Double] = Gen.oneOf(Gen.choose(-1000, 1000).map(_ / 8.0), Arbitrary.arbitrary[Double].map(d => if (d.isNaN || d.isInfinite) 0.0 else d))
  val aString: Gen[String] = Gen.frequency(
    4 -> Gen.choose(0, 6).flatMap(n => Gen.listOfN(n, Gen.oneOf("ab0 9A-z.".toList)).map(_.mkString)),
    3 -> Arbitrary.arbitrary[String].map(_.take(12)), 1 -> Gen.oneOf(words))
  def lists[T](of: Gen[T]): Gen[List[T]] = Gen.choose(0, 12).flatMap(n => Gen.listOfN(n, of))
  def ordered[T](of: Gen[T])(using o: Ordering[T]): Gen[List[T]] = Gen.frequency(3 -> lists(of), 1 -> lists(of).map(_.sorted))
  given Ordering[Double] = Ordering.Double.TotalOrdering

  def main(args: Array[String]): Unit = {
    val file = args(0)
    val quiet = new java.io.PrintStream(java.io.OutputStream.nullOutputStream())
    java.lang.System.setOut(quiet)
    val watch = new Thread(() => while (true) {
      Thread.sleep(200)
      val at = calledAt
      if (at != 0L && System.nanoTime() - at > %(each)dL * 1000000000L) { write(file, null, running); Runtime.getRuntime.halt(5) }
    })
    watch.setDaemon(true)
    watch.start()
    end = System.nanoTime() + %(seconds)dL * 1000000000L
    var error: String = null
    Console.withOut(quiet) {
      try {
        val inputs: Gen[ApIn] = %(gens)s
        val contract = Prop.forAll(inputs) { (in: ApIn) =>
          if (failed == null && full >= %(wanted)d) Prop.proved
          else if (System.nanoTime() > end) { if (failed == null) late = true; Prop.undecided }
          else step(in) match {
            case 1 => Prop.passed
            case 3 => end = scala.math.min(end, System.nanoTime() + %(shrink)dL * 1000000000L); Prop.falsified
            case _ => Prop.undecided
          }
        }
        val got = Test.check(Test.Parameters.default.withMinSuccessfulTests(5 * %(wanted)d).withMaxDiscardRatio(6)
          .withInitialSeed(Seed(%(seed)dL)).withWorkers(1), contract)
        got.status match {
          case Test.Passed | Test.Proved(_) | Test.Exhausted => if (failed != null) error = "a call failed and ScalaCheck reports " + got.status
          case Test.Failed(_, _) => if (failed == null) error = "ScalaCheck reports a failure and no call failed"
          case s => error = "ScalaCheck reports " + s
        }
      } catch { case t: Throwable => error = String.valueOf(t) }
    }
    write(file, error, null)
    Runtime.getRuntime.halt(0)
  }
}
"""
# text of the plug-in's harness, and what stands there in this one
MARKS = (("  var apRan: Int = 0\n", "  var apRan: Int = 0\n  var apMet: Int = 0\n  var apBack: Int = 0\n"),
         ("    if (apPre) {\n", "    if (apPre) {\n      apMet += 1\n"),
         ("      if (apGot.nonEmpty) {\n", "      if (apGot.nonEmpty) {\n        apBack += 1\n"))
PLAIN = {"Int": ("Int", "anInt"), "Long": ("Long", "aLong"), "Boolean": ("Boolean", "aBoolean"),
         "Double": ("Double", "aDouble"), "String": ("String", "aString")}


def plain(tree):
    """The immutable type an input of the declared type is generated as."""
    return PLAIN[tree][0] if isinstance(tree, str) else "List[%s]" % plain(tree[1])


def generator(tree):
    if isinstance(tree, str):
        return PLAIN[tree][1]
    return "%s(%s)" % ("ordered" if isinstance(tree[1], str) and tree[1] != "Boolean" else "lists", generator(tree[1]))


def typed(x, tree, depth=0):
    """A new value of exactly the declared type from the plain one."""
    if isinstance(tree, str):
        return x
    e = "e%d" % depth
    inner = x if isinstance(tree[1], str) else "%s.map(%s => %s)" % (x, e, typed(e, tree[1], depth + 1))
    return inner if tree[0] in ("List", "Seq") else "%s.to%s" % (inner, tree[0])


def jars():
    places = [os.environ.get("ANYPROOF_SCALACHECK")]
    for base in (os.environ.get("ANYPROOF_TOOLS"), os.path.join(os.path.expanduser("~"), ".anyproof", "tools")):
        places.append(base and os.path.join(base, "scalacheck", "lib"))
    for d in filter(None, places):
        names = sorted(n for n in os.listdir(d) if n.endswith(".jar")) if os.path.isdir(d) else []
        if any(n.startswith("scalacheck_3-") for n in names) and any(n.startswith("test-interface-") for n in names):
            return [os.path.join(d, n) for n in names]
    return None


class ScalaCheck(backends.Backend):
    name, langs, method, adapter = "scalacheck", ("scala",), backends.TESTING, True
    executes_code = True
    trust = ("generated inputs only: ScalaCheck generators for the declared parameter types (finite doubles, strings of at "
             "most 12 characters, sequences of at most 12 elements) and constants written in the file, the requires clauses "
             "used as a filter, the clauses evaluated with exact integers on what the real function did; a passing run "
             "says nothing about other inputs")
    install = ("the jars org.scalacheck:scalacheck_3 and org.scala-sbt:test-interface from Maven Central in "
               "$ANYPROOF_TOOLS/scalacheck/lib")
    EXAMPLES, SECONDS, EACH, SHRINK_SECONDS, SEED = 1000, 20, 10, 5, 20261227

    def detect(self):
        found = jars()
        if not found or not backends.find_tool("java") or not backends.find_tool("scalac") or not plug.LANGUAGE.library():
            return None
        return "ScalaCheck " + next(re.search(r"scalacheck_3-(.+)\.jar$", j).group(1) for j in found if "scalacheck_3-" in j)

    def check(self, text, lang, func, spec, options):
        found = jars()
        if lang != "scala" or not found:
            return None
        st = shared.stated(plug.LANGUAGE, text, func, spec)
        if st is None:
            return None
        trees = [plug.parse_type(t) for _, t in st.fn["params"]]
        # the input is one value: pairs nested to the right, which ScalaCheck shrinks part by part
        wrap = lambda xs, pair: xs[0] if len(xs) == 1 else pair % (xs[0], wrap(xs[1:], pair))
        reach = ["in" + "._2" * i + ("._1" if i < len(trees) - 1 else "") for i in range(len(trees))]
        wanted, seconds = int(options.get("examples", self.EXAMPLES)), int(options.get("seconds", self.SECONDS))
        with tempfile.TemporaryDirectory() as work:
            work = os.path.realpath(work)
            try:
                unit = st.lang.harness(text, st.fn, [], st.kinds, st.requires, st.ensures)
            except langtest.Unreadable:
                return None
            for old, new in MARKS:
                if unit[len(text):].count(old) != 1:
                    return shared.open_("the test program of the Scala plug-in does not have the form the ScalaCheck adapter was written for")
                unit = text + unit[len(text):].replace(old, new)
            path = os.path.join(work, st.lang.file)
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(unit)
            (compile_, limit), (start, _) = st.lang.command(path, work)
            prefix = start[-1][:-len("ApMain")] if start[-1].endswith("ApMain") else ""
            with open(os.path.join(work, "ApCheck.scala"), "w", encoding="utf-8") as fh:
                fh.write(CHECK % {
                    "package": "package %s\n" % prefix[:-1] if prefix else "", "plain": wrap([plain(t) for t in trees], "(%s, %s)"),
                    "gens": wrap([generator(t) for t in trees], "Gen.zip(%s, %s)"),
                    "typed": "".join(", " + typed(r, t) for r, t in zip(reach, trees)), "listed": ", ".join(reach),
                    "ints": ", ".join("%dL" % v for v in shared.constants(text, -2 ** 63, 2 ** 63 - 1)),
                    "words": ", ".join(plug.string_literal(w) for w in shared.words(text)), "each": self.EACH,
                    "seconds": seconds, "shrink": self.SHRINK_SECONDS, "wanted": wanted, "seed": self.SEED})
            env = st.lang.environment(work)
            r, why = shared.run(compile_[:1] + ["-classpath", os.pathsep.join(found)] + compile_[1:]
                                + [os.path.join(work, "ApCheck.scala")], limit, work, env)
            if r is None or r.returncode != 0:
                return shared.open_("the ScalaCheck test program could not be compiled: %s" % (why or shared.last_words(r)))
            at = start.index("-cp")
            r, why = shared.run(start[:at] + ["-Xmx1g", "-cp", os.pathsep.join([start[at + 1]] + found), prefix + "ApCheck",
                                              os.path.join(work, "result.json")], seconds + 60, work, env)
            got = shared.read(work)
        if r is None:
            return shared.open_("the ScalaCheck run %s" % why)
        if got is None:
            return shared.open_("the ScalaCheck run ended without a result (exit status %d): %s" % (r.returncode, shared.last_words(r)))
        if got.get("hung"):
            return shared.hung("ScalaCheck", got, self.EACH)
        if got.get("error") or r.returncode != 0:
            return shared.open_("the ScalaCheck run did not complete: %s" % (got.get("error") or "exit status %d" % r.returncode))
        f = got.get("failure")
        if f:
            return shared.reproduced("ScalaCheck", st, text, func, spec, shared.candidates(f), f["told"]["outcome"])
        return shared.verdict("ScalaCheck", st, spec, got, wanted, seconds,
                              "Doubles were finite, strings at most 12 characters, sequences at most 12 elements")


BACKEND = ScalaCheck()
