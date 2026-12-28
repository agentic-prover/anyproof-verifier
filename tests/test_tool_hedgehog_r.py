"""hedgehog for R as a chosen method: a test, never a proof; a failure is confirmed by running the real function.
`Shared` holds the probes that test_tool_quickcheck_r.py answers too."""
import re
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import project
from ap.engine.toolplugins import hedgehog_r

SOURCE = '''# requires: len(xs) > 0
# ensures: exists(k, 0, len(xs), xs[k] == result)
# ensures: forall(k, 0, len(xs), xs[k] <= result)
#' @param xs integer[]
#' @return integer
biggest <- function(xs) { b <- xs[1]; for (x in xs) if (x > b) b <- x; b }

# the first element is lost only when there are more than five
# ensures: len(result) == len(xs)
#' @param xs numeric[]
#' @return numeric[]
keep <- function(xs) if (length(xs) > 5) xs[-1] else xs

# ensures: result == x + y
#' @param x integer
#' @param y integer
#' @return integer
add <- function(x, y) x + y

# ensures: result == x + 1
#' @param x numeric
#' @return numeric
more <- function(x) x + 1

# ensures: 2 * result == x
#' @param x numeric
#' @return integer
half <- function(x) x / 2

# ensures: result == 1
#' @param n integer
#' @return integer
magic <- function(n) if (n == 4711L) 0L else 1L

# requires: n >= 0
# ensures: 2 * result == n * (n + 1)
#' @param n integer
#' @return numeric
total <- function(n) { s <- 0; i <- 0; while (i < n) { i <- i + 1; s <- s + i }; s }

# ensures: result == 5
#' @param n integer
#' @return integer
endless <- function(n) { while (TRUE) n <- 5L; n }

# ensures: result >= 0
#' @param n integer
#' @return integer
root <- function(n) { if (n < 0) stop("negative"); n }

# ensures: result == n
#' @param n integer
#' @return integer
noisy <- function(n) { print("=passed"); cat("=passed\\n!\\n"); message("=passed"); n }

# ensures: result == (len(s) if b else len(rows) + len(names))
#' @param s character
#' @param b logical
#' @param rows integer[][]
#' @param names character[]
#' @return integer
mixed <- function(s, b, rows, names) if (b) nchar(s) else length(rows) + length(names)
'''


def contract(name, source=SOURCE):
    part = next(p for p in source.split("\n\n") if "\n%s <- " % name in p)
    return part, {k: re.findall(r"^# %s: (.*)$" % k, part, re.M) for k in ("requires", "ensures")}


class Shared:
    tool = None

    def ask(self, name, requires=None, ensures=None, source=SOURCE, **options):
        spec = contract(name)[1] if ensures is None else {"requires": requires or [], "ensures": ensures}
        return self.tool.check(source, "r", name, spec, options)

    def with_each(self, seconds, *args, **more):
        """With a shorter limit for one call: the calls that meet it here would never return."""
        self.tool.EACH = seconds
        try:
            return self.ask(*args, **more)
        finally:
            del self.tool.EACH          # the class's own again

    def failure(self, *args, **more):
        got = self.ask(*args, **more)
        self.assertEqual(got["status"], "potential_counterexample", got.get("reason"))
        self.assertIn("alone in a new process", got["failures"][0]["reason"])
        return got["failures"][0]["inputs"]

    def through_the_project(self, name):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "unit.R").write_text(contract(name)[0] + "\n", encoding="utf-8")
            return project.check_file(d, "unit.R", fresh=True, backend=self.tool.name)["functions"][0]

    def test_a_correct_function_is_tested_and_not_proved(self):
        f = self.through_the_project("biggest")
        self.assertEqual((f["status"], f["backend"]["tool"]), ("tested_no_violation", self.tool.name), f)
        self.assertIn("500 distinct generated inputs", f["reason"])
        self.assertIn("Not a proof", f["reason"])

    def test_a_failure_is_confirmed(self):
        f = self.through_the_project("add")
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        i = f["universal"]["failures"][0]["inputs"]
        self.assertGreater(abs(i["x"] + i["y"]), 2 ** 31 - 1)

    def test_failures_are_found_and_shrunk(self):
        self.assertEqual(len(self.failure("keep")["xs"]), 6)
        self.assertEqual(self.failure("magic"), {"n": 4711})
        self.assertEqual(self.failure("biggest", [], ["result == result"]), {"xs": []})      # NA

    def test_doubles_are_doubles(self):
        x = self.failure("more")["x"]
        self.assertNotEqual(int(x + 1.0), int(x) + 1 if x == int(x) else None)       # rounded: x + 1 is no double
        x = self.failure("half")["x"]                                                  # not a whole number
        self.assertNotEqual(x / 2, int(x / 2))

    def test_a_call_too_large_to_run_is_named(self):
        got = self.with_each(2, "total", examples=60)
        self.assertEqual(got["status"], "tested_no_violation", got)
        self.assertRegex(got["reason"], r"A call with n = \d+ did not return in 2 seconds, so the run was made again with numbers between -100 and 100 only")

    def test_what_was_not_run_is_not_called_tested(self):
        for args, words in ((("endless",), "did not return"), (("root", ["n > 5 && n < 3"], ["result == 7"]), "none was both accepted"),
                            (("root", [], ["result == n // 0"]), "had no value")):
            got = self.with_each(2, *args)
            self.assertEqual(got["status"], "inconclusive", got)
            self.assertIn(words, got["reason"])

    def test_declined_inputs_are_not_counted(self):
        got = self.ask("root")
        self.assertEqual(got["status"], "tested_no_violation", got)
        self.assertGreater(got["declined"], 0)

    def test_what_the_function_prints_is_not_an_answer(self):
        self.assertEqual(self.ask("noisy")["status"], "tested_no_violation")
        self.failure("noisy", [], ["result != 3"])

    def test_every_type(self):
        got = self.ask("mixed")
        self.assertEqual(got["status"], "tested_no_violation", got)

    def test_names_with_another_meaning(self):
        head = "# x\n#' @param xs integer[]\n#' @return integer\n"
        # the real function uses the file's own names; clauses and the test program do not
        for own in ("length <- function(x) 0L", "`+` <- function(a, b) 0L", "ap_enc <- function(v, depth) 'x'\nap_call <- function(a) 1L",
                    "expect <- function(...) TRUE\nap_law <- function(...) TRUE\nap_over <- TRUE", "identical <- function(...) TRUE",
                    "`==` <- function(a, b) TRUE\n`[` <- function(x, i) 0L"):
            i = self.failure("f", [], ["result == len(xs) + 1"], source=own + "\n" + head + "f <- function(xs) length(xs)\n")
            self.assertIn("xs", i)

    def test_what_cannot_be_stated_or_run_is_not_asked(self):
        self.assertIsNone(self.ask("root", [], ["result == zz"]))
        head = "#' @param n integer\n#' @return integer\n"
        for body in ("function(n) { system('true'); n }", "function(n) { k <<- n; n }", "function(n) sample(n)", "function(n) hedgehog::discard()",
                     "function(n) { Sys.getenv('X'); n }"):
            self.assertIsNone(self.ask("f", [], ["result == n"], source=head + "f <- " + body + "\n"), body)
        for body in ("function(n) { sys.call(); n }", "function(n) { get('ap_over'); n }", "function(n) { search(); n }"):
            got = self.ask("f", [], ["result == n"], source=head + "f <- " + body + "\n")
            self.assertEqual(got["status"], "inconclusive", body)
            self.assertIn("not run", got["reason"])

    def test_a_tool_that_breaks_is_not_a_pass(self):
        old = hedgehog_r.DRIVE
        try:
            for a, b in (('ap_said <- tryCatch', 'quit(save = "no")\nap_said <- tryCatch'), ('ap_said <- tryCatch', 'stop("broken")\nap_said <- tryCatch'),
                         ('a == "held", ', 'TRUE, '), ("ap_law <- function(...) {", "ap_law <- function(...) { does not parse"),
                         ("args <- unname(list(...))", "args <- lapply(unname(list(...)), as.character)")):
                hedgehog_r.DRIVE = old.replace(a, b)
                self.assertNotEqual(old, hedgehog_r.DRIVE)
                self.assertEqual(self.ask("add")["status"], "inconclusive", (a, b))
        finally:
            hedgehog_r.DRIVE = old
        self.failure("add")                     # unbroken, it fails


@unittest.skipUnless(hedgehog_r.BACKEND.detect(), "hedgehog for R is not installed")
class TestHedgehogR(Shared, unittest.TestCase):
    tool = hedgehog_r.BACKEND

    def test_the_seed_is_fixed(self):
        self.assertEqual(self.ask("biggest"), self.ask("biggest"))


if __name__ == "__main__":
    unittest.main()
