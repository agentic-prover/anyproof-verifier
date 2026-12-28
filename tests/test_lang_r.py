"""R is tested against its contracts (there is no proof method for it), and says so."""
import unittest

R = r"""# requires: lo <= hi
# ensures: result >= lo && result <= hi
# ensures: (x >= lo && x <= hi) ==> result == x
#' @param x integer
#' @param lo integer
#' @param hi integer
#' @return integer
clamp <- function(x, lo, hi) {
  if (x < lo) return(lo)
  if (x > hi) return(hi)
  x
}

LIMIT <- 3L

# requires: len(xs) > 0
# ensures: forall(k, 0, len(xs), xs[k] <= result)
# ensures: exists(k, 0, len(xs), xs[k] == result)
#' @param xs integer[]
#' @return integer
max_of = function(xs) {
  m <- xs[1]
  for (x in xs) if (x > m) m <- x
  m
}

# requires: len(xs) > 0
# ensures: exists(k, 0, len(xs), xs[k] == result)
#' @param xs integer[]
#' @return integer
max_wrong <- function(xs) {
  m <- 0L
  for (x in xs) if (x > m) m <- x
  m
}

# ensures: result == a + b
#' @param a integer
#' @param b integer
#' @return integer
add <- function(a, b) a + b

# ensures: result == n * n * n * n
#' @param n integer
#' @return integer
fourth <- function(n) (as.numeric(n) * n) * (as.numeric(n) * n)

# requires: i >= 0
# ensures: result == xs[i]
#' @param xs integer[]
#' @param i integer
#' @return integer
past_end <- function(xs, i) xs[i + 1L]

# requires: i >= 0
# ensures: result == xs[i]
#' @param xs integer[]
#' @param i integer
#' @return integer
out_of_bounds <- function(xs, i) xs[[i + 1L]]

# ensures: result ==> len(xs) > 0
#' @param xs integer[]
#' @return logical
long_condition <- function(xs) {
  if (length(xs) == 0L) return(FALSE)
  if (xs > 0L) TRUE else FALSE
}

# requires: b != 0
# ensures: result * b <= a
#' @param a integer
#' @param b integer
#' @return integer
half <- function(a, b) a / b

# requires: b != 0
# ensures: result == a // b
# ensures: a == result * b + a % b
#' @param a integer
#' @param b integer
#' @return integer
floor_div <- function(a, b) a %/% b

# ensures: len(result) == len(xs)
# ensures: forall(k, 0, len(xs), result[k] == xs[len(xs) - 1 - k])
# ensures: old(xs) == xs
#' @param xs integer[]
#' @return integer[]
backwards <- function(xs) {
  n <- length(xs)
  ys <- xs
  for (i in seq_along(xs)) ys[i] <- xs[n - i + 1L]
  xs[1] <- 0L
  ys
}

# ensures: result == len(xs)
#' @param xs integer[][]
#' @return integer
count <- function(xs) length(xs)

# ensures: len(result) <= len(xs)
#' @param xs integer[]
#' @return integer[]
grown <- function(xs) {
  out <- c()
  for (x in xs) out <- c(out, x)
  out
}

# ensures: len(result) == len(s) + 1 && result[len(s)] == "!"
# ensures: flag ==> result != s
#' @param s character
#' @param flag logical
#' @return character
shout <- function(s, flag) paste0(s, "!")

# ensures: result == 2 * f
#' @param f numeric
#' @return numeric
twice <- function(f) { cat("f is", f, "\n"); f + f }

# ensures: result == f + 0.1
#' @param f numeric
#' @return numeric
rounds <- function(f) f + 0.1

# requires: n > 0
# ensures: result > 0 && result <= 3
#' @param n integer
#' @return integer
declines <- function(n) {
  sapply(n, function(v) if (v > LIMIT) stop("too large"))
  n
}

# ensures: result > 0
#' @param n integer
#' @return integer
always_declines <- function(n) stop("never")

# requires: n > 0
# ensures: result == n
#' @param n integer
#' @return integer
asserts <- function(n) { stopifnot(n <= 3L); n }

# ensures: result == 0
#' @param s character
#' @return integer
converts <- function(s) { n <- as.integer(s); 0L }

# ensures: result == result
#' @param s character
#' @return integer
lets_na_out <- function(s) as.integer(s)

# ensures: result == 0
#' @param s character
#' @return integer
converts_quietly <- function(s) { n <- suppressWarnings(as.integer(s)); 0L }

# requires: n >= 0
# ensures: result >= 1
#' @param n integer
#' @return integer
depth <- function(n) 1 + depth(n + 1)

# requires: n >= 0 && n <= 4000
# ensures: result == n
#' @param n integer
#' @return integer
deep <- function(n) {
  if (n == 0L) {
    0L
  } else {
    1L + deep(n - 1L)
  }
}

# ensures: result >= 0
#' @return integer
untyped <- function(n) 1L

# ensures: result >= 0
#' @param n integer
no_return <- function(n) 1L

# ensures: result >= 0
#' @param n integer
#' @return integer
variadic <- function(n, ...) 1L

# ensures: result >= 0
#' @param n integer
#' @return integer
defaulted <- function(n = c(1L, 2L)) 1L

# ensures: result == 0
#' @param n integer vector of counts
#' @return integer
prose <- function(n) 0L

# ensures: xs[len(xs)] == 0
#' @param xs integer[]
#' @return integer
no_value <- function(xs) 0L

# ensures: result == 0
#' @param n integer
#' @return integer
elsewhere <- function(n) helper_of_another_file(n)

# ensures: result == 0
#' @param n integer
#' @return integer
unset <- function(n) { if (n > 0L) m <- 0L; m }

# ensures: result == 0
#' @param n integer
#' @return integer
looks <- function(n) { search(); 0L }

# ensures: result == 0
#' @param n integer
#' @return integer
matrixed <- function(n) matrix(0L)
"""

OUTSIDE = """# ensures: result >= 0
#' @param n integer
#' @return integer
reads <- function(n) {
  x <- readLines("/etc/passwd")
  1L
}
"""

STATE = """calls <- 0
# ensures: result >= 0
#' @param n integer
#' @return integer
counts <- function(n) {
  calls <<- calls + 1
  calls
}
"""

STATEMENT = """x <- 1:3
print(x)
# ensures: result == n
#' @param n integer
#' @return integer
same <- function(n) n
"""


def run_file(text):
    from ap.engine import project
    report = project.traced_report(text, "r", project.source_specs(text, "r"), 4000)
    return {f["name"]: f for f in report["functions"]}


def installed():
    from ap.engine.backends import find_tool
    return bool(find_tool("Rscript"))


@unittest.skipUnless(installed(), "Rscript is not installed")
class RTested(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.got = run_file(R)

    def passed(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "tested_no_violation", f["reason"])
        self.assertIn("not a proof", f["reason"])
        self.assertEqual(f["universal"]["tested"]["unread"], [])

    def failed(self, name):
        f = self.got[name]
        self.assertEqual(f["status"], "counterexample_confirmed", f["reason"])
        return f["universal"]["failures"][0]

    def unsupported(self, name, why):
        f = self.got[name]
        self.assertEqual(f["status"], "unsupported", f["reason"])
        self.assertIn(why, f["reason"])

    def test_contracts_are_found_above_the_annotations(self):
        from ap.engine import api, project
        self.assertEqual(project.source_specs(R, "r")["clamp"], {"requires": ["lo <= hi"], "ensures": [
            "result >= lo && result <= hi", "(x >= lo && x <= hi) ==> result == x"]})
        self.assertEqual(self.got["clamp"]["line"], 8)
        self.assertEqual(api.LANGS.get(".r"), "r")

    def test_correct_functions(self):
        for name in ("clamp", "max_of", "floor_div", "backwards", "count", "shout", "twice", "converts_quietly"):
            with self.subTest(name):
                self.passed(name)
        self.assertGreater(self.got["clamp"]["universal"]["tested"]["ran"], 50)

    def test_wrong_function_is_caught_with_a_real_input(self):
        fail = self.failed("max_wrong")
        xs = fail["inputs"]["xs"]
        self.assertTrue(len(xs) > 0 and all(x < 0 for x in xs))
        self.assertTrue(fail["outcome"].startswith("returns 0"))
        self.assertIn("xs[k+1]", fail["outcome"])
        self.assertIn("exists", fail["clause"])

    def test_integer_overflow_is_a_failure(self):
        from ap.engine import langtest, project
        lang, spec = langtest.LANGUAGES["r"], project.source_specs(R, "r")["add"]
        got = langtest.test(lang, R, "add", spec, given=[[2 ** 31 - 2, 1], [2 ** 31 - 1, 1]])
        self.assertEqual(got["failure"]["inputs"], {"a": 2 ** 31 - 1, "b": 1})
        self.assertIn("returns NA", got["failure"]["outcome"])
        self.assertIn("NAs produced by integer overflow", got["failure"]["outcome"])
        self.assertIsNone(langtest.test(lang, R, "add", spec, given=[[2 ** 31 - 2, 1]])["failure"])

    def test_precision_lost_in_doubles_is_a_contract_violation(self):
        from ap.engine import langtest, project
        lang, spec = langtest.LANGUAGES["r"], project.source_specs(R, "r")["fourth"]
        n = 2 ** 14 + 1                                     # n^4 needs 57 bits
        got = langtest.test(lang, R, "fourth", spec, given=[[n]])
        self.assertNotEqual(int(float(n ** 4)), n ** 4)
        self.assertEqual(got["failure"]["clause"], "result == n * n * n * n")
        n = self.failed("fourth")["inputs"]["n"]            # and generated inputs find it
        self.assertGreater(abs(n) ** 4, 2 ** 53)

    def test_decimal_fractions_are_compared_exactly(self):
        self.assertEqual(self.failed("rounds")["clause"], "result == f + 0.1")

    def test_reading_past_the_end(self):
        for name, text in (("past_end", "returns NA"), ("out_of_bounds", "subscript out of bounds")):
            fail = self.failed(name)
            self.assertGreaterEqual(fail["inputs"]["i"], len(fail["inputs"]["xs"]))
            self.assertIn(text, fail["outcome"])
            self.assertIsNone(fail["clause"])

    def test_a_condition_of_length_above_one(self):
        fail = self.failed("long_condition")
        self.assertGreater(len(fail["inputs"]["xs"]), 1)
        self.assertIn("length > 1", fail["outcome"])

    def test_results_of_another_kind(self):
        fail = self.failed("half")
        self.assertNotEqual(fail["inputs"]["a"] % fail["inputs"]["b"], 0)
        self.assertIn("not whole", fail["outcome"])
        self.passed("grown")            # c() is NULL: R's empty vector

    def test_stop_is_declining_and_library_errors_are_not(self):
        self.passed("declines")                             # stop() in a closure called by sapply
        self.unsupported("always_declines", "on every input")
        fail = self.failed("asserts")
        self.assertGreater(fail["inputs"]["n"], 3)

    def test_warnings_about_new_na_values(self):
        self.passed("converts")         # the NA never reaches the result
        self.assertIn("NAs introduced by coercion", self.failed("lets_na_out")["outcome"])

    def test_infinite_recursion(self):
        self.assertRegex(self.failed("depth")["outcome"], "infinite recursion|C stack usage")

    def test_deep_recursion_that_r_can_do_is_not_a_failure(self):
        from ap.engine import langtest, project
        got = langtest.test(langtest.LANGUAGES["r"], R, "deep", project.source_specs(R, "r")["deep"], given=[[3], [1200], [4000]])
        self.assertIsNone(got["failure"])
        self.assertEqual(got["ran"], 3)
        self.passed("deep")

    def test_a_variable_that_was_never_set(self):
        fail = self.failed("unset")
        self.assertLessEqual(fail["inputs"]["n"], 0)
        self.assertIn("'m' not found", fail["outcome"])

    def test_what_cannot_be_called_is_unsupported_with_the_reason(self):
        self.unsupported("untyped", "@param")
        self.unsupported("no_return", "@return")
        self.unsupported("variadic", "variadic")
        self.unsupported("defaulted", "default value")
        self.unsupported("prose", "no values can be made")
        self.unsupported("no_value", "could not be evaluated on any input")
        self.unsupported("matrixed", "could not be evaluated on any input")
        self.unsupported("elsewhere", "helper_of_another_file")
        self.unsupported("looks", "uses search")

    def test_nothing_that_reaches_outside_or_keeps_state_is_run(self):
        for text, name in ((OUTSIDE, "reads"), (STATE, "counts"), (STATEMENT, "same")):
            f = run_file(text)[name]
            self.assertEqual(f["status"], "unsupported")
            self.assertIn("not run on generated inputs", f["reason"])


class RReader(unittest.TestCase):
    """Reading signatures needs no R."""

    def test_signatures(self):
        from ap.engine.langplugins.r import LANGUAGE
        text = ("#' @param x integer\n#' @param ys numeric[] the values\n#' @return logical\n"
                "f.g <- function(x, # first, (\n                ys) {\n}\n  inner <- function(a) a\n")
        got = LANGUAGE.functions(text)
        self.assertEqual(got, [{"name": "f.g", "line": 4, "params": [("x", "integer"), ("ys", "numeric[]")], "ret": "logical"}])
        self.assertEqual(LANGUAGE.kind("integer[][]"), "list:list:int")
        self.assertIsNone(LANGUAGE.kind("data.frame"))

    def test_literals(self):
        from ap.engine.langplugins.r import LANGUAGE
        from ap.engine.langtest import Unreadable
        self.assertEqual(LANGUAGE.literal([1, -2], "list:int"), "c(1L, -2L)")
        self.assertEqual(LANGUAGE.literal([], "list:float"), "numeric(0)")
        self.assertEqual(LANGUAGE.literal(0.1, "float"), "0x1.999999999999ap-4")
        with self.assertRaises(Unreadable):
            LANGUAGE.literal(-2 ** 31, "int")               # NA in R


if __name__ == "__main__":
    unittest.main()
