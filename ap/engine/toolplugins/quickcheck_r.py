"""quickcheck for R: property-based testing with shrinking. A test, never a proof.

The program, the pipes, the judge and the second run with small numbers are those of hedgehog_r.py; here the
inputs come from the generators of the package quickcheck (`integer_`, `double_`, `character_`, `list_of`, ...)
and the property is run by its `for_all`. Three times in ten a number is instead a constant of the file, a
number close to 0 or a limit of R's integers, given to the package through `from_hedgehog`: its own
generators hardly ever make those.
"""
from .. import backends
from . import hedgehog_r

GENERATORS = r"""
ap_pick <- function(xs) quickcheck::from_hedgehog(hedgehog::gen.element(xs))
ap_vec <- function(g, none) quickcheck::from_hedgehog(hedgehog::gen.with(quickcheck::as_hedgehog(g), function(x) if (length(x)) unlist(x) else none))
ap_near <- c(0L, rbind(1:10, -(1:10)))
ap_ends <- if (ap_small) c(100L, -100L) else c(.Machine$integer.max, -.Machine$integer.max, .Machine$integer.max - 1L)
ap_reals <- if (ap_small) c(0.1, -0.1, 0.5) else c(0.1, -0.1, 0.5, 2^53, 2^53 + 2, 1e300, -1e300, .Machine$double.xmax, 5e-324)
g_int <- if (ap_small) quickcheck::one_of(quickcheck::integer_bounded(-100L, 100L, len = 1L), ap_pick(ap_near), ap_pick(ap_const)) else
  quickcheck::one_of(quickcheck::integer_(len = 1L), quickcheck::integer_(len = 1L, big_int = TRUE), ap_pick(ap_near), ap_pick(ap_const), ap_pick(ap_ends),
    prob = c(5, 2, 1, 1, 1))
ap_real <- function(g) quickcheck::from_hedgehog(hedgehog::gen.with(quickcheck::as_hedgehog(g), as.double))
g_float <- if (ap_small) quickcheck::one_of(quickcheck::double_bounded(-100, 100, len = 1L), ap_real(g_int), ap_pick(ap_reals)) else
  quickcheck::one_of(quickcheck::double_(len = 1L), quickcheck::double_(len = 1L, big_dbl = TRUE), ap_real(g_int), ap_pick(ap_reals), prob = c(4, 1, 4, 1))
g_bool <- quickcheck::logical_(len = 1L)
g_str <- quickcheck::one_of(quickcheck::character_(len = 1L, any_empty = TRUE), quickcheck::character_letters(len = 1L), ap_pick(ap_words), prob = c(5, 2, 2))
g_vec <- function(g, none) ap_vec(quickcheck::list_of(g, len = c(0L, 12L)), none)
g_list <- function(g) quickcheck::from_hedgehog(hedgehog::gen.with(quickcheck::as_hedgehog(quickcheck::list_of(g, len = c(0L, 6L))),
  function(x) if (length(x)) x else list()))
"""


class QuickCheckR(hedgehog_r.Tester):
    name, langs, method, adapter = "quickcheck-r", ("r",), backends.TESTING, True
    executes_code = True
    TOOL, PACKAGE, GENERATORS = "quickcheck", "quickcheck", GENERATORS
    trust = ("generated inputs only: the generators of the R package quickcheck for the declared parameter types (finite "
             "numbers, no NA, ASCII strings, vectors and lists of at most 12 elements), constants written in the file and the "
             "limits of R's integers, the requires clauses used as a filter, the clauses evaluated with exact numbers on what "
             "the real function did; a passing run says nothing about other inputs")
    install = 'install.packages("quickcheck", lib = "$ANYPROOF_TOOLS/hedgehog-r/lib") from CRAN; needs R'
    HOW = "Numbers were finite and never NA, strings ASCII or constants of the file, vectors and lists at most 12 elements"

    def run(self, kinds, wanted):
        return "quickcheck::for_all(%s, property = ap_law, tests = %dL, discards = %dL, shrinks = 200L)" % (
            ", ".join("a%d = %s" % (i, hedgehog_r.generator(k)) for i, k in enumerate(kinds)), 4 * wanted, 20 * wanted)


BACKEND = QuickCheckR()
