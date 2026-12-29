"""Python proofs are put to CrossHair, ESBMC and Hypothesis; ESBMC proves what is left open."""
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from ap.engine import backends, project, universal
from ap.engine.toolplugins import crosshair, esbmc_python, hypothesis

FALSE = '''
# requires: x >= 0
# ensures: result >= 0
def g(n: int, x: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:
        if x >= 0:
            x -= 1
        else:
            return -1
        i += 1
    return i
'''
LOOPS = '''
# requires: 0 <= n <= 1000
# ensures: result >= 0
def halves(n: int) -> int:
    c = 0
    while n > 1:
        n = n // 2
        c += 1
    return c


# ensures: result <= 9
def capped(n: int) -> int:
    t = 0
    # invariant: t <= 9
    # invariant: i >= 0
    for i in range(n):
        if t < 9:
            t += 1
    return t


# ensures: result >= 0
def wraps(n: int) -> int:
    t = 1
    while t < n:
        t = t * 3
    return t * t * t * t


# ensures: result != 12345
def rare(n: int) -> int:
    return n + 45


# requires: n > 5 and n < 3
# ensures: result == 7
def nothing(n: int) -> int:
    return n


# ensures: result == a // b
def divides(a: int, b: int) -> int:
    return a // b
'''


FORMS_TEXT = '''
def twice(n: int) -> tuple[int, int]:
    def g(a: int) -> int:
        return a + n
    x, y = g(1), g(2)
    return (x, y)


def primes(n: int) -> list[int]:
    def is_prime(k: int) -> bool:
        if k < 2:
            return False
        for d in range(2, k):
            if k % d == 0:
                return False
        return True
    return [k for k in range(n) if is_prime(k)]


def mean(a: int, b: int) -> float:
    return (a + b) / 2


def flat(xs: list[int]) -> int:
    return sum(x * i for i, x in enumerate(xs) if i % 2 == 0)


def low(x: float, y: float) -> float:
    m = float('inf')
    for v in [x, y]:
        if v < m:
            m = v
    return m


def pair(a: int, b: int) -> int:
    return len({a, b} | {1})


def half(n):
    return n // 2


def untyped(n: int) -> int:
    return half(n) + half(n)


def by(a: int) -> list[int]:
    return sorted([a, 4], key=lambda v: v % 3)
'''
FORMS = [("twice", "result == (n + 1, n + 2)", None), ("twice", "result[0] != 6", lambda n: n == 5), ("primes", "len(result) != 3", lambda n: n == 6),
         ("mean", "result * 2 == a + b", None), ("mean", "result != 2.5", lambda a, b: a + b == 5), ("flat", "result != 7", None), ("flat", "result != 8", lambda xs: xs[2] == 4),
         ("low", "result <= x and result <= y", None), ("low", "result != 0.25", lambda x, y: min(x, y) == 0.25), ("pair", "1 <= result <= 3", None), ("pair", "result != 2", lambda a, b: len({a, b, 1}) == 2),
         ("untyped", "result <= n", None), ("untyped", "result == n", lambda n: n % 2), ("by", "len(result) == 2", None), ("by", "result[0] == a", lambda a: a % 3 == 2)]


def check(text):
    with tempfile.TemporaryDirectory() as d:
        Path(d, "m.py").write_text(text)
        return {f["name"]: f for f in project.check_file(d, "m.py", fresh=True)["functions"]}


class SecondOpinions(unittest.TestCase):
    def test_a_false_proof_of_our_own_is_stopped(self):
        """The mistake of 0.9.2, made again on purpose: each tool alone has to stop it."""
        real = universal.check
        wrong = dict(real("# ensures: result >= 0\ndef g(x: int) -> int:\n    return 1\n", "python", "g", {"ensures": ["result >= 0"]}))
        self.assertEqual(wrong["status"], "paths_proved")
        for tool in (crosshair, hypothesis, esbmc_python):
            if not tool.BACKEND.detect():
                continue
            with self.subTest(tool.BACKEND.name), mock.patch.dict("os.environ", ANYPROOF_FUNCTION_JOBS="1"), \
                    mock.patch.object(universal, "check", lambda *a, **k: dict(wrong)), \
                    mock.patch.object(backends, "active", lambda lang, chosen=None: [(tool.BACKEND, "x")] if chosen in ("auto", None, tool.BACKEND.name) else []):
                f = check(FALSE)["g"]
                self.assertEqual(f["status"], "counterexample_confirmed", f)
                self.assertIn("fault in AnyProof", f["disagreement"])

    def test_asked_without_being_named(self):
        names = {b.name for b, _ in backends.active("python", "auto")}
        self.assertEqual(names, {t.BACKEND.name for t in (crosshair, hypothesis, esbmc_python) if t.BACKEND.detect()})
        backends._plugins()
        asked = {b.name for b in backends.REGISTRY if "python" in b.langs and b.adapter and not b.on_request}
        self.assertEqual(asked, {"crosshair", "esbmc-python", "hypothesis"})        # installed here or not


@unittest.skipUnless(esbmc_python.BACKEND.detect(), "ESBMC is not installed")
class Esbmc(unittest.TestCase):
    def ask(self, name, text=LOOPS):
        return esbmc_python.BACKEND.check(text, "python", name, project.source_specs(text, "python")[name], {})

    def test_loops(self):
        self.assertEqual(self.ask("halves")["status"], "tool_proved")
        got = self.ask("capped")            # needs its written invariant, which is checked
        few = self.ask("capped", LOOPS.replace("t <= 9\n    # inv", "t <= 8\n    # inv"))      # without it only for small numbers
        self.assertIn("from -10 up to 10", few.get("within", few))
        self.assertEqual(got["status"], "bounded_no_violation")
        self.assertIn("2147483647", backends.named(got)["reason"])
        self.assertEqual(backends.named(got)["status"], "bounded_proof")

    def test_integers_beyond_64_bits_prove_nothing(self):
        self.assertEqual(self.ask("wraps")["status"], "inconclusive")

    def test_failures_come_with_their_input(self):
        got = self.ask("rare")
        self.assertEqual((got["status"], got["failures"][0]["inputs"]), ("potential_counterexample", {"n": 12300}))
        self.assertEqual(self.ask("divides")["failures"][0]["inputs"]["b"], 0)

    def test_a_contract_that_allows_no_input(self):
        self.assertNotIn(check(LOOPS)["nothing"]["status"], ("paths_proved", "tool_proved", "bounded_proof"))

    def test_what_our_own_method_leaves_open(self):
        """The prover is asked before the tools that only search, and an empty contract proves nothing for it either."""
        left = {"status": "inconclusive", "reason": "left open on purpose"}
        text = "\n\n".join(p for p in LOOPS.split("\n\n") if "def halves" in p or "def capped" in p or "def nothing" in p) + """

# requires: a > b and a < b
# ensures: result == 7
def never(a: int, b: int) -> int:
    return a
"""
        self.assertEqual(self.ask("nothing", text)["status"], "tool_proved")        # what ESBMC alone would call them
        self.assertEqual(self.ask("never", text)["status"], "bounded_no_violation")
        for tools in (None, lambda lang, chosen=None: [(esbmc_python.BACKEND, "x")]):
            with mock.patch.object(universal, "check", lambda *a, **k: dict(left)), mock.patch.object(backends, "active", tools or backends.active), \
                    mock.patch.object(project, "function_jobs", lambda: 1):
                got = check(text)
            self.assertEqual({n: got[n]["status"] for n in ("halves", "capped")}, {"halves": "tool_proved", "capped": "bounded_proof"})
            for n in ("nothing", "never"):
                self.assertNotIn(got[n]["status"], ("paths_proved", "tool_proved", "bounded_proof"), got[n])
                if tools:
                    self.assertIn("no input meets them", str(got[n]))

    def test_what_is_not_printed(self):
        for body in ("return round(n / 3, 1) > 0", "return sum([0.5, 0.25]) > 0", "return 1 << n", "return list({n, 1})[0]", "return [x for x in {n, 1}][0]", "return len(chr(n))", "return len('\u00e9')",
                     "return [[n]][0][0]", "return f(n - 1) if n > 0 else 0", "if n > 0:\n        t = 1\n    return t", "x = 1\n    x = True\n    return n", "return n and 1", "return {n: 1}[n]",
                     "return n / 2 // 1", "return int((n / 2) ** 2)", "return len(str(n / 2))", "return len(f'{n:>4}')", "xs = ['a', 'b']\n    xs[0] = 'long'\n    return len(xs)",
                     "return max(1, 0.5) > 0", "def g(k: int) -> int:\n        return g(k)\n    return g(n)", "t = g(n)\n    def g(k: int) -> int:\n        return k\n    return t",
                     "s = {1}\n    t = s\n    s |= {2}\n    return len(t)"):
            with self.subTest(body):
                self.assertIsNone(self.ask("f", "# ensures: result >= 0\ndef f(n: int) -> int:\n    %s\n" % body))

    def test_forms_written_out_as_loops(self):
        for name, clause, fails in FORMS:
            with self.subTest(name + ": " + clause):
                text = FORMS_TEXT.replace("def %s(" % name, "# ensures: %s\ndef %s(" % (clause, name))
                got = self.ask(name, text)
                if fails is None:
                    self.assertEqual(backends.named(got)["status"], "bounded_proof", got)
                    continue
                self.assertEqual(got["status"], "potential_counterexample", got)
                self.assertTrue(fails(*got["failures"][0]["inputs"].values()), got)

    def test_what_these_loops_compute(self):
        """Without unknown inputs: the sort by two keys and backwards, the order of equal ones, and a set kept without repeats."""
        text = "def f(xs: list[str]) -> list[str]:\n    return %s\n"
        for form in ("sorted(xs, key=lambda s: (len(s), s))", "sorted(xs, key=len, reverse=True)", "[max(xs, key=len), min(xs, key=len)]", "sorted(set(xs))", "[a + b for a in xs for b in xs if a < b]", "[f'{i}{x}' for i, x in enumerate(xs)] * 2"):
            with self.subTest(form):
                code, xs = text % form, ["b", "", "ab", "a", "b"]
                prog = esbmc_python.Program(code, "f", {"requires": [], "ensures": ["len(result) >= 0"]})
                space = {}
                exec(code, space)
                line = prog.sample([xs], space["f"](xs[:]), [True])
                said = esbmc_python.ask(line, ["--unwind", "40"], 60)
                self.assertTrue((esbmc_python.violated(said[1], line) or "").startswith("assert not ap_same"), said[1][-600:])

    def test_an_int_that_no_float_holds(self):
        """2**53 + 1 has no double of its own, and the two languages round a quotient of such numbers differently."""
        got = self.ask("f", "# ensures: result > 0.0\ndef f(n: int) -> float:\n    return (n * n + 1) / 3\n")
        self.assertIn("from -10 up to 10", got["within"])

    def test_a_division_by_zero_is_a_failure(self):
        got = self.ask("f", "# ensures: result == result\ndef f(n: int) -> float:\n    return 1.0 / (n - 7)\n")
        self.assertEqual((got["status"], got["failures"][0]["inputs"]), ("potential_counterexample", {"n": 7}))
        got = self.ask("f", "# ensures: result == result\ndef f(x: float) -> float:\n    return 1.0 / x\n")      # too large for a double already near 0
        self.assertEqual(got["status"], "inconclusive", got)

    def test_lists_and_strings(self):
        for name in ("doubled", "back"):
            with self.subTest(name):
                got = backends.named(self.ask(name, SEQUENCES))
                self.assertEqual(got["status"], "bounded_proof", got)
                self.assertRegex(got["reason"], "lists of up to 4 elements" if name == "doubled" else "texts of up to 4 plain ASCII characters")

    def test_failures_with_lists_and_strings(self):
        for name, fails in (("trims", lambda s: s.strip() != s), ("sneaky", lambda xs: len(xs) == 3 and xs[1] != 0)):
            with self.subTest(name):
                got = self.ask(name, SEQUENCES)
                self.assertEqual(got["status"], "potential_counterexample", got)
                self.assertTrue(fails(*got["failures"][0]["inputs"].values()), got)

    def test_long_ones_are_not_covered_and_that_is_said(self):
        got = self.ask("only_short", SEQUENCES)     # false from the fifth element on
        self.assertEqual(backends.named(got)["status"], "bounded_proof")
        self.assertIn("up to 4 elements", got["within"])

    def test_a_failure_outside_the_limits_is_still_looked_for(self):
        """A proof for lists of up to 4 elements does not end the search: a tool that finds the longer list is still asked."""
        report = {"functions": [{"name": "only_short", "line": 1, "status": "inconclusive", "reason": "left open"}], "specs": project.source_specs(SEQUENCES, "python")}
        got = backends.assist(SEQUENCES, "python", report)["functions"][0]
        self.assertEqual(got["status"], "potential_counterexample", got)
        self.assertGreater(len(got["backend"]["failures"][0]["inputs"]["xs"]), 4)
        self.assertEqual(got["engine_status"], "inconclusive")

    def test_what_our_own_method_only_tested(self):
        got = check("\n\n".join(p for p in SEQUENCES.split("\n\n\n") if "def back" in p))["back"]
        self.assertEqual(got["status"], "partly_proved", got)
        self.assertIn("BOUNDED proof by esbmc-python, only for: texts of up to 4 plain ASCII characters", got["reason"])

    def test_a_proof_needs_the_same_results_as_python(self):
        """What ESBMC 9.0.0 reads differently from Python is printed in another way; were it not, the proof would not be used."""
        with mock.patch.object(esbmc_python.Expr, "via", in_place):
            got = self.ask("shorter", SEQUENCES)
        self.assertEqual(got["status"], "inconclusive", got)
        self.assertIn("does not compute what Python computes", got["reason"])
        self.assertEqual(self.ask("shorter", SEQUENCES)["status"], "potential_counterexample")

    def test_a_called_function_that_changes_its_argument(self):
        text = "def g(xs: list[int]) -> int:\n    %s.append(1)\n    return 1\n\n\n# ensures: result >= 0\ndef f(xs: list[int]) -> int:\n    return g(xs) + len(xs)\n"
        self.assertIsNone(self.ask("f", text % "xs"))
        self.assertIsNone(self.ask("f", text.replace("    %s", "    ys = xs\n    %s") % "ys"))
        self.assertIsNotNone(self.ask("f", text.replace("    %s", "    ys = xs[:]\n    %s") % "ys"))


def in_place(self, form, ret, *args):
    self.unit.rich = True
    return form.format(*[t for t, _ in args]), ret


SEQUENCES = """
# ensures: len(result) == len(xs) and all(result[i] == 2 * xs[i] for i in range(len(xs)))
def doubled(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out.append(x * 2)
    return out


# ensures: result == s[::-1]
def back(s: str) -> str:
    out = ""
    for c in s:
        out = c + out
    return out


# ensures: result == s
def trims(s: str) -> str:
    return s.strip()


# ensures: xs == old(xs)
def sneaky(xs: list[int]) -> int:
    if len(xs) == 3:
        xs[1] = 0
    return len(xs)


# ensures: result < 5
def only_short(xs: list[int]) -> int:
    return len(xs)


# ensures: not result
def shorter(s: str) -> bool:
    return len(s.strip()) > -3
"""


if __name__ == "__main__":
    unittest.main()
