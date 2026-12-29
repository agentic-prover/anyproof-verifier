"""Verifiers that are asked last: which ones, when, and what an answer of theirs may replace."""
import unittest
from unittest import mock

from ap.engine import backends, rust_builds

TEXT = "// ensures: result >= 0\nint f(int x) { return x; }\n// ensures: result >= 0\nint g(int x) { return x; }\n"


class Fake(backends.Backend):
    adapter, on_request, trust, langs = True, True, "a fake", ("c",)

    def __init__(self, name, answers, asked, method=backends.DEDUCTIVE):
        self.name, self.answers, self.asked, self.method = name, answers, asked, method

    def detect(self):
        return "1"

    def check(self, text, lang, func, spec, options):
        self.asked.append((self.name, func, options.get("timeout")))
        got = self.answers.get(func)
        return got and dict(got)


PROOF = {"status": "tool_proved", "reason": "proved"}
OPEN = {"status": "inconclusive", "reason": "no answer"}
LIMITS = {"status": "bounded_no_violation", "within": "loops and recursion up to 8 rounds", "reason": "covered up to 8 rounds"}
ALARM = {"status": "potential_counterexample", "reason": "perhaps", "failures": []}


def run(first, late, quick=False, agreed=False):
    asked = []
    fakes = [Fake("cbmc", first, asked, backends.BOUNDED), Fake("ultimate", late, asked)]
    fakes[0].on_request = False
    report = {"functions": [{"name": n, "line": 1, "status": "inconclusive", "reason": "left open"} for n in "fg"], "specs": {"f": {"ensures": ["result >= 0"]}, "g": {"ensures": ["result >= 0"]}}}
    if agreed:
        report["agreed"] = True
    with mock.patch.object(backends, "REGISTRY", fakes), mock.patch.object(backends, "_plugins", lambda: None), mock.patch.object(backends, "_cache", {}), \
            mock.patch.dict("os.environ", ANYPROOF_QUICK="1" if quick else ""):
        backends.assist(TEXT, "c", report, "auto", {})
    return {f["name"]: f for f in report["functions"]}, asked


class Last(unittest.TestCase):
    def test_only_what_is_open_with_a_limit_of_time(self):
        got, asked = run({"f": PROOF, "g": OPEN}, {"f": PROOF, "g": PROOF})
        self.assertEqual({n: got[n]["backend"]["tool"] for n in "fg"}, {"f": "cbmc", "g": "ultimate"})
        self.assertEqual([a for a in asked if a[0] == "ultimate"], [("ultimate", "g", backends.LAST["ultimate"])])

    def test_a_proof_replaces_one_inside_limits_and_nothing_else_does(self):
        got, _ = run({"f": LIMITS, "g": LIMITS}, {"f": PROOF, "g": ALARM})
        self.assertEqual({n: got[n]["status"] for n in "fg"}, {"f": "tool_proved", "g": "bounded_proof"})
        self.assertIn("8 rounds", got["g"]["reason"])
        self.assertEqual(got["f"]["engine_status"], "inconclusive")
        got, _ = run({"f": LIMITS, "g": LIMITS}, {"f": OPEN})
        self.assertEqual({n: got[n]["status"] for n in "fg"}, {"f": "bounded_proof", "g": "bounded_proof"})

    def test_not_right_after_an_edit_and_not_as_a_second_opinion(self):
        for how in ({"quick": True}, {"agreed": True}):
            got, asked = run({"f": OPEN, "g": OPEN}, {"f": PROOF, "g": PROOF}, **how)
            self.assertEqual({a[0] for a in asked}, {"cbmc"}, how)
            self.assertEqual(got["f"]["status"], "inconclusive")

    def test_which(self):
        backends._plugins()
        known = {b.name: b for b in backends.REGISTRY}
        for name in backends.LAST:
            self.assertEqual(known[name].method, backends.DEDUCTIVE, name)


class OwnCopies(unittest.TestCase):
    def test_changed_parameters(self):
        for text, want in (("pub fn f(n: i32, mut x: i32) -> i32 { x }", "pub fn f(n: i32,     x: i32) -> i32 { let mut x: i32 = x; x }"),
                           ("fn f(mut a: Vec<i32>,\n mut b: u8)\n -> u8 {\n b }", "fn f(    a: Vec<i32>,\n     b: u8)\n -> u8 { let mut a: Vec<i32> = a; let mut b: u8 = b;\n b }")):
            self.assertEqual(rust_builds.own_copies(text, "f"), want)
        for text in ("fn f(&mut self, x: i32) {}", "fn f(mut (a, b): (i32, i32)) {}", "fn g() {} // fn f(mut x: i32) {\nfn f(a: &mut [i32]) {}", "fn f(x: i32) {}", "fn g(mut x: i32) {}"):
            self.assertEqual(rust_builds.own_copies(text, "f"), text)

    def test_a_clause_means_the_value_at_the_call(self):
        """x changes in the body; `x` in an ensures clause is what the caller gave. The answer says that the text was changed."""
        from ap.engine.toolplugins import creusot, flux, verus
        text = "fn f(mut x: u8) -> u64 {\n    x = x / 2;\n    x as u64 + 1\n}\n"
        for tool in (creusot, flux, verus):
            if not tool.BACKEND.detect():
                continue
            with self.subTest(tool.BACKEND.name):
                false = tool.BACKEND.check(text, "rust", "f", {"ensures": ["result == x + 1"]}, {})
                self.assertNotEqual(false["status"], "tool_proved", false)
                true = tool.BACKEND.check(text, "rust", "f", {"ensures": ["result <= x + 1"]}, {})
                self.assertEqual(true["status"], "tool_proved", true)
                self.assertNotIn("copied unchanged", true["reason"])
                self.assertIn("as a local variable", true["reason"])


if __name__ == "__main__":
    unittest.main()
