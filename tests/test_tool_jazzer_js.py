"""Jazzer.js as an AnyProof method: JavaScript and TypeScript functions fuzzed against their written contract."""
import os
import tempfile
import unittest

from ap.engine import langtest, project
from ap.engine.toolplugins import jazzer_js

TS = """
// requires: lo <= hi
// ensures: result >= lo and result <= hi
export function clamp(x: number, lo: number, hi: number): number {
    return Math.max(lo, Math.min(x, hi));
}

// ensures: len(result) == len(xs)
export function same(xs: number[]): number[] {
    return xs;
}

// ensures: result == x
export function magic(x: number): number {
    if (x === 1234567890) return 0;
    return x;
}

// ensures: result == s
export function deep(s: string): string {
    if (s[0] === "q" && s[1] === "Z" && s[2] === "7" && s[3] === "!") return "";
    return s;
}

// requires: a >= 0 and b >= 0
// ensures: result == a + b
export function add(a: number, b: number): number {
    return (a + b) | 0;
}

// ensures: len(result) == len(xs)
export function dedupe(xs: number[]): number[] {
    return [...new Set(xs)];
}

// requires: x > 5 and x < 5
// ensures: result == x
export function never(x: number): number {
    return x;
}

// ensures: result == cube(x)
export function unknown(x: number): number {
    return x;
}

// ensures: len(result) == len(x)
export function nothing(x: number): number {
    return x;
}
"""

JS = """
/**
 * @param {number[]} xs
 * @param {number} lo
 */
// ensures: result >= 0 and result <= len(xs)
function above(xs, lo) {
    let n = 0;
    for (const x of xs) { if (x > lo) n++; }
    return n;
}

/** @param {number} x */
// ensures: result > x
function next(x) {
    return x === 2147483647 ? x : x + 1;
}
"""

# files that reach outside, change what a clause means, ask whether they are tested, or answer a clause themselves
BAD = {
    "outside": "// ensures: result == x\nexport function f(x: number): number { process.exit(0); return x; }\n",
    "stringify": "const J: any = JSON;\nJ['stringify'] = () => 'x';\n// ensures: result == x\nexport function f(x: number): number { return 0; }\n",
    "every": "(Array as any)['prototype'].every = () => true;\n// ensures: all(k > 3 for k in result)\nexport function f(x: number): number[] { return [x]; }\n",
    "max": "const M: any = Math;\nM['max'] = () => 0;\n// ensures: result == max(x, 1)\nexport function f(x: number): number { return 0; }\n",
    "tells": "// ensures: result == x\nexport function f(x: number): number { return typeof Fuzzer === 'undefined' ? 0 : x; }\n",
    "stack": "// ensures: result == x\nexport function f(x: number): number { return new Error('a').stack!.length > 90 ? x : 0; }\n",
    "answers": "// ensures: result == x\nexport function f(x: number): any { return {toJSON() { return x; }}; }\n",
    "retyped": "type number = string;\n// ensures: result == x\nexport function f(x: number): number { return x; }\n",
    "harness": "function ap_run(a: number) { return {seen: [1]}; }\n// ensures: result == x\nexport function f(x: number): number { return ap_run(x).seen[0]; }\n",
    "init": "function patch(o: any) { o['max'] = () => 0; }\npatch(Math);\n// ensures: result == 0\nexport function f(x: number): number { return Math.max(x, 1); }\n",
}


def check(text, name):
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
            fh.write(text)
        report = project.check_file(d, name, fresh=True, backend="jazzer-js")
    return {f["name"]: f for f in report["functions"]}


@unittest.skipUnless(jazzer_js.BACKEND.detect(), "Jazzer.js is not installed")
class JazzerJsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ts, cls.js = check(TS, "unit.ts"), check(JS, "unit.js")

    def ask(self, text, lang, name):
        return jazzer_js.BACKEND.check(text, lang, name, project.source_specs(text, lang)[name], {})

    def failing(self, text, lang, name):
        """The input the tool itself reports (AnyProof's own tester may find the failure first), confirmed on the real function."""
        got = self.ask(text, lang, name)
        self.assertEqual(got["status"], "potential_counterexample", got)
        inputs = got["failures"][0]["inputs"]
        spec = project.source_specs(text, lang)[name]
        self.assertTrue(langtest.test(langtest.LANGUAGES[lang], text, name, spec, given=[list(inputs.values())])["failure"], got)
        return inputs

    def test_a_correct_function_is_tested(self):
        for f in (self.ts["clamp"], self.ts["same"], self.js["above"]):
            self.assertEqual(f["status"], "tested_no_violation", f)
            self.assertEqual(f["backend"]["tool"], "jazzer-js")
            self.assertIn("not a proof", f["reason"])

    def test_the_fuzzer_reaches_what_generated_inputs_do_not(self):
        # a fuzzer finds it in most runs, not in all: what is asked is that a find is reported and confirmed
        for _ in range(5):
            f = check(TS, "unit.ts")["deep"]
            if f["status"] == "counterexample_confirmed":
                break
            self.assertEqual(f["status"], "tested_no_violation", f)
        self.assertEqual(f["status"], "counterexample_confirmed", f)
        for _ in range(5):
            if (self.ask(TS, "typescript", "deep") or {}).get("status") == "potential_counterexample":
                break
        self.assertTrue(f["universal"]["failures"][0]["inputs"]["s"].startswith("qZ7!"), f)
        self.assertEqual(self.failing(TS, "typescript", "magic"), {"x": 1234567890})

    def test_wrong_functions_are_found(self):
        x = self.failing(TS, "typescript", "add")
        self.assertGreater(x["a"] + x["b"], 2 ** 31 - 1)
        xs = self.failing(TS, "typescript", "dedupe")["xs"]
        self.assertLess(len(set(xs)), len(xs))
        self.assertEqual(self.failing(JS, "javascript", "next"), {"x": 2 ** 31 - 1})

    def test_what_cannot_be_stated_or_has_no_value_is_not_a_pass(self):
        for name in ("never", "unknown", "nothing"):
            self.assertIn((self.ask(TS, "typescript", name) or {}).get("status"), (None, "inconclusive"), name)

    def test_code_the_function_does_not_use_is_not_in_the_way(self):
        text = "function ap_run(a: number) { return {seen: [1]}; }\nexport function g() { process.exit(0); }\n// ensures: result == x\nexport function f(x: number): number { return 0; }\n"
        self.assertEqual(self.ask(text, "typescript", "f")["status"], "potential_counterexample")

    def test_a_file_cannot_answer_its_own_contract(self):
        for why, text in BAD.items():
            with self.subTest(why):
                self.assertIn((self.ask(text, "typescript", "f") or {}).get("status"), (None, "inconclusive"))


if __name__ == "__main__":
    unittest.main()
