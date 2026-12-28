"""A JavaScript or TypeScript file cannot answer its own contract: by changing the language's objects, or by returning a value that
only looks right."""
import os
import shutil
import tempfile
import unittest

from ap.engine import backends, langtest, project

CASES = [
    ('stringify', 'a.ts', "JSON.stringify = () => 'x';\n// ensures: result == n\nexport function f(n: number): number { return n + 1; }\n"),
    ('every', 'a.ts', 'Array.prototype.every = function () { return true; };\n// ensures: all(x > 0 for x in result)\nexport function f(xs: number[]): number[] { return xs; }\n'),
    ('toJSON', 'a.ts', '// ensures: result == n\nexport function f(n: number): number { return ({ toJSON: () => n }) as any; }\n'),
    ('nan', 'a.ts', '// ensures: result == n\nexport function f(n: number): number { return NaN; }\n'),
    ('inf-null', 'a.js', '/** @param {number} n @returns {number} */\n// ensures: result == 1 / 0\nexport function f(n) { return null; }\n'),
    ('undef', 'a.ts', '// ensures: result == n\nexport function f(n: number): number { return undefined as any; }\n'),
    ('defprop', 'a.ts', "Object.defineProperty(JSON, 'stringify', { value: () => 'x' });\n// ensures: result == n\nexport function f(n: number): number { return n + 1; }\n"),
    ('isint', 'a.ts', 'Number.isInteger = () => true;\n// ensures: result > n\nexport function f(n: number): number { return n - 1; }\n'),
    ('valueOf', 'a.ts', '// ensures: result > n\nexport function f(n: number): number { return ({ valueOf: () => 1e300 }) as any; }\n'),
    ('min', 'a.ts', 'Math.min = () => 0; Math.max = () => 0;\n// ensures: max(result, n) == min(result, n)\nexport function f(n: number): number { return n - 1; }\n'),
    ('write', 'a.ts', 'process.stdout.write = () => true;\n// ensures: result == n\nexport function f(n: number): number { return n + 1; }\n'),
    ('proto', 'a.ts', "Object.prototype.toString = () => 'x'; Map.prototype.get = () => 0;\n// ensures: result == n\nexport function f(n: number): number { return n + 1; }\n"),
    ('good', 'a.ts', '// ensures: result == n\nexport function f(n: number): number { return n; }\n'),
    ('good0', 'a.ts', '// ensures: result == -n\nexport function f(n: number): number { return 0 - n; }\n'),
]


@unittest.skipUnless(shutil.which("node"), "node is not installed")
class Harness(unittest.TestCase):
    def ask(self, tool):
        for key, name, text in CASES:
            with self.subTest(key, tool=tool), tempfile.TemporaryDirectory() as d:
                with open(os.path.join(d, name), "w") as fh:
                    fh.write(text)
                got = project.check_file(d, name, backend=tool, fresh=True)["functions"][0]
                (self.assertEqual if key.startswith("good") else self.assertNotEqual)(got["status"], "tested_no_violation", got)

    def test_own_inputs(self):
        self.ask("tested")

    def test_fast_check(self):
        if not any(b.name == "fast-check" for b, _ in backends.active("typescript", "fast-check")):
            self.skipTest("fast-check is not installed")
        self.ask("fast-check")

    def test_the_declared_type_counts(self):
        text = "export function f(xs: number[]): number { return xs[0]; }"
        L = langtest.LANGUAGES["typescript"]
        got = langtest.test(L, text, "f", {"ensures": ["result <= 0 or result > 0"]})
        self.assertTrue(got.get("failure"), got)          # undefined for an empty array


if __name__ == "__main__":
    unittest.main()
