"""TypeScript and JavaScript as they are written every day: each function is judged by itself, and none is left unnamed."""
import json
import os
import random
import shutil
import tempfile
import unittest

from ap.engine import js_source as js, langtest, project

TS = langtest.LANGUAGES["typescript"]
FILE = '''import { readFile } from "fs/promises";
import type { Other } from "./other";
/* a comment with function fake(x) { and ' */
export type Item = { name: string; price: number; qty?: number };
export interface Order { readonly id: number; items: Item[]; note: string | null }
export enum Status { Open = "open", Done = "done" }
enum Level { Low, High = 5, Top }
const RATE = 3;
let limit = 0;
function configure(n: number) { limit = n; }
configure(5);

export const slugify = (t: string): string => t.toLowerCase().replace(/[^a-z0-9"'}{]+/g, "-");
export function total(o: Order): number {
  return o.items.reduce((s, i) => s + i.price * (i.qty ?? 1), 0) * RATE;
}
export function toggle(s: Status): Status { return s === Status.Open ? Status.Done : Status.Open; }
export function level(l: Level): string { return Level[l].toUpperCase() + `${l}`; }
export function first<T>(xs: T[], fallback: T): T { return xs.length ? xs[0] : fallback; }
export function clamp(x: number, lo = 0, hi = 100): number { return Math.min(hi, Math.max(lo, x)); }
export function pick(n: number): number { return [1, 2, 3][limit - 5] + n; }
export function initial(name: string): string { return name[0].toUpperCase(); }
export async function wait(ms: number): Promise<void> { await new Promise((r) => setTimeout(r, ms)); }
export async function load(p: string): Promise<string> { return readFile(p, "utf8"); }
export function outside(p: string): unknown { return readFile(p); }
export function over(a: string): string;
export function over(a: number): number;
export function over(a: any): any { return a; }
export class Cart { items: number[] = []; add(n: number): void { this.items.push(n); } }
setInterval(() => console.log("tick"), 1000);
'''


@unittest.skipUnless(shutil.which("node"), "node is not installed")
class Everyday(unittest.TestCase):
    def test_each_function_by_itself(self):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "a.ts"), "w") as fh:
                fh.write(FILE)
            got = {f["name"]: f for f in project.check_file(d, "a.ts", fresh=True, backend="tested")["functions"]}
        status = {n: f["status"] for n, f in got.items()}
        for name in ("slugify", "total", "toggle", "level", "first", "clamp", "pick"):
            self.assertEqual(status[name], "tested_no_violation", got[name])
        self.assertEqual(status["initial"], "counterexample_confirmed", got["initial"])
        for name, why in (("wait", "async"), ("load", "async"), ("outside", "readFile"), ("over", "type of a"), ("Cart.add", "method of Cart")):
            self.assertEqual(status[name], "unsupported", got[name])
            self.assertIn(why, got[name]["reason"])
        self.assertNotIn("fake", got)

    def test_what_runs_when_the_file_is_loaded_counts(self):
        for change in ("total.f = () => 1;", "table.push(4);", "fill();", "Array.prototype.at = () => 1;", "const n = fill();"):
            text = "const table = [];\nfunction fill() { table.push(1); return 1; }\nexport function total(n: number): number { return table.length + n; }\n%s\n" % change
            self.assertIn(change, js.File(text).needed("total"), change)
        text = "const table = [];\nexport function total(n: number): number { return n; }\ntable.push(4);\nserver.listen(3);\n"
        self.assertNotIn("listen", js.File(text).needed("total"))

    def test_plain_javascript(self):
        text = ("const fs = require('fs');\n/** @param {number[]} xs\n * @param {number} [k] */\nfunction mean(xs, k = 1) { return xs.reduce((a, b) => a + b) / k; }\n"
                "function bare(q) { return q; }\nmodule.exports = { mean };\nif (require.main === module) { console.log(fs.readFileSync(process.argv[2])); }\n")
        J = langtest.LANGUAGES["javascript"]
        self.assertIn("empty array", langtest.test(J, text, "mean", {})["failure"]["outcome"])
        self.assertIn("no type is given for q", langtest.test(J, text, "bare", {})["skipped"])

    def test_contracts_over_objects(self):
        text = "type P = { a: number; b?: number };\nexport function f(p: P): P { return { a: p.a + 1 }; }\n"
        held = langtest.test(TS, text, "f", {"ensures": ["result.a == p.a + 1"]})
        self.assertEqual((held["failure"], held["unread"]), (None, []))
        self.assertTrue(langtest.test(TS, text, "f", {"ensures": ["result.a == p.a"]})["failure"])
        # a clause about a field that is never there has no value: it is not counted as held
        self.assertTrue(langtest.test(TS, text, "f", {"ensures": ["result.c > 0"]})["unread"])
        text = "export function g(n: number): number | null { return null; }\n"
        self.assertTrue(langtest.test(TS, text, "g", {"ensures": ["result >= 0"]})["unread"])

    def test_errors_thrown_on_purpose(self):
        text = "export function f(n: number): number { if (n < 0) throw new RangeError('n'); if (n === 7) throw TypeError('seven'); return n; }\n"
        self.assertIsNone(langtest.test(TS, text, "f", {})["failure"])
        text = "class Bad extends TypeError { }\nexport function f(n: number): number { if (n < 0) throw new Bad('n'); return n; }\n"
        self.assertIsNone(langtest.test(TS, text, "f", {})["failure"])
        for body in ("(null as any).x", "[1][n].toFixed()", "new Array(-1).length", "missing + n"):       # the engine's own errors
            text = "export function f(n: number): number { return %s; }\n" % body
            self.assertEqual(langtest.test(TS, text, "f", {})["failure"]["clause"], None, body)

    def test_raises_clauses(self):
        text = "export function f(n: number): number { if (n < 0) throw new RangeError('n'); return n; }\n"
        good = langtest.test(TS, text, "f", {"raises": {"RangeError": "n < 0"}})
        self.assertEqual((good["failure"], good["unread"]), (None, []))
        early = langtest.test(TS, text, "f", {"raises": {"RangeError": "n < -5"}})["failure"]
        self.assertEqual((early["clause"], early["outcome"]), ("raises RangeError: n < -5", "RangeError: n"))
        late = langtest.test(TS, text, "f", {"raises": {"RangeError": "n < 5"}})["failure"]
        self.assertTrue(late["outcome"].startswith("returns "), late)
        self.assertTrue(langtest.test(TS, text, "f", {"raises": {"RangeError": "a bad n"}})["unread"])

    def test_clauses_as_javascript_writes_them(self):
        text = "export function f(xs: number[], n: number): number[] { return xs.slice(0, n); }\n"
        spec = {"requires": ["n >= 0 && n !== 3"], "ensures": ["result.length === xs.length || result.length === n", "n < 1 || sum(old(xs)) == sum(xs)"]}
        got = langtest.test(TS, text, "f", spec)
        self.assertEqual((got["failure"], got["unread"]), (None, []))
        self.assertTrue(langtest.test(TS, text, "f", {"ensures": ["sum(result) === sum(xs)"]})["failure"])

    def test_an_imported_name_is_never_a_failure(self):
        head = "import { LIMIT, type Kind } from './x';\nimport helper from './h';\n"
        for body in ("return n > 0 ? n : LIMIT;", "return n < LIMIT ? 1 : 0;", "const o = { a: LIMIT }; return o.a;", "try { return LIMIT; } catch { return 0; }",
                     "return helper(n);", "return `${LIMIT}`.length;", "return n | LIMIT;"):
            got = langtest.test(TS, head + "export function f(n: number): number { %s }\n" % body, "f", {})
            self.assertIn("which is imported", got.get("skipped", ""), (body, got))
        got = langtest.test(TS, head + "export function f(n: number): number { const k: Kind | null = null; return n; }\n", "f", {})
        self.assertEqual(got.get("ran"), 200, got)

    def test_an_input_that_uses_up_the_memory_or_the_time(self):
        text = "export function f(n: number): number { const a = []; while (n === 2147483647) a.push(new Array(1000).fill(n)); return n; }\n"
        got = langtest.test(TS, text, "f", {"ensures": ["result == n"]})
        self.assertEqual((got.get("failure"), got.get("ran")), (None, 200), got)
        self.assertGreaterEqual(got["big"], 1)
        text = "export function f(n: number): number { while (n !== 0) { } return n; }\n"
        got = langtest.run_cases(TS, text, "f", {}, 5, 1, None)
        self.assertIn("did not finish in 15 seconds, with n=", got["skipped"])

    def test_a_function_that_needs_an_object(self):
        got = langtest.test(TS, "export function f() { return this.a.b; }\n", "f", {})
        self.assertIn("this", got["skipped"])

    def test_thrown_on_purpose_is_told(self):
        text = "export function host(u: string): string { return new URL(u).host; }\nexport function g(s: string): number { return JSON.parse(s).a; }\n"
        got = langtest.test(TS, text, "host", {})
        self.assertEqual((got["failure"], got["threw"]["error"]), (None, "TypeError: Invalid URL"))
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "a.ts"), "w") as fh:
                fh.write(text)
            said = project.check_file(d, "a.ts", fresh=True, backend="tested")["functions"][0]["reason"]
        self.assertIn("it threw an error that the code or a library raises on purpose (TypeError: Invalid URL", said)

    def test_a_template_with_a_regular_expression(self):
        text = "export function q(s: string): string { return `\"${s.replace(/\"/g, '\"\"')}\" ${`${s}`}`; }\n"
        self.assertEqual(langtest.test(TS, text, "q", {"ensures": ["len(result) >= len(s) + 2"]})["failure"], None)


class Types(unittest.TestCase):
    def test_values_of_declared_types(self):
        file, rng = js.File(FILE), random.Random(1)
        basic = lambda k: {"int": 7, "bool": True, "str": "x"}[k]
        for t, good in (("Record<string, number>", lambda v: all(x == 7 for x in v.values())),
                        ("Record<'a' | 'b', number>", lambda v: v == {"a": 7, "b": 7}),
                        ("[number, string]", lambda v: v == [7, "x"]),
                        ("Level", lambda v: v in (0, 5, 6)),
                        ("ReadonlyArray<Partial<Item>>", lambda v: all(set(x) <= {"name", "price", "qty"} for x in v)),
                        ("Map<string, number[]>", lambda v: isinstance(v, js.Lookup)),
                        ("Order", lambda v: set(v) == {"id", "items", "note"} and v["note"] in ("x", None))):
            tree = file.tree(t)
            self.assertIsNotNone(tree, t)
            for _ in range(30):
                self.assertTrue(good(js.make(tree, rng, basic)), t)
        for t in ("Other", "(n: number) => number", "Date", "Promise<number>", "{ f(): void }", "keyof Item", "any"):
            self.assertIsNone(file.tree(t), t)

    def test_tokens(self):
        for text in ("a / b / c", "x = /[/]\\/'/g.test(s)", "`a${`b${c}`}d` + 1", "return /x/", "1_000 .5 0xff 3n"):
            self.assertEqual("".join(t[1] for t in js.tokens(text)).replace(" ", ""), text.replace(" ", ""))
        self.assertEqual(js.declared_names(js.tokens("a = b < c, d: Map<string, number> = new Map<string, number>(), {e, f: g} = h, i;")),
                         ["a", "d", "e", "f", "g", "i"])
        for text in ("(", "'a", "/* x", "a ]"):
            with self.assertRaises(js.Unclear):
                js.tokens(text)


class EveryFunctionIsNamed(unittest.TestCase):
    FILES = {
        "o.c": ("char *dup(const char *s) { return 0; }\nint f(int a) { return a; }\n", {"dup", "f"}),
        "o.rs": ("pub struct Q { n: i32 }\nimpl Q { pub fn n(&self) -> i32 { self.n } }\npub fn n(x: i32) -> i32 { x }\n"
                 "#[cfg(test)]\nmod tests {\n    #[test]\n    fn works() { }\n}\n", {"Q::n", "n"}),
        "O.java": ("public class O {\n  int n;\n  O() { n = 1; }\n  static int f(int a) { return a; }\n  interface S { default int two() { return 2; } }\n}\n",
                   {"O", "f", "S.two"}),
        "o.cpp": ("template <class T> T mx(T a, T b) { return a > b ? a : b; }\nint f(int a) { return a; }\n", {"mx", "f"}),
    }

    def test_none_is_left_out(self):
        for name, (text, names) in self.FILES.items():
            with self.subTest(name), tempfile.TemporaryDirectory() as d:
                with open(os.path.join(d, name), "w") as fh:
                    fh.write(text)
                got = project.check_file(d, name, fresh=True, backend="traced")["functions"]
                self.assertEqual({f["name"] for f in got}, names)
                self.assertEqual(len(got), len(names))
                self.assertTrue(all(f["status"] != "unsupported" or f["reason"] for f in got))

    def test_two_functions_never_share_a_name(self):
        from ap.engine import left_out
        text = "class A { int g(int a) { return a; } }; class B { int g(int a) { return 1 / a; } };\nint g(int a) { return a; }\n"
        got = [f["name"] for f in left_out.missing(text, "cpp", [{"name": "g", "line": 2}])]
        self.assertEqual(sorted(got), ["A.g", "B.g"])

    def test_a_change_of_the_languages_own_objects_is_never_left_out(self):
        f = "\nexport function f(x: number): number { return Math.max(x, 1); }\n"
        for change in ("const M: any = Math; M['max'] = () => 0;", "Math.max = () => 0;", "(Math as any)['max'] = () => 0;",
                       "function init() { Math.max = () => 0; }\ninit();", "function patch(o: any) { o.max = () => 0; }\npatch(Math);",
                       "const box = {m: Math};\nbox.m.max = () => 0;", "const done = (Math.max = () => 0);", "globalThis.Math = {max: () => 0} as any;",
                       "const w: any = globalThis; w.Math = 3;", "[1].forEach(() => { const m: any = Math; m.max = () => 0; });",
                       "for (const o of [Math as any]) o.max = () => 0;", "Object.assign(Math, {max: () => 0});", "class A { static x = (Math.max = () => 0); }",
                       "let {max} = Math; const N: any = Math; N.max = () => 0;", "delete (Math as any).max;", "type number = string;",
                       "(Number as any)['prototype'].toFixed = () => '';", "const z: any = [].constructor; z.x = 1; z.prototype.map = () => 0;"):
            got = langtest.test(TS, change + f, "f", {"ensures": ["result >= 1"]}, wanted=30)
            self.assertTrue(got.get("skipped") or got.get("failure"), (change, got))
        for harmless in ("const LOW = Math.min(3, 4);", "const seen = new Map<string, number>(); seen.set('a', 1);", "const cache: Record<string, number> = {}; cache['a'] = 1;",
                         "const o = {Math: 1};", "function never(n: number): number { return n; }", "const unknown = 3;", "class Foo extends Error {}", "function toDate(d: Date): Date { return new Date(d); }"):
            got = langtest.test(TS, harmless + f, "f", {"ensures": ["result >= 1"]}, wanted=30)
            self.assertEqual((got.get("failure"), got.get("ran")), (None, 30), (harmless, got))


if __name__ == "__main__":
    unittest.main()
