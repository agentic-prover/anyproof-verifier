import asyncio
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import automatic, contract_harness, contracts, infrastructure, units
from ap.core import Project
from ap.frontends import adapters

DEDUPE = '''def dedupe(items: list[str]) -> list[str]:
    """Remove duplicates, keeping first occurrences in order."""
    seen = set()
    out = []
    for item in items:
        if item not in seen:
            seen.add(item)
            out.append(item)
    return out
'''
SAMPLES = {
    "a.ts": (
        "// brace { in a comment\nexport function unique<T>(xs: T[]): T[] { return xs; }\n"
        "const add = (a: number, b: number): number => { return a + b; };\n"
        'class Stack<T> {\n  push(x: T): void { this.items.push(x); }\n'
        '  pop(): T { if (!this.n) { throw new Error("empty {"); } return this.items.pop()!; }\n}\n'
        "if (x) { run(); }\n",
        ["unique", "add", "Stack.push", "Stack.pop"],
    ),
    "a.go": (
        "package main\ntype S struct { a int }\n"
        "func (s *S) Get(k string) (int, error) { return 0, nil }\n"
        "func Max(a, b int) int { if a > b { return a }; return b }\n",
        ["S.Get", "Max"],
    ),
    "a.rs": (
        "impl<'a> Display for Wallet<'a> {\n    fn fmt(&self, f: &mut F) -> R { write!(f, \"{}\", 1) }\n}\n"
        "pub fn clamp<T: Ord>(x: T, lo: T) -> T where T: Copy { let c = 'x'; if x < lo { lo } else { x } }\n",
        ["Wallet.fmt", "clamp"],
    ),
    "a.c": (
        "#include <stdlib.h>\nstatic int *dup(const int *a, size_t n) { int *p = malloc(n); "
        "for (size_t i=0;i<n;i++){p[i]=a[i];} return p; }\nint main(void) { return 0; }\n",
        ["dup", "main"],
    ),
    "A.java": (
        "public class A { @Override public int size() { return n; } "
        "private static <T> List<T> rev(List<T> a) throws IOException { return a; } }\n",
        ["A.size", "A.rev"],
    ),
    "a.rb": ("def area(w, h)\n  w * h\nend\n\nclass A\n  def ok?\n    true\n  end\nend\n", ["area", "ok?"]),
    "a.sh": ('#!/bin/sh\nbackup() {\n  cp "$1" "$1.bak"\n}\nbackup x\n', ["backup"]),
    "query.sql": ("SELECT 1;\n", ["<file>"]),
    "Makefile": ("all:\n\tcc x.c\n", ["<file>"]),
}


class Contracts(unittest.TestCase):
    def setUp(self):
        t = tempfile.TemporaryDirectory(prefix="anyproof contracts ")
        self.addCleanup(t.cleanup)
        base = Path(t.name).resolve()
        self.root = base / "project"
        self.root.mkdir()
        self.cache = base / "cache"
        self.db = Project(self.root, adapters())
        ctx = patch.dict(
            os.environ,
            dict(ANYPROOF_HOME=str(self.cache), CLAUDE_PROJECT_DIR=str(self.root)),
        )
        ctx.start()
        self.addCleanup(ctx.stop)
        self.fire("SessionStart")

    def fire(self, kind, tool="Write", path="f.py", **kw):
        event = dict(
            cwd=str(self.root),
            session_id="c",
            hook_event_name=kind,
            tool_name=tool,
            tool_input=dict(file_path=path),
            **kw,
        )
        return automatic.handle(self.db, event)

    def cli(self, *args):
        return subprocess.run(
            [sys.executable, "-I", str(ROOT / "anyproof.py"), *args],
            capture_output=True,
            text=True,
            cwd=self.root,
        )

    def test_units_any_language(self):
        for name, (text, expected) in SAMPLES.items():
            _, found = units.extract(name, text.encode())
            self.assertEqual([u["name"] for u in found], expected, name)
        _, found = units.extract("blob.xyz", b"\xff\xfe\x00binary")
        self.assertEqual(found[0]["name"], "<file>")

    def test_python_facts(self):
        src = (
            "class Acc:\n    def deposit(self, n: int):\n        assert n > 0\n        self.balance += n\n"
            "def helper(xs):\n    if not xs:\n        raise ValueError('empty')\n    xs.append(1)\n    print(xs)\n"
        )
        _, found = units.extract("m.py", src.encode())
        facts = {u["name"]: [d["kind"] + ": " + d["text"] for d in u["derived"]] for u in found}
        self.assertIn("asserts: n > 0", facts["Acc.deposit"])
        self.assertIn("effects: writes state self.balance", facts["Acc.deposit"])
        self.assertIn("raises: ValueError when not xs", facts["helper"])
        self.assertIn("effects: mutates parameter xs", facts["helper"])
        # Formatting and comments do not change a unit; a callee edit does.
        a = units.extract("m.py", b"def f(x):\n    return g(x)\ndef g(x):\n    return x\n")[1]
        b = units.extract("m.py", b"def f(x):\n    # note\n    return g( x )\ndef g(x):\n    return x\n")[1]
        c = units.extract("m.py", b"def f(x):\n    return g(x)\ndef g(x):\n    return x + 1\n")[1]
        self.assertEqual(a[0]["fingerprint"], b[0]["fingerprint"])
        self.assertNotEqual(a[0]["fingerprint"], c[0]["fingerprint"])
        self.assertEqual(a[0]["body_sha256"], c[0]["body_sha256"])

    def test_standalone_followup(self):
        for state in ("unchecked", "stale", "refuted"):
            gaps = ["Contracts with open units", {"x.py": {"f": state}}]
            result = automatic.response("Stop", [gaps], True)
            self.assertNotIn("Even if a standalone check passed", result["reason"])
            self.assertIn("each unsaved eligible claim", result["reason"])
            self.assertIn("Never save during read-only reviews", result["reason"])
        gaps = ["Contracts with open units", {"x.py": {"f": "unspecified"}}]
        result = automatic.response("Stop", ["x" * 5500, gaps], True)
        self.assertIn("Even if a standalone check passed", result["reason"])
        self.assertIn("verification_work", result["reason"])

    def test_hook_drafts_contract_for_every_file(self):
        for name, (text, expected) in SAMPLES.items():
            (self.root / name).write_text(text)
        (self.root / "notes.md").write_text("# notes")
        (self.root / "tests").mkdir()
        (self.root / "tests/test_a.py").write_text("def test_a():\n    assert True\n")
        out = str(self.fire("PostToolUse", "Bash"))
        self.assertIn("unspecified: unique, add, Stack.push, Stack.pop", out)
        self.assertEqual(sorted(contracts.paths(self.db)), sorted(SAMPLES))
        work = {r["path"]: r for r in automatic.work(self.db, 100)["items"]}
        self.assertFalse(work["notes.md"]["attention"])
        self.assertNotIn("contract", work["tests/test_a.py"])
        stop = self.fire("Stop")
        self.assertEqual(stop["decision"], "block")
        self.assertIn("Contracts with open units", stop["reason"])
        self.assertIn("Even if a standalone check passed", stop["reason"])
        self.assertNotIn("If already checked", stop["reason"])
        self.assertIsNone(self.fire("Stop"))
        with patch.dict(os.environ, dict(ANYPROOF_CONTRACTS="off")):
            (self.root / "late.go").write_text("func F() int { return 1 }\n")
            self.fire("PostToolUse", "Write", "late.go")
        self.assertNotIn("late.go", contracts.paths(self.db))

    def test_recipe_scope(self):
        from ap import planner, bindings
        source = self.root / "f.py"
        source.write_text("def same(n: int) -> int:\n    return n\n")
        contracts.specify(self.db, "f.py", "same", requires=["n >= 0"], ensures=["result >= 0"])
        made = contract_harness.build(self.db, "f.py", "same")
        tool = "recipe:contract_same"
        plan = planner.plan(self.db, "f.py", tool=tool)
        original = (self.root / made["recipe"]).read_bytes()
        self.assertIn("pre: n >= 0", (self.root / made["harness"]).read_text())
        contracts.drop(self.db, "f.py", "same", "c1")
        with self.assertRaisesRegex(ValueError, "scope changed"):
            bindings.binding(self.db, "f.py", tool)
        self.assertEqual(contracts.bind(self.db, plan, "tests_passed", tool, ["c2"]), [])
        self.assertEqual((self.root / made["recipe"]).read_bytes(), original)
        self.assertNotEqual(contracts.state(contracts.load(self.db, "f.py")["units"]["same"]), "checked")
        new = contract_harness.build(self.db, "f.py", "same")
        self.assertNotEqual(new["plan"]["plan_id"], plan["plan_id"])
        self.assertNotIn("pre: n >= 0", (self.root / new["harness"]).read_text())

    def test_native_recipe_scope(self):
        from ap import planner
        source = self.root / "f.py"
        source.write_text(DEDUPE)
        contracts.specify(self.db, "f.py", "dedupe", ensures=["keeps first occurrences"])
        sha = contracts.load(self.db, "f.py")["sha256"]
        made = infrastructure.create(self.db, "f.py", "dedupe", "first", sha, "first", "py",
                                     "pass", ["python-plugin", "{harness}"], "test", "ok", clauses=["c1"])
        recipe = self.root / made["recipe"]
        tool = "recipe:first"
        source.write_text(DEDUPE.replace("seen = set()", "seen = set([])"))
        self.assertNotEqual(planner.plan(self.db, "f.py", tool=tool)["plan_id"], made["plan"]["plan_id"])
        record = contracts.load(self.db, "f.py")
        record["units"]["dedupe"]["clauses"][0]["text"] = "keeps last occurrences"
        contracts.store(self.db, record)
        with self.assertRaisesRegex(ValueError, "scope changed"):
            planner.plan(self.db, "f.py", tool=tool)
        data = json.loads(recipe.read_text())
        del data["contract_scope"]
        recipe.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, "scope changed"):
            planner.plan(self.db, "f.py", tool=tool)

    def test_conflicting_recipe_results(self):
        from ap import recipes
        step = dict(tool="recipe:test", kind="test", argv=["test"], pass_marker="ok",
                    generated=True, clauses=["c1", "c2"])
        for output, expected in [("AP-CLAUSE c1 fail\nok\n", "command_failed"),
                                 ("AP-CLAUSE c1 pass\nok\n", "review_required"),
                                 ("AP-CLAUSE c1 pass\nAP-CLAUSE c2 pass\nok\n", "tests_passed")]:
            def run(*args, **kwargs):
                kwargs["stdout"].write(output.encode())
                return subprocess.CompletedProcess(args, 0)
            with patch.object(subprocess, "run", side_effect=run):
                result = recipes.execute(self.db, {"claim": "first"}, step)
                self.assertEqual(result["status"], expected)

    def test_lifecycle(self):
        p = self.root / "f.py"
        p.write_text(DEDUPE + "\ndef tiny():\n    return 1\n")
        self.fire("PostToolUse")
        c, _ = contracts.refresh(self.db, "f.py")
        sha = c["sha256"]
        with self.assertRaises(ValueError):
            contracts.specify(self.db, "f.py", "dedupe", "stale", ensures=["x"])
        with self.assertRaises(ValueError):
            contracts.waive(self.db, "f.py", ["tiny"], "no")
        r = contracts.specify(
            self.db, "f.py", "dedupe", sha, ensures=["len(set(result)) == len(result)"],
            effects=["does not modify items"],
        )
        self.assertEqual(r["contract"]["state"], "unchecked")
        contracts.specify(self.db, "f.py", "dedupe", sha, ensures=["len(set(result)) == len(result)"])
        c = contracts.load(self.db, "f.py")
        self.assertEqual([x["id"] for x in c["units"]["dedupe"]["clauses"]], ["c1", "c2"])
        with self.assertRaises(ValueError):
            contracts.waive(self.db, "f.py", ["dedupe"], "it has clauses already")
        contracts.waive(self.db, "f.py", ["tiny"], "constant accessor with no behaviour")
        self.assertEqual(contracts.open_units(contracts.load(self.db, "f.py")), {"dedupe": "unchecked"})
        plan = dict(path="f.py", sha256=sha, symbol="dedupe", claim="len(set(result)) == len(result)")
        self.assertEqual(contracts.bind(self.db, plan, "tests_passed", "recipe:x"), ["c1"])
        plan["steps"] = [dict(tool="recipe:x", clauses=["c2"],
                              contract_scope=contracts.recipe_scope(c["units"]["dedupe"], ["c2"]))]
        self.assertEqual(contracts.bind(self.db, plan, "tests_passed", "recipe:x", ["c2"]), ["c2"])
        self.assertEqual(contracts.state(contracts.load(self.db, "f.py")["units"]["dedupe"]), "checked")
        self.assertEqual(self.cli("contracts").returncode, 0)
        # An edit keeps the clauses, makes the evidence stale, reports drift and cancels the waiver.
        p.write_text(DEDUPE.replace("    seen = set()", "    items.sort()\n    seen = set()") + "\ndef tiny():\n    return 2\n")
        out = str(self.fire("PostToolUse", "Edit"))
        self.assertIn("stale: dedupe", out)
        self.assertIn("+ effects: mutates parameter items", out)
        self.assertIn("unspecified: tiny", out)
        self.assertEqual(self.cli("contracts").returncode, 2)
        # Deleting a specified unit is reported, and its clauses return with it.
        p.write_text("def tiny():\n    return 2\n")
        self.assertIn("removed units still carry clauses: dedupe", str(self.fire("PostToolUse", "Edit")))
        p.write_text(DEDUPE)
        self.fire("PostToolUse", "Edit")
        c = contracts.load(self.db, "f.py")
        self.assertEqual(len(c["units"]["dedupe"]["clauses"]), 2)
        self.assertNotIn("removed", c)
        self.assertIn("@ensures len(set(result)) == len(result)", self.cli("contract", "f.py", "--render").stdout)
        self.assertEqual(self.cli("contract", "f.py", "--drop", "dedupe", "c2").returncode, 0)
        self.assertEqual(len(contracts.load(self.db, "f.py")["units"]["dedupe"]["clauses"]), 1)

    def test_integer_clause_checked_at_once(self):
        (self.root / "m.py").write_text("def bump(a):\n    return a + 2\n")
        self.fire("PostToolUse", "Write", "m.py")
        sha = contracts.load(self.db, "m.py")["sha256"]
        r = contracts.specify(self.db, "m.py", "bump", sha, ensures=["result == arg0 + 2"])
        self.assertEqual(r["contract"]["state"], "checked")
        automatic.settle(self.db, "m.py")
        self.assertIsNone(self.fire("Stop"))
        r = contracts.specify(self.db, "m.py", "bump", sha, ensures=["result == arg0 + 3"])
        self.assertEqual(r["contract"]["state"], "refuted")
        self.assertEqual(self.cli("contract", "m.py").returncode, 3)

    def test_check_claim_becomes_clause(self):
        p = self.root / "rows.newtype"
        p.write_text("blue,green,blue")
        self.fire("PostToolUse", "Write", p.name)
        sha = contracts.load(self.db, p.name)["sha256"]
        made = infrastructure.create(
            self.db, p.name, "row", "first equals last", sha, "ends", "py",
            "import sys\nfrom pathlib import Path\nr=Path(sys.argv[1]).read_text().split(',')\n"
            "sys.exit(1) if r[0]!=r[-1] else print('ok ends')\n",
            ["python-plugin", "-I", "{harness}", "{source}"], "test", "ok ends",
        )
        self.assertEqual(json.loads((self.root / made["recipe"]).read_text())["clauses"], ["c1"])
        with self.assertRaises(ValueError):
            infrastructure.create(
                self.db, p.name, "row", "other", sha, "more", "py", "pass",
                ["python-plugin", "{harness}"], "test", "ok", None, ["c9"],
            )
        self.assertEqual(self.cli("auto", p.name, "--tool", "recipe:ends").returncode, 4)
        unit = contracts.load(self.db, p.name)["units"]["<file>"]
        self.assertEqual(contracts.state(unit), "checked")
        p.write_text("a,b,c")
        self.fire("PostToolUse", "Edit", p.name)
        self.assertEqual(self.cli("auto", p.name, "--tool", "recipe:ends").returncode, 2)
        self.assertEqual(contracts.state(contracts.load(self.db, p.name)["units"]["<file>"]), "failing")

    @unittest.skipUnless(importlib.util.find_spec("crosshair"), "CrossHair not installed")
    def test_generated_python_check(self):
        p = self.root / "f.py"
        p.write_text(
            DEDUPE + "\ndef clamp(x: int, lo: int, hi: int) -> int:\n    if lo > hi:\n"
            "        raise ValueError('empty')\n    return max(lo, min(x, hi))\n"
        )
        self.fire("PostToolUse")
        sha = contracts.load(self.db, "f.py")["sha256"]
        contracts.specify(
            self.db, "f.py", "clamp", sha, requires=["lo <= hi"], ensures=["lo <= result <= hi"],
            raises=["ValueError when lo > hi"],
        )
        contracts.specify(
            self.db, "f.py", "dedupe", sha,
            ensures=[
                "len(set(result)) == len(result)",
                "all(result.index(a) < result.index(b) for a in result for b in result if items.index(a) < items.index(b))",
                "the output is pleasant to read",
            ],
            effects=["does not modify items"],
        )
        made = contract_harness.build(self.db, "f.py", "clamp", sha)
        self.assertEqual(made["clauses"], ["c2", "c3"])
        self.assertEqual(self.cli("auto", "f.py", "--tool", "recipe:contract_clamp").returncode, 4)
        self.assertEqual(contracts.state(contracts.load(self.db, "f.py")["units"]["clamp"]), "checked")
        made = contract_harness.build(self.db, "f.py", "dedupe", sha)
        self.assertEqual((made["clauses"], made["not_expressible"]), (["c1", "c2", "c4"], ["c3"]))
        self.cli("auto", "f.py", "--tool", "recipe:contract_dedupe")
        view = contracts.view(contracts.load(self.db, "f.py"))["units"]["dedupe"]
        self.assertEqual(view["state"], "unchecked")  # the prose clause still needs evidence
        first = view["clauses"][0]
        self.assertEqual(first["note"], "Not confirmed.")
        self.assertTrue(first["evidence"].startswith("review_required"))
        # A version that sorts its argument in place breaks order and the frame clause only.
        p.write_text(p.read_text().replace(
            "    seen = set()\n    out = []\n    for item in items:\n        if item not in seen:\n"
            "            seen.add(item)\n            out.append(item)\n    return out\n",
            "    items.sort()\n    return sorted(set(items))\n",
        ))
        self.fire("PostToolUse", "Edit")
        self.assertEqual(self.cli("auto", "f.py", "--tool", "recipe:contract_dedupe").returncode, 2)
        rows = {c["id"]: c["evidence"] for c in contracts.view(contracts.load(self.db, "f.py"))["units"]["dedupe"]["clauses"]}
        self.assertTrue(rows["c1"].startswith("review_required"))
        self.assertTrue(rows["c2"].startswith("refuted"))
        self.assertTrue(rows["c4"].startswith("refuted"))
        self.assertEqual(self.cli("contracts").returncode, 3)
        (self.root / ".anyproof/harnesses/contract_clamp.py").write_text("# mine\n")
        with self.assertRaises(ValueError):
            contract_harness.build(self.db, "f.py", "clamp")

    def test_neutral_interface(self):
        cases = {
            "a.py": ("class K:\n    def m(self, x: int, *rest: str) -> list[str] | None:\n        return None\n", "K.m(x: int, rest: list<text>) -> optional<list<text>>"),
            "a.go": ("package p\nfunc Clamp(v, lo, hi int) int { return v }\n", "Clamp(v: int, lo: int, hi: int) -> int"),
            "a.ts": ("export function unique<T>(xs: T[], n?: number): T[] { return xs; }\n", "unique(xs: list<T>, n: optional<number>) -> list<T>"),
            "a.rs": ("pub fn top(v: &Vec<i32>, k: usize) -> Option<i32> { None }\n", "top(v: list<int>, k: int) -> optional<int>"),
            "A.java": ("class A { public static List<String> names(Map<String,Integer> m, int[] ks) throws E { return null; } }\n", "A.names(m: map<text, int>, ks: list<int>) -> list<text>"),
            "a.c": ("static unsigned int sum(const int *xs, size_t n) { return n; }\n", "sum(xs: int, n: int) -> int"),
        }
        for name, (text, want) in cases.items():
            _, found = units.extract(name, text.encode())
            self.assertEqual(found[0]["interface"]["text"], want, name)

    def test_contracts_compose_across_files(self):
        (self.root / "util.go").write_text("package util\n\nfunc Clamp(v, lo, hi int) int {\n\tif v < lo {\n\t\treturn lo\n\t}\n\treturn v\n}\n")
        (self.root / "main.go").write_text("package util\n\nfunc Percent(v int) int { return Clamp(v, 0, 100) }\n")
        (self.root / "other.py").write_text("def Clamp(x):\n    return x\n\ndef get(d, k):\n    return d[k]\n")
        (self.root / "store.py").write_text("class Store:\n    def get(self, k: str) -> int:\n        return 0\n")
        for n in ("util.go", "main.go", "other.py", "store.py"):
            contracts.refresh(self.db, n)
        contracts.specify(self.db, "store.py", "Store.get", ensures=["result >= 0"])
        r = contracts.specify(self.db, "util.go", "Clamp", requires=["lo <= hi"], ensures=["lo <= result <= hi"])
        self.assertEqual(r["notes"], ["callers to recheck, their evidence is now stale: main.go:Percent"])
        c = contracts.load(self.db, "main.go")
        use = contracts.view(c)["units"]["Percent"]["uses"][0]
        self.assertEqual((use["unit"], use["path"], use["this_caller_must_establish"]), ("Clamp", "util.go", ["lo <= hi"]))
        self.assertIn("stated_but_not_checked", use)
        # A same-named function elsewhere and an unrelated method are not linked.
        other = contracts.load(self.db, "other.py")
        self.assertNotIn("uses", other["units"]["get"])
        # Evidence for the caller stops being current when a precondition is added.
        contracts.specify(self.db, "main.go", "Percent", ensures=["0 <= result <= 100"])
        c = contracts.load(self.db, "main.go")
        u = c["units"]["Percent"]
        contracts.attach(u, u["clauses"][0], "tests_passed", "manual")
        contracts.store(self.db, c)
        self.assertEqual(contracts.state(contracts.load(self.db, "main.go")["units"]["Percent"]), "checked")
        contracts.specify(self.db, "util.go", "Clamp", ensures=["result == v or result == lo or result == hi"])
        self.assertEqual(contracts.state(contracts.load(self.db, "main.go")["units"]["Percent"]), "checked")
        contracts.specify(self.db, "util.go", "Clamp", requires=["hi < 1000000"], ensures=["lo <= result <= hi"])
        self.assertEqual(contracts.state(contracts.load(self.db, "main.go")["units"]["Percent"]), "stale")
        # Changing the used code itself also ends the caller's evidence.
        c = contracts.load(self.db, "main.go")
        u = c["units"]["Percent"]
        contracts.attach(u, u["clauses"][0], "tests_passed", "manual")
        contracts.store(self.db, c)
        (self.root / "util.go").write_text("package util\n\nfunc Clamp(v, lo, hi int) int {\n\treturn v\n}\n")
        out = json.dumps(self.fire("PostToolUse", path="util.go"))
        self.assertIn("their evidence is now stale, recheck them: main.go:Percent", out)
        self.assertEqual(contracts.state(contracts.load(self.db, "main.go")["units"]["Percent"]), "stale")
        # The hook tells an editing agent what the used code demands.
        (self.root / "main.go").write_text("package util\n\nfunc Percent(v int) int { return Clamp(v, 0, 99+1) }\n")
        out = json.dumps(self.fire("PostToolUse", path="main.go"))
        self.assertIn("Percent uses contracted Clamp (util.go, unchecked); this caller must establish: lo <= hi; hi < 1000000", out)
        # Lookup and the published catalogue serve users of the code.
        found = contracts.lookup(self.db, "Clamp")["matches"]
        self.assertEqual([(m["path"], bool(m["guarantees"])) for m in found], [("util.go", True), ("other.py", False)])
        self.assertEqual(found[0]["interface"], "Clamp(v: int, lo: int, hi: int) -> int")
        self.assertEqual(found[0]["caller_must_establish"], ["lo <= hi", "hi < 1000000"])
        self.assertEqual(len(contracts.lookup(self.db, "util.go:Clamp")["matches"]), 1)
        text = (self.root / ".anyproof/CONTRACTS.md").read_text()
        self.assertIn("### `Clamp(v: int, lo: int, hi: int) -> int`", text)
        self.assertIn("- requires: `lo <= hi` [caller must establish]", text)
        self.assertIn("- relies on: `Clamp` in util.go [unchecked]; must establish `lo <= hi`; `hi < 1000000`", text)
        r = self.cli("use", "Clamp")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(self.cli("use", "nothing_here").returncode, 2)
        self.assertIn("# Proof contracts", self.cli("catalogue").stdout)

    def test_repeated_clause_limit(self):
        (self.root / "calc.js").write_text("function total(x) { return x; }")
        saved, _ = contracts.refresh(self.db, "calc.js")
        args = self.db, "calc.js", "total", saved["sha256"]
        clauses = [f"Preserve input property {i}" for i in range(40)]
        contracts.specify(*args, ensures=clauses)
        contracts.specify(*args, ensures=[clauses[0], clauses[0]])
        current = contracts.load(self.db, "calc.js")["units"]["total"]
        self.assertEqual(len(current["clauses"]), 40)
        before = contracts.file_for(self.db, "calc.js").read_bytes()
        with self.assertRaisesRegex(ValueError, "over 40"):
            contracts.specify(*args, ensures=[clauses[0], "One additional property"])
        self.assertEqual(before, contracts.file_for(self.db, "calc.js").read_bytes())

    def test_compact_proof_response(self):
        from anyproof import proof_response
        args = dict(path="x.py", symbol="f", claim="result == x", requires=[])
        proof = dict(theorem="a" * 50000, theorem_sha256="abc", axioms=["propext"])
        raw = dict(proof=proof, bytecode_proof=proof, status="kernel_checked", scope="exact integers",
                   save_args=args, end_to_end="not established")
        small = proof_response(raw)
        batch = dict(status="partial", results=[raw, dict(status="unchecked", save_args={"x": 0})])
        self.assertEqual(proof_response(batch)["pending_saves"], [args])
        for report in (dict(status="kernel_checked"), dict(status="partial", checked=1),
                       dict(status="all_claims_checked", checked=2)):
            self.assertIn("Read-only", proof_response(report)["next_step"])
        self.assertNotIn("next_step", proof_response(dict(status="kernel_checked", saved=True)))
        self.assertNotIn("next_step", proof_response(dict(status="proof_withheld")))
        self.assertNotIn("pending_saves", proof_response(dict(batch, status="proof_withheld")))
        self.assertEqual(small["save_args"], args)
        self.assertIn("save_contract_proof", small["next_step"])
        self.assertLess(len(json.dumps(small)), 1000)
        self.assertEqual(small["proof"]["axioms"], proof["axioms"])
        self.assertEqual(small["end_to_end"], "not established")
        self.assertEqual(proof_response(raw, True)["proof"]["theorem"], "a" * 50000)
        self.assertNotIn("next_step", proof_response(dict(status="proof_withheld")))

    def test_mcp_contract_tools(self):
        (self.root / "calc.js").write_text("function total(xs) { return xs.reduce((a, b) => a + b, 0); }\n")
        self.fire("PostToolUse", "Write", "calc.js")
        params = StdioServerParameters(
            command=sys.executable,
            args=["-I", str(ROOT / "anyproof.py"), "mcp"],
            cwd=str(self.root),
            env=dict(CLAUDE_PROJECT_DIR=str(self.root), ANYPROOF_HOME=str(self.cache)),
        )

        async def run():
            async with stdio_client(params) as (read, write):
                async with ClientSession(read, write) as client:
                    await client.initialize()

                    async def call(tool, **args):
                        r = await client.call_tool(tool, args)
                        self.assertFalse(r.isError, r.content)
                        return r.structuredContent

                    c = await call("contract", path="calc.js")
                    self.assertEqual(c["summary"], {"unspecified": ["total"]})
                    r = await call(
                        "specify_contract", path="calc.js", symbol="total",
                        expected_sha256=c["sha256"], ensures=["returns the arithmetic sum; 0 for an empty array"],
                    )
                    self.assertEqual(r["contract"]["state"], "unchecked")
                    made = await call(
                        "create_check", path="calc.js", symbol="total", claim="sum", expected_sha256=c["sha256"],
                        name="total", extension="cjs", harness="console.log('ok')", argv=["node", "{harness}"],
                        pass_marker="ok", clauses=["c1"],
                    )
                    self.assertIn("recipe:total", made["plan"]["order"] + [s["tool"] for s in made["plan"]["steps"]])
                    self.assertEqual((await call("contract_status"))["units"], {"unchecked": 1})
                    (self.root / "num.py").write_text("def double(n: int) -> int:\n    return n * 2\n")
                    made = await call(
                        "specify_contract", path="num.py", symbol="double", expected_sha256="",
                        ensures=["result == n + n", "doubles the input", "result % 2 == 0"],
                    )
                    self.assertEqual(made["contract"]["clauses"][0]["assurance"]["certificate"], "checked")
                    self.assertEqual(made["check"]["clauses"], ["c3"])
                    self.assertEqual(made["check"]["run"][2:], ["auto", "num.py", "--tool", "recipe:contract_double"])
                    self.assertTrue((self.root / ".anyproof/harnesses/contract_double.py").is_file())
                    (self.root / "clock.py").write_text(
                        "def bounded(x: int): return x\n"
                        "def tick(x: int):\n    now = bounded(x)\n    return bounded(now + 1)\n")
                    await call("specify_contract", path="clock.py", symbol="bounded",
                               expected_sha256="", requires=["0 <= x < 2"], ensures=["result == x"])
                    tick = await call("specify_contract", path="clock.py", symbol="tick",
                                      expected_sha256="", requires=["0 <= x < 2"], ensures=["result == x + 1"])
                    self.assertEqual(tick["contract"]["state"], "refuted")
                    self.assertIn("bounded(x=2)", tick["next"][0])
                    self.assertNotIn("check", tick)
                    self.assertFalse((self.root / ".anyproof/recipes/contract_tick.json").exists())
                    plan = await call("plan_verification", path="clock.py", symbol="tick")
                    self.assertEqual(plan["status"], "refuted")
                    used = await call("use_contract", symbol="total")
                    self.assertEqual(used["matches"][0]["interface"], "total(xs: any) -> any")
                    bad = await client.call_tool("contract_check", dict(path="calc.js", symbol="total"))
                    self.assertTrue(bad.isError)
                    (self.root / "range_only.py").write_text("def identity(n: int): return n\n")
                    meta = await call("contract", path="range_only.py")
                    target = dict(path="range_only.py", symbol="identity", expected_sha256=meta["sha256"])
                    empty = await client.call_tool("specify_contract", target)
                    self.assertTrue(empty.isError)
                    bounded = await call("specify_contract", **target, requires=["0 <= n <= 128"])
                    self.assertEqual([(c["kind"], c["text"]) for c in bounded["contract"]["clauses"]],
                                     [("requires", "0 <= n <= 128")])

                    (self.root / "Time.java").write_text(
                        "class Time { static int diff(int end, int start) { if (end < start) return 0; return end - start; } }")
                    info = await call("contract", path="Time.java")
                    self.assertEqual(info["intent_examples"]["effects"], ["No side effects"])
                    self.assertEqual(info["intent_examples"]["raises"], ["No exceptions for valid inputs"])
                    self.assertIn("no evidence", info["intent_examples"]["usage"])
                    guide = await call("specify_contract", path="Time.java", symbol="Time.diff",
                                       expected_sha256=info["sha256"], ensures=["result == max(0, end - start)"])
                    self.assertEqual(guide["certify_args"], {"path": "Time.java"})
                    self.assertIn("certify_contract", guide["next_step"])

        asyncio.run(run())


if __name__ == "__main__":
    unittest.main()
