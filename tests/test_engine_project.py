"""The check command: in-source contracts, stored results, backends."""
import json
import shutil
import subprocess
import os
import sys
import tempfile
import unittest
from unittest import mock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap.engine import backends, project

os.environ.setdefault("ANYPROOF_FUNCTION_SECONDS", "900")     # the tests measure answers, not speed

PY = '''# requires: len(xs) > 0
# ensures: result >= xs[0]
def largest(xs: list[int]) -> int:
    best = xs[0]
    for x in xs:
        if x > best:
            best = x
    return best

def last(xs: list[int]) -> int:
    return xs[len(xs) - 1]
'''
JAVA = '''class C {
    // requires: nonnull(a)
    // ensures: forall(i, 0, len(a), a[i] == v)
    static void fill(int[] a, int v) {
        for (int i = 0; i < a.length; i++) a[i] = v;
    }
}
'''


class Check(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name).resolve()

    def tearDown(self):
        self.tmp.cleanup()

    def status(self, report):
        return {f["name"]: f["status"] for f in report["functions"]}

    def test_contracts_in_comments_are_read(self):
        specs = project.source_specs(PY, "python")
        self.assertEqual(specs, {"largest": {"requires": ["len(xs) > 0"], "ensures": ["result >= xs[0]"]}})
        self.assertEqual(project.source_specs(JAVA, "java")["fill"]["requires"], ["nonnull(a)"])
        text = "# raises ValueError: lo > hi\ndef f(lo: int, hi: int) -> int:\n    return lo\n"
        self.assertEqual(project.source_specs(text, "python"), {"f": {"raises": {"raise:ValueError": "lo > hi"}}})

    def test_verdicts_and_reuse(self):
        (self.root / "a.py").write_text(PY)
        (self.root / "C.java").write_text(JAVA)
        first = project.check_paths(self.root, project.discover(self.root, []), jobs=1, backend="cross")
        got = {r["path"]: self.status(r) for r in first}
        self.assertEqual(got["a.py"], {"largest": "model_proved", "last": "counterexample_confirmed"})
        self.assertEqual(got["C.java"], {"fill": "model_proved"})
        self.assertEqual(project.exit_code(first), 3)
        again = project.check_paths(self.root, ["a.py"], jobs=1, backend="cross")[0]
        self.assertTrue(again.get("reused"))
        self.assertEqual(self.status(again), got["a.py"])

    def test_any_change_invalidates_the_stored_result(self):
        (self.root / "a.py").write_text(PY)
        project.check_file(self.root, "a.py", backend="cross")
        for text in (PY + "\n", PY.replace("len(xs) > 0", "len(xs) > 1"), PY.replace("x > best", "x < best")):
            (self.root / "a.py").write_text(text)
            self.assertFalse(project.check_file(self.root, "a.py", backend="cross").get("reused"))
        weak = project.check_file(self.root, "a.py", backend="cross")
        self.assertNotEqual(self.status(weak)["largest"], "model_proved")
        tampered = project.store(self.root, "a.py")
        data = json.loads(tampered.read_text())
        data["functions"][0]["status"] = "model_proved"
        data["key"] = "0" * 64
        tampered.write_text(json.dumps(data))
        self.assertNotEqual(self.status(project.check_file(self.root, "a.py", backend="cross"))["largest"], "model_proved")

    def test_a_bad_contract_is_reported_not_ignored(self):
        (self.root / "a.py").write_text("# ensures: result >>> 3\ndef f(x: int) -> int:\n    return x\n")
        self.assertEqual(self.status(project.check_file(self.root, "a.py", backend="cross")), {"f": "invalid_specification"})

    def test_strict_exit_code(self):
        (self.root / "a.py").write_text("def f(x):\n    yield x\n")
        reports = project.check_paths(self.root, ["a.py"], jobs=1, backend="cross")
        self.assertEqual(project.exit_code(reports), 0)
        self.assertEqual(project.exit_code(reports, strict=True), 2)

    def test_skipped_folders(self):
        for d in ("node_modules", ".venv", "src"):
            (self.root / d).mkdir()
            (self.root / d / "m.py").write_text("x = 1\n")
        self.assertEqual(project.discover(self.root, []), ["src/m.py"])


class Backends(unittest.TestCase):
    def test_registry_reports_every_backend(self):
        rows = {r["backend"]: r for r in backends.doctor()}
        self.assertLessEqual({"cbmc", "frama-c-wp", "kani", "verus", "openjml"}, set(rows))
        for r in rows.values():
            self.assertTrue(r["trust"])
            if not r["installed"]:
                self.assertFalse(r["used"])

    @unittest.skipUnless(shutil.which("cbmc"), "cbmc is not installed")
    def test_bounded_backend_never_yields_a_proof(self):
        text = ('struct P { struct P *next; int x; };\n'
                'int sum(struct P *p) { return p->next->x; }\n'
                'int pick(struct P p) { return p.next ? 1 : 0; }\n')
        with tempfile.TemporaryDirectory() as d:
            Path(d, "s.c").write_text(text)
            auto = project.check_file(d, "s.c", backend="cbmc")
            only = project.check_file(d, "s.c", backend="engine")
        self.assertEqual({f["status"] for f in only["functions"]}, {"unsupported"})
        got = {f["name"]: f for f in auto["functions"]}
        self.assertEqual(got["pick"]["status"], "bounded_no_violation")
        self.assertEqual(got["pick"]["engine_status"], "unsupported")
        self.assertEqual(got["sum"]["status"], "potential_counterexample")
        for f in auto["functions"]:
            self.assertNotIn(f["status"], ("model_proved", "tool_proved", "counterexample_confirmed"))
            self.assertEqual(f["backend"]["method"], "bounded")

    @unittest.skipUnless(shutil.which("cbmc"), "cbmc is not installed")
    def test_contract_is_never_dropped_when_delegating(self):
        text = '// requires: p != 0\nstruct P { int x; };\nint get(struct P *p) { return p->x; }\n'
        text = 'struct P { int x; };\n// requires: well_formed(p)\nint get(struct P *p, int n) { return p->x; }\n'
        with tempfile.TemporaryDirectory() as d:
            Path(d, "s.c").write_text(text)
            r = project.check_file(d, "s.c", backend="cross")
        # a clause that no tool can be given: none may answer as if it were not there
        self.assertEqual(r["functions"][0]["status"], "unsupported")
        self.assertIn((r["functions"][0].get("backend") or {}).get("status", "inconclusive"), ("inconclusive",))



ACSL = r'''/*@ requires n >= 0 && \valid_read(a + (0 .. n-1));
    assigns \nothing;
    ensures \forall integer k; 0 <= k < n ==> \result >= a[k];
*/
int arraymax(const int *a, int n) {
    int max = -2147483647 - 1;
    /*@ loop invariant 0 <= i <= n;
        loop invariant \forall integer k; 0 <= k < i ==> max >= a[k];
        loop assigns i, max;
        loop variant n - i;
    */
    for (int i = 0; i < n; i++) if (a[i] > max) max = a[i];
    return max;
}

/*@ requires \valid(p);
    assigns *p;
    ensures *p == \old(*p) + 1;
*/
void bump(int *p) { *p = *p + 1; }

/*@ requires \valid(p);
    assigns *p;
*/
void twice(int *p) { bump(p); bump(p); }
'''


class OneMethod(unittest.TestCase):
    """Traced execution alone, and the default route that adds the installed verifiers under one
    evidence rule."""

    @unittest.skipUnless(shutil.which("clang++") and shutil.which("cbmc"), "clang++ or cbmc is not installed")
    def test_installed_verifiers_fill_in_under_one_evidence_rule(self):
        text = ("struct point { struct point *next; int y; };\n"
                "int px(const struct point *p) { return p->next->y; }\n"                     # no tracer: a tool's lead
                "// requires: b != 0\nint quot(int a, int b) { return a / b; }\n"         # traced: a real failure
                "// ensures: a <= result || b <= result\n"
                "int bigger(int a, int b) { return a > b ? a : b; }\n"                    # traced: proved
                "_Bool is_digit(double c) { return c >= 0.0 && c <= 9.0; }\n")              # no tracer: a tool decides
        with tempfile.TemporaryDirectory() as d:
            Path(d, "u.c").write_text(text)
            alone = {f["name"]: f for f in project.check_file(d, "u.c", backend="traced")["functions"]}
            both = {f["name"]: f for f in project.check_file(d, "u.c", fresh=True, backend="hybrid")["functions"]}
        self.assertEqual(alone["px"]["status"], "unsupported")
        self.assertEqual(alone["is_digit"]["status"], "unsupported")
        for name in ("quot", "bigger"):                 # where traced execution decided, nothing changes
            self.assertEqual(both[name]["status"], alone[name]["status"], both[name])
            self.assertNotIn("engine_status", both[name])
        self.assertEqual(both["quot"]["status"], "counterexample_confirmed")
        self.assertEqual(both["bigger"]["status"], "paths_proved")
        # a tool's counterexample is a lead: never worded or counted as a reproduced failure
        self.assertEqual(both["px"]["status"], "potential_counterexample", both["px"])
        self.assertIn("not reproduced", both["px"]["reason"])
        self.assertEqual(both["px"]["engine_status"], "unsupported")
        # a tool's verdict names the tool, and a bounded tool never yields a proof
        d_ = both["is_digit"]
        self.assertIn(d_["status"], ("tool_proved", "bounded_proof", "bounded_no_violation", "potential_counterexample", "unsupported"), d_)
        self.assertTrue(d_["status"] != "unsupported" or "no proof here" in d_["backend"]["reason"])
        self.assertTrue(d_["backend"]["tool"])
        if d_["status"] == "tool_proved":
            self.assertEqual(d_["backend"]["method"], "deductive")
        self.assertEqual(project.exit_code([{"functions": [both["px"]]}]), 0)

    @unittest.skipUnless(shutil.which("clang++") and shutil.which("cbmc"), "clang++ or cbmc is not installed")
    def test_a_tool_counterexample_is_run_on_the_real_function(self):
        """Code the tracer cannot follow: the tool proposes an input, the real run decides."""
        text = ("int mix(int a) { int h = (a ^ (a >> 3)) & 1048575; h = (h ^ (h >> 7)) & 65535;\n"
                "  if (h == 43981) { return 1 / (h - 43981); } return h; }\n"
                "// requires: a >= 0 && a < 1000000 && b >= 0 && b < 1000000\n// ensures: result != 777777\n"
                "int blend(int a, int b) { int h = ((a & 1023) * 977 + (b ^ (a >> 2))) & 1048575; return h ^ (h >> 5); }\n")
        with tempfile.TemporaryDirectory() as d:
            Path(d, "m.c").write_text(text)
            alone = {f["name"]: f for f in project.check_file(d, "m.c", backend="traced")["functions"]}
            both = {f["name"]: f for f in project.check_file(d, "m.c", fresh=True, backend="hybrid")["functions"]}
        if alone["mix"]["status"] != "unsupported":
            self.skipTest("the tracer now follows this code")
        for name in ("mix", "blend"):
            f = both[name]
            self.assertEqual(f["status"], "counterexample_confirmed", f)
            self.assertEqual(f["found_by"], "cbmc")
            bad = f["universal"]["failures"][0]
            self.assertIn("proposed by cbmc", bad["evidence"])
        a = both["mix"]["universal"]["failures"][0]["inputs"]["a"]
        h = (a ^ (a >> 3)) & 1048575
        self.assertEqual((h ^ (h >> 7)) & 65535, 43981)          # the input really takes the failing branch
        i = both["blend"]["universal"]["failures"][0]["inputs"]
        h = ((i["a"] & 1023) * 977 + (i["b"] ^ (i["a"] >> 2))) & 1048575
        self.assertEqual(h ^ (h >> 5), 777777)
        self.assertTrue(0 <= i["a"] < 1000000 and 0 <= i["b"] < 1000000)
        self.assertEqual(project.exit_code([{"functions": list(both.values())}]), 3)

    def test_every_verdict_comes_from_traced_execution(self):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "a.py").write_text(
                "# requires: b != 0\ndef ok(a: int, b: int) -> int:\n    return a // b\n\n"
                "def bad(a: int, b: int) -> int:\n    return a // b\n\n"
                "def untyped(x):\n    return x\n")
            Path(d, "s.c").write_text("// requires: 0 <= a and a <= b\n// ensures: a <= result and result <= b\n"
                                      "int mid(int a, int b) { return a + (b - a) / 2; }\n")
            for name in ("a.py", "s.c"):
                r = project.check_file(d, name, backend="traced")
                self.assertIn("traced execution", r["method"])
                for f in r["functions"]:
                    self.assertEqual(f["status"], f["universal"]["status"])
                    self.assertNotIn("backend", f)
                    self.assertNotIn(f["status"], ("model_proved", "tool_proved", "conditional"))
            got = {f["name"]: f["status"] for f in project.check_file(d, "a.py")["functions"]}
            self.assertEqual(got, {"ok": "paths_proved", "bad": "counterexample_confirmed", "untyped": "unsupported"})
            self.assertEqual(project.check_file(d, "s.c")["functions"][0]["status"], "paths_proved")
            self.assertTrue(project.check_file(d, "a.py").get("reused"))


    def test_a_project_file_named_like_a_standard_module(self):
        """signal.py or json.py in the project must not replace the module in the worker processes."""
        with tempfile.TemporaryDirectory() as d:
            for name in ("signal.py", "json.py", "types.py"):
                Path(d, name).write_text("# requires: b != 0\ndef ratio(a: int, b: int) -> int:\n    return a // b\n")
            run = subprocess.run([sys.executable, str(Path(__file__).resolve().parents[1] / "anyproof.py"), "check", ".",
                                  "--fresh", "--all", "--jobs", "3"], cwd=d, capture_output=True, text=True, timeout=300)
            self.assertEqual(run.returncode, 0, run.stderr[-600:])
            self.assertIn("3 files, 3 functions: 3 proved on every path", run.stdout)

    def test_an_unreadable_contract_names_every_clause_and_still_reports_the_code(self):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "c.py").write_text("# requires: b !!= 0\n# ensures: result >>> 0\n"
                                       "def f(a: int, b: int) -> int:\n    return a // b\n")
            r = project.check_file(d, "c.py")
            f = r["functions"][0]
            self.assertEqual(f["status"], "invalid_specification")      # never a verdict about the contract
            self.assertEqual(len(f["universal"]["clauses"]), 2)
            self.assertEqual(f["universal"]["without_contract"]["status"], "counterexample_confirmed")
            self.assertEqual(project.exit_code([r]), 1)


    def test_calls_into_other_files_of_the_project(self):
        """The other file is gated like the checked one and loaded in that form; a helper there that
        keeps state or reads the environment makes its callers not analysed."""
        src = Path(__file__).resolve().parent / "data_project"
        with tempfile.TemporaryDirectory() as d:
            shutil.copytree(src, Path(d, "p"))
            root = Path(d, "p")
            with mock.patch.dict(os.environ, ANYPROOF_IN_PLACE="0"):
                got = {f["name"]: f for f in project.check_file(root, "app/core.py")["functions"]}
            self.assertEqual({n: f["status"] for n, f in got.items()}, {
                "percent": "paths_proved", "half_percent": "paths_proved", "share": "counterexample_confirmed",
                "log": "unsupported", "place": "unsupported"})
            self.assertIn("earlier calls", got["log"]["reason"])
            # Hypothesis runs those two in their own project; that is testing and is called so
            placed = {f["name"]: f["status"] for f in project.check_file(root, "app/core.py", fresh=True)["functions"]}
            self.assertEqual((placed["log"], placed["place"], placed["percent"]), ("tested_no_violation", "tested_no_violation", "paths_proved"))
            self.assertEqual(project.check_file(root, "flat/main.py")["functions"][0]["status"], "paths_proved")
            # A stored result is not reused once a file it imports changes.
            self.assertTrue(project.check_file(root, "flat/main.py").get("reused"))
            Path(root, "flat", "helpers.py").write_text("def double(x: int) -> int:\n    return x * 3\n")
            again = project.check_file(root, "flat/main.py")
            self.assertFalse(again.get("reused"))
            self.assertEqual(again["functions"][0]["status"], "counterexample_confirmed")


    def test_a_weakened_contract_is_never_shown_as_proved(self):
        from ap.engine import record
        good = ("# requires: amount >= 0\n# ensures: result >= 0\n# raises ValueError: amount > balance\n"
                "def withdraw(balance: int, amount: int) -> int:\n    if amount > balance:\n"
                "        raise ValueError('insufficient')\n    return balance - amount\n")
        with tempfile.TemporaryDirectory() as d:
            Path(d, "a.py").write_text(good)
            first = project.check_file(d, "a.py")
            self.assertEqual(first["functions"][0]["status"], "paths_proved")
            self.assertEqual(record.lock(d, [first]), 1)
            self.assertEqual(project.check_file(d, "a.py")["functions"][0]["status"], "paths_proved")
            # a stronger contract is fine: one requires clause fewer, one ensures clause more
            Path(d, "a.py").write_text(good.replace("# ensures: result >= 0\n",
                                                    "# ensures: result >= 0\n# ensures: result <= balance\n"))
            self.assertEqual(project.check_file(d, "a.py")["functions"][0]["status"], "paths_proved")
            for weaker in (good.replace("# ensures: result >= 0\n", ""),
                           good.replace("amount >= 0", "amount >= 0 and balance >= 100"),
                           good.replace("# ensures: result >= 0", "# ensures: result >= -5"),
                           good.replace("amount > balance\n", "amount >= balance\n", 1)):
                Path(d, "a.py").write_text(weaker)
                r = project.check_file(d, "a.py")
                self.assertEqual(r["functions"][0]["status"], "contract_weakened", weaker)
                self.assertEqual(project.exit_code([r]), 1)
            text = record.text(first, project.WORDS)
            for part in ("requires: amount >= 0", "raises ValueError: amount > balance", "proved on every path",
                         "Trusted:", "Runs of the real function: 2"):
                self.assertIn(part, text)


    def test_code_an_agent_wrote_without_seeing_the_tool(self):
        """Forty typed functions with contracts, written by a coding agent that had only the
        guidance text. The counts are a floor on usefulness; the failures are real runs."""
        root = Path(__file__).parent / "bench_agent"
        got = {}
        for file in sorted(root.glob("*.py")):
            for f in project.check_file(str(root), file.name, timeout_ms=2000, fresh=True)["functions"]:
                got[file.stem + "." + f["name"]] = f
        by = {}
        for f in got.values():
            by[f["status"]] = by.get(f["status"], 0) + 1
        print("\nagent-written benchmark:", sorted(by.items()))
        self.assertEqual(len(got), 40)
        self.assertGreaterEqual(by.get("paths_proved", 0), 21, by)
        self.assertLessEqual(by.get("unsupported", 0), 2, by)
        self.assertEqual(by.get("inconclusive", 0), 0, by)
        # contracts that name module constants, and callers of such functions
        for name in ("schedule.clamp_to_opening", "schedule.open_duration", "scoring.final_score",
                     "validate.check_port", "pagination.clamp_page"):
            self.assertEqual(got[name]["status"], "paths_proved", got[name])
        # each failure is a real input: an int too large for a float, and NaN
        mean = got["stats.mean"]["universal"]["failures"][0]["inputs"]["xs"]
        self.assertEqual(len(mean), 1)
        self.assertNotEqual(float(mean[0]), mean[0])
        self.assertEqual(got["stats.median"]["status"], "counterexample_confirmed")
        self.assertEqual(got["validate.check_percentage"]["status"], "counterexample_confirmed")

    def test_a_constant_in_a_contract_is_only_a_name_the_file_never_changes(self):
        from ap.engine import universal
        fixed = "LIMIT = 10\n# ensures: result <= LIMIT\ndef cap(x: int) -> int:\n    return min(x, LIMIT)\n"
        self.assertEqual(universal.check(fixed, "python", "cap", project.source_specs(fixed, "python")["cap"])["status"],
                         "paths_proved")
        wrong = fixed.replace("min(x, LIMIT)", "min(x, LIMIT + 1)")
        self.assertEqual(universal.check(wrong, "python", "cap", project.source_specs(wrong, "python")["cap"])["status"],
                         "counterexample_confirmed")
        for moved in (fixed + "LIMIT = 20\n", fixed + "def bump():\n    global LIMIT\n    LIMIT += 1\n"):
            r = universal.check(moved, "python", "cap", project.source_specs(moved, "python")["cap"])
            self.assertNotEqual(r["status"], "paths_proved", r)


    def test_the_gate_for_continuous_integration(self):
        proved = "# ensures: result >= x\ndef up(x: int) -> int:\n    return x + 1\n"
        # a loop over a string with a contract no automatic invariant closes: explored, not proved
        bounded = ("# ensures: result <= len(s)\ndef spaces(s: str) -> int:\n    n = 0\n"
                   "    for ch in s:\n        if ch == ' ':\n            n += 1\n    return n\n")
        plain = "def helper(x: int) -> int:\n    return x + 1\n"
        with tempfile.TemporaryDirectory() as d:
            Path(d, "a.py").write_text(proved + plain)
            ok = [project.check_file(d, "a.py")]
            self.assertEqual(project.exit_code(ok, contracts=True), 0)
            Path(d, "b.py").write_text(bounded + plain)
            r = [project.check_file(d, "b.py", timeout_ms=1500)]
            status = r[0]["functions"][0]["status"]
            if status != "paths_proved":            # the gate fails exactly when the contract is unproved
                self.assertEqual(project.exit_code(r), 0)
                self.assertEqual(project.exit_code(r, contracts=True), 2)
            Path(d, "c.py").write_text("def bad(x: int) -> int:\n    return 10 // x\n")
            self.assertEqual(project.exit_code([project.check_file(d, "c.py")], contracts=True), 3)

    def test_the_codex_hook_reports_the_same_method(self):
        import json, subprocess
        hook = str(Path(__file__).resolve().parent.parent / "codex_hook.py")
        with tempfile.TemporaryDirectory() as home:
            d = str(Path(home, "proj"))
            os.mkdir(d)                 # the hook ignores a session opened in the home folder itself
            Path(d, "a.py").write_text("def ok(x: int) -> int:\n    return x + 1\n")
            def send(kind):
                event = {"hook_event_name": kind, "cwd": d, "session_id": "s", "tool_input": {"command": "x"}}
                out = subprocess.run([sys.executable, hook], input=json.dumps(event), capture_output=True,
                                     text=True, timeout=300, env=dict(os.environ, HOME=home))
                return out.stdout
            self.assertIn("runs the real function", send("SessionStart"))
            Path(d, "a.py").write_text("def bad(x: int) -> int:\n    return 10 // x\n")
            said = send("PostToolUse")
            self.assertIn("FAILS (input reproduced)", said)
            self.assertIn("ZeroDivisionError", said)


class ExternalProvers(unittest.TestCase):
    @unittest.skipUnless(backends.find_tool("frama-c"), "frama-c is not installed")
    def test_frama_c_proves_only_what_it_proves(self):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "a.c").write_text(ACSL)
            got = {f["name"]: f for f in project.check_file(d, "a.c", backend="cross")["functions"]}
        self.assertEqual(got["arraymax"]["status"], "tool_proved")
        self.assertEqual(got["arraymax"]["backend"]["tool"], "frama-c-wp")
        self.assertTrue(got["arraymax"]["engine_note"])
        # *p + 1 can overflow: WP leaves that goal open and no other tool may override the contract
        self.assertEqual(got["bump"]["status"], "inconclusive")
        self.assertEqual(got["bump"]["backend"]["tool"], "frama-c-wp")
        # twice relies on the contract of bump, which is not proved
        self.assertNotEqual(got["twice"]["status"], "tool_proved")
        for f in got.values():
            self.assertNotEqual(f["status"], "model_proved")

    def test_acsl_contract_detection(self):
        lines = ACSL.split("\n")
        self.assertTrue(backends.acsl_contract(ACSL, lines.index("int arraymax(const int *a, int n) {") + 1))
        plain = "/* just a comment */\nint f(int x) { return x; }\n// requires: x > 0\nint g(int x) { return x; }\n"
        self.assertFalse(backends.acsl_contract(plain, 2))
        self.assertFalse(backends.acsl_contract(plain, 4))
        self.assertTrue(backends.acsl_contract("//@ requires x > 0;\nint f(int x) { return x; }\n", 2))

    @unittest.skipUnless(backends.find_tool("kani"), "kani is not installed")
    def test_kani_exhaustive_on_scalars_only(self):
        text = ("fn sat(a: u8, b: u8) -> u8 { a.saturating_add(b) }\n"
                "fn bad(a: u8, b: u8) -> u8 { a.checked_add(b).unwrap() }\n"
                "fn slice(a: &[u8]) -> u8 { a.iter().fold(0u8, |x, y| x.wrapping_add(*y)) }\n")
        with tempfile.TemporaryDirectory() as d:
            Path(d, "b.rs").write_text(text)
            got = {f["name"]: f for f in project.check_file(d, "b.rs", backend="cross")["functions"]}
        self.assertEqual(got["sat"]["status"], "tool_proved")
        self.assertEqual(got["bad"]["status"], "potential_counterexample")
        # A slice is given every content up to a fixed length: a clean run is a proof up to that length only.
        # And `iter` is not on the list of what was compared, so it is no proof at all.
        self.assertEqual(got["slice"]["status"], "bounded_no_violation")
        self.assertIn("up to 4 elements", got["slice"]["reason"])

    @unittest.skipUnless(backends.find_tool("kani"), "kani is not installed")
    def test_kani_slices_and_vectors_are_bounded(self):
        text = ("fn sum(xs: &[i32]) -> i32 { let mut s = 0; for x in xs { s += *x; } s }\n"
                "fn total(v: Vec<i64>) -> i64 { let mut s: i64 = 0; for x in v.iter() { s = s.wrapping_add(*x); } s }\n"
                "// ensures: result >= 0\n"
                "fn count(v: Vec<i64>) -> i64 { let mut s: i64 = 0; for x in v.iter() { s = s.wrapping_add(1); } s }\n")
        with tempfile.TemporaryDirectory() as d:
            Path(d, "b.rs").write_text(text)
            got = {f["name"]: f for f in project.check_file(d, "b.rs", backend="cross")["functions"]}
        self.assertEqual(got["sum"]["status"], "potential_counterexample")
        self.assertIn("overflow", got["sum"]["backend"]["failures"][0]["what"])
        self.assertEqual(got["total"]["status"], "bounded_no_violation")
        self.assertRegex(got["total"]["reason"], "up to 4 elements.*no proof here: the method iter")
        # A contract over a function with a sequence parameter is not translated: Kani is not asked.
        self.assertNotIn("backend", got["count"])

    @unittest.skipUnless(shutil.which("cbmc"), "cbmc is not installed")
    def test_cbmc_checks_a_translated_contract(self):
        text = ("// requires: n >= 0 and n <= 5\n// ensures: result == n * (n + 1) // 2\n"
                "int tri(int n) { int s = 0; for (int i = 1; i <= n; i++) s += i; return s; }\n"
                "// requires: n >= 0 and n <= 5\n// ensures: result == n * n\n"
                "int sq(int n) { int s = 0; for (int i = 1; i <= n; i++) s += i; return s; }\n"
                "// requires: n >= 0 and n <= 5\n// ensures: forall(i, 0, n, result >= i)\n"
                "int q(int n) { int s = 0; for (int i = 1; i <= n; i++) s += i; return s; }\n")
        specs = project.source_specs(text, "c")
        tri = backends.Cbmc().check(text, "c", "tri", specs["tri"], {})
        self.assertEqual(tri["status"], "tool_proved")      # n is at most 5: every round of the loop was looked at
        short = backends.Cbmc().check(text, "c", "tri", specs["tri"], {"unwind": 3})
        self.assertEqual(short["status"], "bounded_no_violation")
        self.assertIn("__int128", tri["translated_contract"]["ensures"][0])
        sq = backends.Cbmc().check(text, "c", "sq", specs["sq"], {})
        self.assertEqual(sq["status"], "potential_counterexample")
        self.assertEqual(sq["failures"][0]["what"], "ensures clause violated: result == n * n")
        # A clause that cannot be translated exactly: CBMC is not asked.
        self.assertIsNone(backends.Cbmc().check(text, "c", "q", specs["q"], {}))
        never = "// requires: x > 5 and x < 3\n// ensures: result == 1\nint f(int x) { return x; }\n"
        res = backends.Cbmc().check(never, "c", "f", project.source_specs(never, "c")["f"], {})
        self.assertEqual(res["status"], "inconclusive")


JAVA_OBJECTS = """package bank;

public class Acct {
    private long cents;

    long withdraw(long amount) {
        if (amount <= 0) throw new IllegalArgumentException("amount");
        cents -= amount;
        return cents;
    }

    static int initials(String name) {
        String[] parts = name.split(" ");
        return parts[0].charAt(0) + parts[1].charAt(0);
    }

    static String label(int n) { return n == 1 ? "item" : "items"; }

    // ensures: result >= 0
    static int size(String s) { return s.length(); }
}
"""


class Java(unittest.TestCase):
    @unittest.skipUnless(backends.find_tool("jbmc") and shutil.which("javac"), "jbmc or javac is not installed")
    def test_jbmc_checks_a_translated_contract_within_bounds(self):
        text = ("class T {\n"
                "    // requires: b > 0\n    // ensures: result <= a or a < 0\n"
                "    static int div(int a, int b) { String s = \"x\" + a; return a / b; }\n"
                "    // requires: b > 0\n    // ensures: result < a\n"
                "    static int div2(int a, int b) { String s = \"x\" + a; return a / b; }\n"
                "    // requires: b > 0\n    // ensures: result * b <= a\n"
                "    static int div3(int a, int b) { String s = \"x\" + a; return a / b; }\n"
                "    // requires: b > 0\n    // ensures: result <= a or a < 0\n"
                "    int inst(int a, int b) { String s = \"x\" + a; return a / b; }\n"
                "}\n")
        with tempfile.TemporaryDirectory() as d:
            Path(d, "T.java").write_text(text)
            got = {f["name"]: f for f in project.check_file(d, "T.java", backend="cross")["functions"]}
        self.assertEqual(got["div"]["status"], "bounded_no_violation")
        self.assertIn("no proof here: + on something that may be a text", got["div"]["reason"])
        self.assertEqual(got["div2"]["status"], "potential_counterexample")
        self.assertEqual(got["div2"]["backend"]["failures"][0]["what"], "ensures clause violated: result < a")
        # A product of two ints may not fit a long term: not asked.
        self.assertNotIn("backend", got["div3"])
        # the object is only as its constructor makes it: that is no limit on sizes, so the word proof is not used
        self.assertEqual(got["inst"]["status"], "bounded_no_violation")

    @unittest.skipUnless(backends.find_tool("jbmc") and __import__("shutil").which("javac"), "jbmc is not installed")
    def test_jbmc_says_what_it_left_out(self):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "Acct.java").write_text(JAVA_OBJECTS)
            got = {f["name"]: f for f in project.check_file(d, "Acct.java", backend="cross")["functions"]}
        self.assertEqual(got["label"]["status"], "tool_proved")         # one of two texts for a number: nothing was left out
        self.assertEqual(got["initials"]["status"], "potential_counterexample")
        self.assertTrue(got["initials"]["backend"]["failures"][0]["reran"])     # and the real method failed on that input
        # a throw written on purpose is not reported as a failure
        self.assertEqual(got["withdraw"]["status"], "bounded_no_violation")
        self.assertEqual(got["size"]["status"], "bounded_proof")
        self.assertIn("non-null", got["size"]["reason"])
        for limit in ("loops up to", "arrays and texts up to", "non-null"):
            self.assertIn(limit, project.headline(got["size"]))


TESTED = r'''# ensures: all(result[k] >= 0 for k in result)
def counts(words: list[str]) -> dict[str, int]:
    out = {}
    for w in words:
        out[w] = out.get(w, 0) + 1
    return out


# ensures: all(result[k] >= 2 for k in result)
def counts_wrong(words: list[str]) -> dict[str, int]:
    out = {}
    for w in words:
        out[w] = out.get(w, 0) + 1
    return out


# requires: all(stock[k] >= 0 for k in stock)
# ensures: result == sum(stock[k] for k in stock)
# raises ValueError: len(stock) == 0
def total(stock: dict[str, int]) -> int:
    if not stock:
        raise ValueError("empty")
    t = 0
    for k in stock:
        t += stock[k]
    return t


# ensures: result >= 0
def crash(xs: list[int], i: int) -> int:
    d = {"a": 1}
    for k in d:
        pass
    return abs(xs[i])


# ensures: result == 1
def reads_file(p: str) -> int:
    return len(open(p).read())
'''


class TestedLevel(unittest.TestCase):
    """What proof leaves open is tested on generated inputs. A test is reported as a test."""

    def setUp(self):
        from ap.engine import project
        self.report = project.traced_report(TESTED, "python", project.source_specs(TESTED, "python"), 4000)
        self.got = {f["name"]: f for f in self.report["functions"]}

    def test_levels(self):
        self.assertEqual({n: f["status"] for n, f in self.got.items()}, {
            "counts": "tested_no_violation", "counts_wrong": "counterexample_confirmed",
            "total": "tested_no_violation", "crash": "counterexample_confirmed",
            "reads_file": "unsupported"})           # nothing that opens a file is run on generated inputs

    def test_a_test_is_never_counted_as_a_proof(self):
        from ap.engine import project
        self.assertIn("not a proof", self.got["counts"]["reason"])
        self.assertIn("not a proof", project.WORDS["tested_no_violation"])
        only = {"functions": [self.got["counts"]], "specs": project.source_specs(TESTED, "python")}
        self.assertEqual(project.exit_code([only]), 0)
        self.assertNotEqual(project.exit_code([only], strict=True), 0)
        self.assertNotEqual(project.exit_code([only], contracts=True), 0)

    def test_a_failure_found_by_testing_names_the_input_and_the_clause(self):
        f = self.got["counts_wrong"]["universal"]["failures"][0]
        self.assertEqual(f["clause"], "all(result[k] >= 2 for k in result)")
        self.assertIn("found by testing", f["evidence"])


CHOICE = """
# ensures: result >= x
def up(x: int) -> int:
    return x + 1
"""


class MethodChoice(unittest.TestCase):
    """An agent may choose the method; the project's own configuration outranks it; neither
    changes what a result is called."""

    def setUp(self):
        import tempfile
        self.dir = tempfile.TemporaryDirectory()
        self.root = Path(self.dir.name)
        (self.root / "a.py").write_text(CHOICE)

    def tearDown(self):
        self.dir.cleanup()

    def check(self, method):
        from ap.engine import project
        return project.check_file(self.root, "a.py", fresh=True, backend=method)

    def test_default_agent_choice_and_project_choice(self):
        from ap.engine import methods, project
        self.assertEqual(self.check("auto")["functions"][0]["status"], "paths_proved")
        asked = self.check("tested")
        self.assertEqual((asked["functions"][0]["status"], asked["chosen_by"]), ("tested_no_violation", "--method"))
        (self.root / methods.FILE).write_text('{"method": {"python": "traced"}, "enough": "tested"}')
        ruled = self.check("tested")                # the project says traced: the agent's choice is not used
        self.assertEqual(ruled["functions"][0]["status"], "paths_proved")
        self.assertIn(methods.FILE, ruled["chosen_by"])
        # "enough" relaxes the gates for a tested result and does not rename it
        self.assertEqual(project.exit_code([asked], contracts=True, enough="tested"), 0)
        self.assertNotEqual(project.exit_code([asked], contracts=True), 0)
        self.assertEqual(asked["functions"][0]["status"], "tested_no_violation")

    def test_wrong_configuration_and_unknown_method_are_errors(self):
        from ap.engine import methods
        self.assertIn("no method named", self.check("nosuchtool")["error"])
        (self.root / methods.FILE).write_text('{"enough": "sure"}')
        self.assertIn("enough", self.check("auto")["error"])

    def test_connected_tools_are_not_listed_as_missing(self):
        from ap.engine import methods
        for entry in methods.catalogue():
            missing = {methods.plain(k["tool"]) for k in entry["known_tools"]}
            for m in entry["methods"]:
                self.assertNotIn(methods.plain(methods.SAME.get(m["method"], m["method"])), missing, entry["language"])

    def test_readme_names_only_connected_tools(self):
        from pathlib import Path
        from ap.engine import backends, methods
        backends._plugins()
        codes = {"C++": "cpp", "C#": "csharp", "F#": "fsharp", "Lean 4": "lean", "Objective-C": "objc", "WebAssembly": "wasm"}
        other = {"frama-c-wp": "Frama-C/WP", "solc-smtchecker": "solc SMTChecker", "testing-quick": "testing/quick"}
        text = (Path(__file__).resolve().parents[1] / "README.md").read_text(encoding="utf-8").split("## Languages and tools")[1]
        rows = [[c.strip() for c in r.strip("|").split("|")] for r in text.split("\n") if r.startswith("| ")][1:]
        self.assertGreater(len(rows), 30)
        for lang, *cells in rows:
            code = codes.get(lang, lang.lower())
            for cell, level in zip(cells, (backends.DEDUCTIVE, None, backends.TESTING)):
                have = [methods.plain(n) for b in backends.REGISTRY if b.adapter and code in b.langs
                        and (b.method == level if level else b.method == backends.BOUNDED)
                        for n in (b.name, methods.SAME.get(b.name, ""), other.get(b.name, "")) if n]
                for name in cell.split(", "):
                    if name not in ("none", "own tester") and not name.startswith("own method"):
                        self.assertTrue(any(h.startswith(methods.plain(name)) for h in have), (lang, name))

    def test_catalogue_lists_levels(self):
        from ap.engine import methods
        rows = {m["method"]: m for m in methods.catalogue("python")[0]["methods"]}
        self.assertEqual((rows["traced"]["level"], rows["tested"]["level"]), ("proved", "tested"))


TS_FILE = r"""// requires: lo <= hi
// ensures: result >= lo && result <= hi
// ensures: (x >= lo && x <= hi) ==> result == x
function clamp(x: number, lo: number, hi: number): number {
    return x < lo ? lo : (x > hi ? hi : x);
}

// requires: len(xs) > 0
// ensures: forall(k, 0, len(xs), xs[k] <= result)
// ensures: exists(k, 0, len(xs), xs[k] == result)
export function maxOf(xs: number[]): number {
    let m = xs[0];
    for (const x of xs) if (x > m) m = x;
    return m;
}

// requires: len(xs) > 0
// ensures: exists(k, 0, len(xs), xs[k] == result)
function maxWrong(xs: number[]): number {
    let m = 0;
    for (const x of xs) if (x > m) m = x;
    return m;
}

// ensures: len(result) == len(xs)
// ensures: forall(k, 0, len(xs), result[k] == xs[len(xs) - 1 - k])
function reversed(xs: string[]): string[] {
    return [...xs].reverse();
}

"""

JS_FILE = r"""/**
 * @param {number[]} xs
 * @param {number} t
 */
// ensures: result == -1 || xs[result] == t
function find(xs, t) {
    for (let i = 0; i < xs.length; i++) if (xs[i] === t) return i;
    return -1;
}

// ensures: result >= 0
function untyped(a) { return a * a; }
"""

TS_OUTSIDE = r"""// ensures: result >= 0
function reads(p: string): number { return require("fs").readFileSync(p).length; }
"""


@unittest.skipUnless(__import__("shutil").which("node"), "node is not installed")
class TestedLanguages(unittest.TestCase):
    """Languages without a proof method here are tested against their contracts, and say so."""

    def statuses(self, text, lang):
        from ap.engine import project
        report = project.traced_report(text, lang, project.source_specs(text, lang), 4000)
        return {f["name"]: f for f in report["functions"]}

    def test_typescript(self):
        got = self.statuses(TS_FILE, "typescript")
        self.assertEqual({n: f["status"] for n, f in got.items()}, {
            "clamp": "tested_no_violation", "maxOf": "tested_no_violation",
            "maxWrong": "counterexample_confirmed", "reversed": "tested_no_violation"})
        self.assertIn("not a proof", got["clamp"]["reason"])
        self.assertIn("no proof method", got["clamp"]["reason"])
        fail = got["maxWrong"]["universal"]["failures"][0]
        self.assertTrue(all(x < 0 for x in fail["inputs"]["xs"]))       # only an all-negative list breaks it

    def test_javascript_needs_declared_types(self):
        got = self.statuses(JS_FILE, "javascript")
        self.assertEqual({n: f["status"] for n, f in got.items()}, {"find": "tested_no_violation", "untyped": "unsupported"})

    def test_nothing_that_reaches_outside_is_run(self):
        got = self.statuses(TS_OUTSIDE, "typescript")
        self.assertEqual(got["reads"]["status"], "unsupported")
        self.assertIn("not run on generated inputs", got["reads"]["reason"])


class ClauseLiterals(unittest.TestCase):
    """A string or character literal in a clause is part of the claim and is never rewritten."""

    def test_operators_inside_literals_are_kept(self):
        from ap.engine import langtest, universal
        for ops in (universal.c_ops, langtest.c_ops):
            got = ops("a && !b || s == \"x && !y true\" && c != '!'")
            self.assertIn('"x && !y true"', got)
            self.assertIn("'!'", got)
            self.assertIn(" and ", got)
            self.assertNotIn("&&", got.replace('"x && !y true"', ""))


class UnmodelledNeighbour(unittest.TestCase):
    """A function whose parameter type is not modelled must not stop the other functions of the file."""

    @unittest.skipUnless(shutil.which("clang++"), "clang++ is not installed")
    def test_other_functions_are_still_checked(self):
        text = ("struct point { int x; int y; };\n"
                "int px(const struct point *p) { return p->x; }\n"
                "// ensures: a <= result || b <= result\n"
                "int bigger(int a, int b) { return a > b ? a : b; }\n")
        report = project.traced_report(text, "c", project.source_specs(text, "c"), 4000)
        got = {f["name"]: f for f in report["functions"]}
        self.assertEqual(got["bigger"]["status"], "paths_proved", got["bigger"])
        self.assertNotIn("internal error", got["px"].get("reason", ""))


class WhichToolsRunUnasked(unittest.TestCase):
    """Plug-in tools run when named; a tool that is a language's only method runs without being named."""

    def test_a_language_whose_only_method_is_a_tool_is_not_left_without_one(self):
        from ap.engine import backends, langtest
        backends._plugins()
        by_name = {b.name: b for b in backends.REGISTRY}
        for name in ("dafny", "solc-smtchecker"):
            self.assertFalse(by_name[name].on_request, name)
        for name in ("klee", "cpachecker", "verus", "key"):
            self.assertTrue(by_name[name].on_request, name)

    def test_solidity_is_checked_without_naming_a_tool(self):
        from ap.engine import backends
        if not backends.active("solidity", "auto"):
            self.skipTest("solc and z3 are not installed")
        text = ("// ensures: result >= a\nfunction bigger(uint256 a, uint256 b) pure returns (uint256) "
                "{ return a > b ? a : b; }\n")
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "a.sol").write_text(text)
            f = project.check_file(d, "a.sol", fresh=True)["functions"][0]
        self.assertEqual(f["status"], "tool_proved", f)
        self.assertEqual(f["backend"]["tool"], "solc-smtchecker")



class SavedResults(unittest.TestCase):
    """A saved answer is shown again only when everything it depends on is the same."""

    def test_another_version_of_anyproof_does_not_reuse_it(self):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "a.py").write_text("# ensures: result == n\ndef f(n: int) -> int:\n    return n\n")
            project.check_file(d, "a.py")
            self.assertTrue(project.check_file(d, "a.py").get("reused"))
            was = project.engine_digest()
            project._ENGINE[:] = ["another version"]
            try:
                self.assertFalse(project.check_file(d, "a.py").get("reused"))
            finally:
                project._ENGINE[:] = [was]

    def test_the_digest_covers_the_code_that_decides(self):
        here = Path(project.__file__).resolve().parent
        with tempfile.TemporaryDirectory() as d:
            copy = Path(d, "engine")
            shutil.copytree(here, copy, ignore=shutil.ignore_patterns("__pycache__"))
            digests = set()
            for name in (None, "universal.py", "sym/py_runtime.py", "toolplugins/crosshair.py", "langplugins/java.py"):
                if name:
                    with open(copy / name, "a") as fh:
                        fh.write("\n# changed\n")
                project._ENGINE.clear()
                with mock.patch.object(project, "__file__", str(copy / "project.py")):
                    digests.add(project.engine_digest())
            project._ENGINE.clear()
            self.assertEqual(len(digests), 5)

    def test_a_changed_header_does_not_reuse_it(self):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "inc").mkdir()
            Path(d, "a.h").write_text('#include "inc/b.h"\n')
            Path(d, "inc/b.h").write_text("#define K 1\n")
            Path(d, "a.c").write_text('#include "a.h"\n// ensures: result == 1\nint f(int n) {\n    return 1;\n}\n')
            project.check_file(d, "a.c")
            self.assertTrue(project.check_file(d, "a.c").get("reused"))
            Path(d, "inc/b.h").write_text("#define int long\n")
            self.assertFalse(project.check_file(d, "a.c").get("reused"))


if __name__ == "__main__":
    unittest.main()
