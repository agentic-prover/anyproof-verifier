"""The engine as an agent meets it: the hook process and the MCP results."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap.engine import agent

os.environ.setdefault("ANYPROOF_FUNCTION_SECONDS", "900")     # the tests measure answers, not speed

BAD = "def ratio(a: int, b: int) -> int:\n    return a // b\n"
GOOD = "# requires: b > 0\ndef ratio(a: int, b: int) -> int:\n    return a // b\n"


def hook(root, home, event, mode=None):
    env = dict(os.environ, CLAUDE_PROJECT_DIR=str(root), ANYPROOF_HOME=str(home))
    env.pop("ANYPROOF_HOOK", None)
    if mode:
        env["ANYPROOF_HOOK"] = mode
    event = dict(dict(session_id="s1", cwd=str(root)), **event)
    r = subprocess.run([sys.executable, "-I", str(ROOT / "anyproof.py"), "hook"], input=json.dumps(event),
                       capture_output=True, text=True, timeout=120, env=env)
    return r.returncode, (json.loads(r.stdout) if r.stdout.strip() else None), r.stderr


def context(out):
    return out["hookSpecificOutput"]["additionalContext"]


class Hook(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name, "proj").resolve()
        self.home = Path(self.tmp.name, "home")
        self.root.mkdir()

    def tearDown(self):
        self.tmp.cleanup()

    def test_a_project_reached_through_a_link(self):
        link, outside = Path(self.tmp.name, "link").resolve(), Path(self.tmp.name, "outside.py").resolve()
        link.symlink_to(self.root)
        (self.root / "a.py").write_text(BAD)
        outside.write_text(BAD)
        (self.root / "b.py").symlink_to(outside)
        for file, seen in ((link / "a.py", True), (link / "b.py", False), (outside, False)):
            out = hook(link, self.home, dict(hook_event_name="PostToolUse", tool_name="Edit", cwd=str(link),
                                             tool_input=dict(file_path=str(file))))[1]
            self.assertEqual("ratio" in json.dumps(out), seen, (file, out))

    def edit(self, name, text, tool="Edit"):
        (self.root / name).write_text(text)
        return hook(self.root, self.home, dict(hook_event_name="PostToolUse", tool_name=tool,
                                               tool_input=dict(file_path=str(self.root / name))))

    def test_session_start_explains_and_never_overclaims(self):
        code, out, err = hook(self.root, self.home, dict(hook_event_name="SessionStart"))
        self.assertEqual(code, 0, err)
        text = context(out)
        self.assertIn("not a kernel-checked proof", text)
        self.assertIn("runs the real function", text)
        self.assertIn("requires:", text)
        self.assertNotIn("specify_contract", text)

    def test_edit_reports_a_reproduced_failure_then_the_fix(self):
        hook(self.root, self.home, dict(hook_event_name="SessionStart"))
        code, out, err = self.edit("m.py", BAD)
        self.assertEqual(code, 0, err)
        text = context(out)
        self.assertIn("FAILS (input reproduced)", text)
        self.assertIn("ZeroDivisionError", text)
        self.assertNotIn("decision", out)                 # never blocks
        code, out, err = self.edit("m.py", GOOD)
        text = context(out)
        self.assertIn("1 proved on every path of the real code", text)
        self.assertNotIn("FAILS", text)

    def test_only_changed_functions_are_detailed(self):
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        old = "".join("def f%d(a: int, b: int) -> int:\n    return a // b\n\n" % k for k in range(6))
        (self.root / "many.py").write_text(old)
        subprocess.run(["git", "add", "."], cwd=self.root, check=True)
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-qm", "x"],
                       cwd=self.root, check=True)
        hook(self.root, self.home, dict(hook_event_name="SessionStart"))
        code, out, err = self.edit("many.py", old + "def fresh(a: int, b: int) -> int:\n    return a % b\n")
        text = context(out)
        self.assertIn("7 functions: 7 FAILS", text)            # the counts cover the file
        self.assertIn("changed: fresh FAILS", text)
        self.assertIn("6 unchanged functions in this file also have findings", text)
        self.assertNotIn("f3: FAILS", text)                    # details only for what changed
        self.assertIn("fresh: FAILS", text)
        # within the session the baseline is the last state seen, not the commit
        code, out, err = self.edit("many.py", old.replace("def f2(a: int, b: int) -> int:\n    return a // b",
                                                          "# requires: b != 0\ndef f2(a: int, b: int) -> int:\n    return a // b"))
        text = context(out)
        self.assertIn("changed: f2 proved on every path of the real code", text)
        self.assertNotIn("fresh", text)

    def test_silent_for_files_without_a_frontend_and_outside_the_project(self):
        hook(self.root, self.home, dict(hook_event_name="SessionStart"))
        self.assertEqual(self.edit("notes.md", "# hi\n")[:2], (0, None))
        self.assertEqual(self.edit("data.json", "{}\n")[:2], (0, None))
        other = Path(self.tmp.name, "elsewhere.py")
        other.write_text(BAD)
        code, out, err = hook(self.root, self.home, dict(hook_event_name="PostToolUse", tool_name="Write",
                                                         tool_input=dict(file_path=str(other))))
        self.assertEqual((code, out), (0, None), err)
        (self.root / ".env").write_text("KEY=1\n")
        self.assertEqual(hook(self.root, self.home, dict(hook_event_name="Stop"))[:2], (0, None))

    def test_shell_change_is_noticed_and_untouched_files_are_not(self):
        (self.root / "old.py").write_text(BAD)
        hook(self.root, self.home, dict(hook_event_name="SessionStart"))
        code, out, err = hook(self.root, self.home, dict(hook_event_name="PostToolUse", tool_name="Bash",
                                                         tool_input=dict(command="true")))
        self.assertEqual((code, out), (0, None), err)     # nothing changed: nothing said
        (self.root / "new.c").write_text("int half(int x) { return x / 2; }\nint inc(int x) { return x + 1; }\n")
        code, out, err = hook(self.root, self.home, dict(hook_event_name="PostToolUse", tool_name="Bash",
                                                         tool_input=dict(command="make")))
        text = context(out)
        self.assertIn("new.c", text)
        self.assertIn("does not fit the integer type", text)
        self.assertNotIn("old.py", text)

    def test_unfinished_run_is_never_reported_as_clean(self):
        slow = agent.run(self.root, "missing.py", 1)
        self.assertTrue(slow is None or slow.get("error") or not slow.get("functions"))
        big = "\n".join("def f%d(a: int, b: int) -> int:\n    return a // b\n" % k for k in range(400))
        (self.root / "big.py").write_text(big)
        got = agent.run(self.root, "big.py", 1)
        self.assertIn("did not finish", got["error"])
        self.assertIn("not analysed", "\n".join(agent.brief(got)))

    def test_tools_stop_before_the_hook_does(self):
        """What the own method found is reported even when the installed verifiers get no time, and a full check asks them again."""
        import subprocess
        import time
        from unittest import mock
        from ap.engine import procs, project
        text = "// ensures: result >= 0\nint f(int x) { return x; }\n"
        with open(os.path.join(str(self.root), "late.c"), "w") as fh:
            fh.write(text)
        with mock.patch.dict(os.environ, {"ANYPROOF_QUICK": "1", "ANYPROOF_TOOLS_UNTIL": str(time.time() - 1)}):
            r = project.check_file(self.root, "late.c")
            self.assertEqual("counterexample_confirmed", r["functions"][0]["status"], r)
            self.assertTrue(project.check_file(self.root, "late.c").get("reused"))
        self.assertIsNone(procs.UNTIL[0])
        self.assertFalse(project.check_file(self.root, "late.c").get("reused"), "a full check does not take over a cut-short one")
        try:
            procs.UNTIL[0] = time.time() + 0.5
            with self.assertRaises(subprocess.TimeoutExpired):
                procs.call(["sleep", "20"], 30)
            procs.UNTIL[0] = time.time() - 1
            with self.assertRaises(subprocess.TimeoutExpired):
                procs.call(["true"], 30)
        finally:
            procs.UNTIL[0] = None

    def test_legacy_workflow_still_selectable(self):
        code, out, err = hook(self.root, self.home, dict(hook_event_name="SessionStart"), mode="contracts")
        self.assertEqual(code, 0, err)
        self.assertIn("specify_contract", context(out))


class Tool(unittest.TestCase):
    def test_check_returns_failures_assumptions_and_the_trust_note(self):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "pkg").mkdir()
            Path(d, "pkg", "a.py").write_text(BAD + "\ndef size(x):\n    return len(x.items)\n")
            Path(d, "pkg", "b.py").write_text(GOOD)
            one = agent.check(d, "pkg/a.py")
            rows = {f["name"]: f for f in one["files"][0]["functions"]}
            self.assertEqual(rows["ratio"]["status"], "counterexample_confirmed")
            self.assertEqual(one["files"][0]["functions"][0]["name"], "ratio")        # failures first
            self.assertEqual(rows["size"]["status"], "unsupported")      # no declared type: said, not guessed
            self.assertIn("no declared type", rows["size"]["reason"])
            self.assertIn("kernel-checked", one["note"])
            both = agent.check(d, "pkg")
            self.assertEqual(both["summary"]["files"], 2)
            self.assertEqual(both["summary"]["by_status"]["paths_proved"], 1)
            self.assertEqual(agent.check(d, "nothing")["status"], "nothing_to_check")
            self.assertEqual(Path(d, ".anyproof", "engine", ".gitignore").read_text(), "*\n")

    def test_mcp_server_offers_the_tools(self):
        src = (ROOT / "anyproof.py").read_text()
        self.assertIn("def check(path: str", src)
        self.assertIn("def verifier_backends()", src)


if __name__ == "__main__":
    unittest.main()
