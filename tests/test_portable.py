import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ap import bindings, discovery, planner
from ap.core import Project


class Portable(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory(prefix="new language ")
        self.addCleanup(d.cleanup)
        self.root = Path(d.name).resolve()
        self.db = Project(self.root, {})
        self.src = self.root / "case.unseen"
        self.src.write_text("3 4 +")
        self.harness = self.root / "stack.py"
        self.harness.write_text("""import sys
stack=[]
for op in open(sys.argv[1]).read().split():
    if op=='+':
        stack.append(stack.pop()+stack.pop())
    else:
        stack.append(int(op))
if stack!=[7]: sys.exit(1)
print('checked stack')
""")
        self.r = dict(
            version=1,
            source=self.src.name,
            kind="test",
            claim="stack ends in exactly [7]",
            symbol="main",
            harness=self.harness.name,
            argv=["python-plugin", "-I", "{harness}", "{source}"],
            pass_marker="checked stack",
        )
        self.file = self.root / ".anyproof/recipes/stack.json"
        self.file.parent.mkdir(parents=True)
        self.save()

    def save(self):
        self.file.write_text(json.dumps(self.r))

    def run_recipe(self, **kw):
        return planner.run(self.db, self.src, allow_project=True, **kw)

    def test_new_language(self):
        self.assertEqual(
            discovery.discover(self.db, self.src)["recipes"][0]["tool"], "recipe:stack"
        )
        self.assertEqual(self.run_recipe()["status"], "tests_passed")
        self.src.write_text("1 1 +")
        self.assertEqual(self.run_recipe()["status"], "command_failed")

    def test_unknown_source(self):
        path = self.root / "NO_EXTENSION"
        path.write_text("3 4 +")
        plan = planner.plan(self.db, path, "program", "finite stack of integers")
        self.assertEqual(plan["recipe_template"]["source"], path.name)
        self.r["source"] = path.name
        self.save()
        self.assertEqual(
            planner.run(self.db, path, allow_project=True)["status"], "tests_passed"
        )

    def test_runner_requires_cli(self):
        with patch("subprocess.run") as run:
            plan = planner.plan(self.db, self.src)
            result = planner.run(self.db, self.src)
            self.assertEqual(plan["cli_args"], result["cli_args"])
            self.assertEqual(plan["cli_args"][-1], plan["plan_id"])
            self.assertEqual(result["status"], "use_cli")
            run.assert_not_called()
        r = subprocess.run(
            [sys.executable, "-I", str(ROOT / "anyproof.py"), *result["cli_args"]],
            cwd=self.root,
            capture_output=True,
            text=True,
        )
        self.assertEqual(r.returncode, 4, r.stderr)
        self.assertEqual(json.loads(r.stdout)["status"], "tests_passed")

    def test_command_change(self):
        old = planner.plan(self.db, self.src)
        self.r["argv"].append("extra")
        self.save()
        with self.assertRaisesRegex(ValueError, "changed"):
            self.run_recipe(expected_plan=old["plan_id"])

    def test_guard(self):
        self.harness.write_text("print('no tests')\n")
        self.assertEqual(self.run_recipe()["status"], "review_required")
        with self.assertRaises(ValueError):
            bindings.pin(self.db, self.src, "recipe:stack")
        self.r["harness"] = "../outside.py"
        self.save()
        with self.assertRaises(ValueError):
            self.run_recipe()

    def test_tracking(self):
        bindings.pin(self.db, self.src, "recipe:stack")
        with self.assertRaises(ValueError):
            bindings.pin(self.db, self.src, "recipe:stack")
        self.src.write_text("2 2 +")
        self.assertEqual(bindings.audit(self.db)[0]["status"], "pending_recheck")
        self.assertEqual(bindings.audit(self.db, True)[0]["status"], "command_failed")
        self.src.write_text("6 1 +")
        self.assertEqual(bindings.audit(self.db, True)[0]["status"], "tests_passed")
        self.harness.write_text("print('checked stack')")
        with patch("subprocess.run") as runner:
            self.assertEqual(bindings.audit(self.db, True)[0]["status"], "incomplete")
            runner.assert_not_called()

    def test_hook(self):
        event = dict(
            hook_event_name="PostToolUse",
            cwd=str(self.root),
            tool_input=dict(file_path=self.src.name),
        )
        r = subprocess.check_output(
            [sys.executable, "-I", str(ROOT / "anyproof.py"), "hook"],
            cwd=self.root,
            env=dict(os.environ, CLAUDE_PROJECT_DIR=str(self.root), ANYPROOF_HOOK="contracts"),
            text=True,
            input=json.dumps(event),
        )
        self.assertIn("recipe:stack", r)

    def test_smtlib(self):
        db = Project(ROOT / "examples/polyglot", {})
        r = planner.run(db, "order.smt2", allow_project=True)
        self.assertEqual(r["status"], "review_required")
        self.assertEqual(r["attempts"][0]["stdout"].strip(), "unsat")

    @unittest.skipUnless(shutil.which("node"), "Node missing")
    def test_cjs(self):
        db = Project(ROOT / "examples/polyglot", {})
        r = planner.run(db, "unique.cjs", allow_project=True)
        self.assertEqual(r["status"], "tests_passed")
