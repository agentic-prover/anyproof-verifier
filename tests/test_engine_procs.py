"""A time limit ends everything a program started, also through a second program that uses the same limit."""
import os
import subprocess
import sys
import tempfile
import time
import unittest
import uuid
from pathlib import Path

from ap.engine import agent, procs

ROOT = str(Path(__file__).resolve().parents[1])


def gone(pid):
    for _ in range(80):
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return True
        time.sleep(0.1)
    return False


class Limits(unittest.TestCase):
    def left(self, program):
        """Run `program` (it starts CHILD, which notes its pid and sleeps) under a limit; is the child gone?"""
        with tempfile.TemporaryDirectory() as d:
            note = os.path.join(d, "pid")
            child = "import os, time; open(%r, 'w').write(str(os.getpid())); time.sleep(60)" % note
            argv = [sys.executable, "-c", program % {"root": ROOT, "child": child}]
            self.assertRaises(subprocess.TimeoutExpired, procs.run, argv, 4, d)
            return gone(int(Path(note).read_text()))

    def test_a_child(self):
        self.assertTrue(self.left("import subprocess, sys; subprocess.run([sys.executable, '-c', %(child)r])"))

    def test_a_child_with_a_limit_of_its_own(self):
        self.assertTrue(self.left("import sys; sys.path.insert(0, %(root)r); from ap.engine import procs; "
                                  "procs.run([sys.executable, '-c', %(child)r], 50)"))

    def test_the_hook_leaves_no_check_behind(self):
        with tempfile.TemporaryDirectory() as d:
            text = "\n".join("def f%d(a: int, b: int) -> int:\n    return a // b\n" % k for k in range(400))
            name = "left%s.py" % uuid.uuid4().hex          # no other command line contains it
            Path(d, name).write_text(text)
            self.assertIn("did not finish", agent.run(d, name, 3)["error"])
            for _ in range(50):
                rows = subprocess.run(["ps", "-axo", "args"], capture_output=True, text=True).stdout.split("\n")
                if not any(name in r for r in rows):
                    return
                time.sleep(0.1)
            self.fail("a check is still running")

    def test_a_program_whose_starter_was_killed_ends_too(self):
        # nothing of AnyProof runs any more then: the system's limit on processor time ends it (here 4 seconds)
        argv = procs.limited([sys.executable, "-c", "while True: pass"], -7)
        r = subprocess.run(argv, capture_output=True, timeout=60)
        self.assertLess(r.returncode, 0)

    def test_a_program_that_does_not_exist(self):
        self.assertRaises(FileNotFoundError, procs.run, ["ap-no-such-program"], 5)
        self.assertRaises(FileNotFoundError, procs.run, ["/ap/no/such/program"], 5)

    def test_every_program_is_started_here(self):
        """No other file of the engine starts a program that could run for long by itself."""
        import ast
        for p in sorted(Path(ROOT, "ap", "engine").rglob("*.py")):
            # these five run themselves as a script of their own, inside a group and a limit made here
            if p.parent.name == "langplugins" and p.stem in ("erlang", "lua", "move", "ocaml", "zig") or p.name == "procs.py" or p.parent.name == "sym" or p.name.startswith("."):
                continue
            for n in ast.walk(ast.parse(p.read_text())):
                if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and isinstance(n.func.value, ast.Name) \
                        and n.func.value.id == "subprocess":
                    self.assertNotIn(n.func.attr, ("Popen", "call", "check_output", "check_call"), "%s:%d" % (p, n.lineno))
                    if n.func.attr == "run":
                        self.assertNotIn("timeout", {k.arg for k in n.keywords}, "%s:%d" % (p, n.lineno))

    def test_input_and_exit_code(self):
        r = procs.call([sys.executable, "-c", "import sys; print(sys.stdin.read() + '!'); sys.exit(3)"], 20, input="a", text=True)
        self.assertEqual((r.returncode, r.stdout.strip()), (3, "a!"))
        r = procs.run([sys.executable, "-c", "import os; os.abort()"], 20)
        self.assertEqual(r.returncode, -6)

    def test_an_ordinary_run(self):
        r = procs.run([sys.executable, "-c", "print(5)"], 20)
        self.assertEqual((r.returncode, r.stdout.strip()), (0, "5"))


if __name__ == "__main__":
    unittest.main()
