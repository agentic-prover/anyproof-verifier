"""A check that is cut off leaves no process behind. Found on 28 December 2026: 655 workers of checks that had been stopped were
still running on the development machine, the oldest for more than a day."""
import os
import signal
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SLOW = "def f%d(n: int) -> int:\n    k = 0\n    while k * k * k != n * n + 7:\n        k = k + 1 if k < 10 ** 9 else k\n    return k\n\n\n"


def marked(mark):
    """The processes with this mark in their environment."""
    out = subprocess.run(["ps", "axeww", "-o", "pid=,command="], capture_output=True, text=True, errors="replace").stdout
    return [int(x.split()[0]) for x in out.split("\n") if "ANYPROOF_LEFT=" + mark in x and "ps axeww" not in x]


class Leftovers(unittest.TestCase):
    def cut_off(self, files, sig):
        with tempfile.TemporaryDirectory() as d:
            mark = os.path.basename(d)
            for k in range(files):
                with open(os.path.join(d, "a%d.py" % k), "w") as fh:
                    fh.write("".join(SLOW % i for i in range(4)))
            p = subprocess.Popen([sys.executable, "-I", os.path.join(ROOT, "anyproof.py"), "check", ".", "--jobs", "3"], cwd=d,
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=dict(os.environ, ANYPROOF_LEFT=mark))
            try:
                end = time.time() + 40
                while time.time() < end and len(marked(mark)) < 3:
                    time.sleep(0.3)
                self.assertGreaterEqual(len(marked(mark)), 3, "the check did not start its workers")
                time.sleep(2)
                p.send_signal(sig)
                p.wait(20)
                end = time.time() + 15
                while time.time() < end and marked(mark):
                    time.sleep(0.5)
                self.assertEqual(marked(mark), [])
            finally:
                p.kill()
                for q in marked(mark):
                    os.kill(q, signal.SIGKILL)

    def test_one_file_killed(self):
        self.cut_off(1, signal.SIGKILL)

    def test_one_file_asked_to_end(self):
        self.cut_off(1, signal.SIGTERM)

    def test_several_files_killed(self):
        self.cut_off(3, signal.SIGKILL)


if __name__ == "__main__":
    unittest.main()
