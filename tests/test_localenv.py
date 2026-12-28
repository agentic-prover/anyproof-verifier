import os
import tempfile
import unittest
from pathlib import Path

from ap import localenv


class LocalEnv(unittest.TestCase):
    def write(self, text, mode=0o644):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        base = Path(self.tmp.name)
        (base / localenv.NAME).write_text(text)
        (base / localenv.NAME).chmod(mode)
        return base

    def test_path_goes_in_front_and_other_names_do_not_override(self):
        base = self.write("# tools\nPATH=/opt/a/bin:/usr/bin:/opt/b/bin\nJAVA_HOME=/opt/jdk\nGOCACHE=/data/go\n\nnot a setting\n")
        env = {"PATH": "/usr/bin:/bin", "GOCACHE": "/mine"}
        localenv.apply(base, env)
        self.assertEqual(env["PATH"], "/opt/a/bin:/opt/b/bin:/usr/bin:/bin")
        self.assertEqual(env["JAVA_HOME"], "/opt/jdk")
        self.assertEqual(env["GOCACHE"], "/mine")

    def test_applying_twice_changes_nothing_more(self):
        base = self.write("PATH=/opt/a/bin\n")
        env = {"PATH": "/usr/bin"}
        localenv.apply(base, env)
        once = dict(env)
        localenv.apply(base, env)
        self.assertEqual(env, once)

    def test_missing_file_is_no_change(self):
        with tempfile.TemporaryDirectory() as tmp:
            env = {"PATH": "/usr/bin"}
            self.assertEqual(localenv.apply(Path(tmp), env), {"PATH": "/usr/bin"})

    def test_a_file_others_can_write_is_ignored(self):
        base = self.write("PATH=/tmp/evil\n", 0o666)
        env = {"PATH": "/usr/bin"}
        localenv.apply(base, env)
        self.assertEqual(env["PATH"], "/usr/bin")

    def test_a_link_is_ignored(self):
        base = self.write("PATH=/opt/a/bin\n")
        real = base / "real.env"
        os.rename(base / localenv.NAME, real)
        os.symlink(real, base / localenv.NAME)
        self.assertEqual(localenv.read(base), [])


if __name__ == "__main__":
    unittest.main()
