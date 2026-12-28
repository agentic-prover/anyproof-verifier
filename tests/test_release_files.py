"""What a release has to carry: a licence for every connected tool, and pinned packages."""
import pathlib
import re
import unittest

from ap.engine import backends

ROOT = pathlib.Path(__file__).resolve().parent.parent


class ReleaseFiles(unittest.TestCase):
    def test_every_connected_tool_has_a_licence_row(self):
        text = (ROOT / "docs/LICENCES.md").read_text()
        for b in backends.REGISTRY:
            row = re.search(r"^\| %s \| (.+) \|$" % re.escape(b.name), text, re.M)
            self.assertTrue(row and row[1] != "not recorded", b.name)

    def test_the_lock_covers_what_is_asked_for(self):
        lock = (ROOT / "requirements.lock").read_text()
        pinned = set(re.findall(r"^([\w.-]+)==[\w.]+ \\\n    --hash=sha256:[0-9a-f]{64}", lock, re.M))
        for name in ("requirements.txt", "optional.txt"):
            for line in (ROOT / name).read_text().split("\n"):
                if line.strip() and not line.startswith("#"):
                    self.assertIn(re.match(r"[\w.-]+", line)[0].lower(), pinned)
        self.assertEqual(len(re.findall(r"^[\w.-]+==", lock, re.M)), len(pinned))


if __name__ == "__main__":
    unittest.main()
