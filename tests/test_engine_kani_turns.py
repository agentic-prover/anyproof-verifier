"""The files of one crate take turns at Kani: a waiting file is not dropped, and waiting does not use up its time."""
import os
import tempfile
import threading
import time
import unittest
from unittest import mock

from ap.engine import kani_project


class Turns(unittest.TestCase):
    def crate(self, home, **options):
        c = kani_project.Crate.__new__(kani_project.Crate)
        c.home, c.options, c.deadline = home, options, 0
        return c

    def test_the_time_begins_after_the_wait(self):
        with tempfile.TemporaryDirectory() as home:
            first = self.crate(home).__enter__()
            threading.Timer(1.0, first.__exit__).start()
            began = time.time()
            with self.crate(home, total=50) as second:
                self.assertGreater(time.time() - began, 0.8)
                self.assertGreater(second.deadline - time.time(), 49)

    def test_only_a_check_of_the_whole_crate_waits_long(self):
        self.assertGreater(kani_project.WAIT_POOL, 300)
        with tempfile.TemporaryDirectory() as home, self.crate(home):
            with mock.patch.object(kani_project, "WAIT_POOL", 0), mock.patch.dict(os.environ, ANYPROOF_IN_POOL="1"):
                with self.assertRaises(kani_project.No):
                    self.crate(home).__enter__()


if __name__ == "__main__":
    unittest.main()
