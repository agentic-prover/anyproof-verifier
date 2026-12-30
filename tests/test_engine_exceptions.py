"""Which exception classes a traced Python function may name, and why some may not be."""
import os
import tempfile
import unittest
from unittest import mock

from ap.engine import project


def status(body, ensures):
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "a.py"), "w") as fh:
            fh.write("# ensures: %s\ndef f(n: int) -> int:\n%s" % (ensures, body))
        with mock.patch.dict(os.environ, ANYPROOF_IN_PLACE="0"):        # what AnyProof's own method accepts
            return project.check_file(d, "a.py")["functions"][0]["status"]


TRY = "    try:\n        %s\n    except FileNotFoundError:\n        return 1\n    except OSError:\n        return 0\n"


class Exceptions(unittest.TestCase):
    def test_the_class_hierarchy_is_followed(self):
        body = ("    try:\n        if n > 3:\n            raise UnicodeError('a')\n        raise ModuleNotFoundError('b')\n"
                "    except ValueError:\n        return 1\n    except ImportError:\n        return 2\n")
        self.assertEqual(status(body, "result == 1 or result == 2"), "paths_proved")
        self.assertEqual(status(body, "result == 2"), "counterexample_confirmed")

    def test_an_os_error_with_a_text(self):
        body = "    if n < 0:\n        raise OSError('bad')\n    return n\n"
        self.assertEqual(status(body, "result >= 0"), "paths_proved")
        self.assertEqual(status(TRY % "raise OSError('x')", "result == 0"), "paths_proved")

    def test_an_error_number_chooses_the_class_out_of_sight(self):
        for line in ("raise OSError(n, 'x')", "raise OSError(*(n, 'x'))", "E = OSError; raise E(n, 'x')"):
            self.assertEqual(status(TRY % line, "result == 0"), "unsupported", line)

    def test_what_tracing_or_the_machine_could_cause(self):
        for name in ("AttributeError", "NameError", "RecursionError", "MemoryError"):
            body = "    try:\n        return n\n    except %s:\n        return 0\n" % name
            # running it is fine where the error can only come from the code itself; a proof is not
            self.assertEqual(status(body, "result == n"), "tested_no_violation" if name == "AttributeError" else "unsupported", name)

    def test_the_real_error_counts_and_not_the_traced_one(self):
        # A width given as `*` stops the traced run with a TypeError and not the real one, which fails later in another way.
        # Up to 0.9.7 any two errors counted as the same, and AnyProof's own method called this proved.
        from ap.engine import universal
        body = "import binascii\n\ndef f(num: int, n: int) -> int:\n%s    p = '%%0*x' %% (2 * n, num)\n    return len(binascii.a2b_hex(p.encode()))\n"
        got = universal.check(body % "    if n != 0:\n        return 1\n", "python", "f", {"raises": {"TypeError": "n == 0"}}, 60, 4000)
        self.assertEqual(got["status"], "inconclusive", got)
        got = universal.check(body % "", "python", "f", None, 60, 4000)
        self.assertEqual((got["status"], got["failures"][0]["outcome"]), ("counterexample_confirmed", "Error"), got)


if __name__ == "__main__":
    unittest.main()
