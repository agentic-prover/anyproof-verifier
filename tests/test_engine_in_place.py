"""Hypothesis on functions inside their project. Nothing here deletes or starts anything: the wall is asked directly."""
import importlib.util
import os
import tempfile
import textwrap
import unittest
from pathlib import Path

from ap.engine import in_place, project
from ap.engine.toolplugins import hypothesis

PLACE = os.path.join(os.path.dirname(in_place.__file__), "sym", "py_place.py")
MODULE = '''
import json, random, time
from collections.abc import MutableMapping, Sized
from typing import Iterator, Optional
from .n import helper


class Headers(MutableMapping[str, str]):
    def __init__(self, raw: Optional[dict[str, str]] = None) -> None:
        self.d = {k.lower(): v for k, v in (raw or {}).items()}

    def __getitem__(self, k: str) -> str:
        return self.d[k.lower()]

    def __setitem__(self, k: str, v: str) -> None:
        self.d[k.lower()] = v

    def __delitem__(self, k: str) -> None:
        del self.d[k.lower()]

    def __iter__(self) -> Iterator[str]:
        return iter(self.d)

    def __len__(self) -> int:
        return len(self.d)

    # ensures: result == len(self)
    def size(self) -> int:
        return sum(1 for _ in self)

    def first(self) -> str:
        return list(self.values())[0]

    @property
    def longest(self) -> int:
        return max(len(k) for k in self)


# ensures: result >= 0
def ratio(a: int, b: int) -> float:
    return helper(a) / helper(b)


# ensures: result != 5
def dice(x: int) -> int:
    return random.randint(1, 6)


def guard(x: int, h: Headers) -> int:
    if x < 0:
        raise ValueError("negative")
    return x + len(h)


def dumps(s: dict[str, int]) -> str:
    return json.dumps(s)


def untyped(h, x: int) -> int:
    return h.a + x


class Reply(Sized):
    def __len__(self) -> int:
        return 1

    def __init__(self) -> None:
        self.raw = None

    def body(self, n: int) -> str:
        return self.raw.read(n) if n > 2 else ""

    # ensures: len(result) >= 0
    def promised(self, n: int) -> str:
        return self.raw.read(n) if n > 2 else ""


def shout(s: Optional[str]) -> str:
    return s.upper()


def day(s: float) -> str:
    return str(time.gmtime(s).tm_year)
'''


@unittest.skipUnless(hypothesis.BACKEND.detect(), "Hypothesis is not installed")
class InPlace(unittest.TestCase):
    def check(self, files, name="pack/m.py"):
        with tempfile.TemporaryDirectory() as d:
            for f, t in files.items():
                p = Path(d, f)
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(textwrap.dedent(t))
            r = project.check_file(d, name, fresh=True)
            left = sorted(str(p.relative_to(d)) for p in Path(d).rglob("*") if p.is_file() and ".anyproof" not in str(p))
        return {f["name"]: f for f in r["functions"]}, r, left

    def test_a_module_with_library_bases_and_imports(self):
        files = {"pack/__init__.py": "", "pack/m.py": MODULE, "pack/n.py": "def helper(x: int) -> int:\n    return abs(x)\n"}
        fs, r, left = self.check(files)
        self.assertNotIn("in_place", r)
        self.assertEqual(left, sorted(files), "nothing is written into the project")
        for name in ("Headers.first", "Headers.longest", "ratio"):
            self.assertEqual(fs[name]["status"], "counterexample_confirmed", (name, fs[name]))
        for name in ("Headers.__getitem__", "Headers.__delitem__", "day"):      # no such key; a limit of the C library
            self.assertNotEqual(fs[name]["status"], "counterexample_confirmed", (name, fs[name]))
        self.assertEqual(fs["Reply.body"]["status"], "tested_no_violation", fs["Reply.body"])
        self.assertIn("may not have been set up", fs["Reply.body"]["reason"])       # said, not hidden
        self.assertEqual({fs[n]["status"] for n in ("Reply.promised", "shout")}, {"counterexample_confirmed"})
        for name in ("Headers.size", "guard", "dumps"):
            self.assertEqual(fs[name]["status"], "tested_no_violation", (name, fs[name]))
            self.assertIn("not a proof", fs[name]["reason"])
        self.assertNotIn(fs["dice"]["status"], ("paths_proved", "tool_proved", "counterexample_confirmed"))      # not the same on every run
        self.assertEqual(fs["untyped"]["status"], "unsupported")

    def test_what_is_not_run(self):
        fs, r, _ = self.check({"s.py": "import random\nprint(1)\ndef f(x: int) -> int:\n    return random.randint(0, 1) + x\n"}, "s.py")
        self.assertIn("when it is imported", r["in_place"])
        text = "import os, subprocess\ndef a(p: str): os.remove(p)\ndef b(p: str): a(p)\nclass K:\n    def m(self): self.n()\n    def n(self): subprocess.run([])\ndef c(p: str): return p\n"
        self.assertEqual({n for n, _ in in_place.touching(text)}, {"a", "b", "K.m", "K.n"})

    def test_the_wall(self):
        """Asked with the announcements Python makes; none of these steps is carried out."""
        s = importlib.util.spec_from_file_location("py_place", PLACE)
        place = importlib.util.module_from_spec(s)
        s.loader.exec_module(place)
        place.ROOTS.append(os.path.dirname(os.path.realpath(os.__file__)) + os.sep)
        steps = [("open", ("a.txt", "w", 0)), ("open", ("a.txt", "r", 0)), ("open", ("a.txt", None, os.O_WRONLY | os.O_CREAT)), ("os.remove", ("a", -1)),
                 ("os.rename", ("a", "b", -1, -1)), ("os.rmdir", ("a", -1)), ("shutil.rmtree", ("a", None)), ("shutil.move", ("a", "b")),
                 ("subprocess.Popen", (["true"], None, None, None)), ("os.system", ("true",)), ("os.exec", ("a", [], None)), ("os.posix_spawn", ("a", [], {})),
                 ("socket.connect", (None, ("localhost", 1))), ("socket.getaddrinfo", ("localhost", 1, 0, 0, 0)), ("os.kill", (1, 0)), ("os.listdir", ("/",)),
                 ("tempfile.mkstemp", ("a",)), ("os.mkdir", ("a", 0, -1)), ("os.truncate", ("a", 0)), ("sqlite3.connect", ("a",))]
        try:
            for mode in ("call", "import"):
                place.WALL[0] = mode
                for event, args in steps:
                    if mode == "import" and (event in ("sqlite3.connect", "os.listdir") or args[1:2] == ("r",)):
                        continue
                    with self.assertRaises(place.Outside, msg="%s %s %s" % (mode, event, args)):
                        place.wall(event, args)
                place.wall("open", (os.__file__, "r", 0))       # the code of modules may be read
                place.wall("compile", (None, None))
        finally:
            place.WALL[0] = False
        self.assertGreater(len(place.OUTSIDE), 30)


class OutOfTime(unittest.TestCase):
    """A busy machine: what was not reached is named, and no input is blamed for the clock."""

    def hunt(self, answers, seconds):
        clock, rows, now = [0.0], in_place.rows, in_place.time
        def slow(job, limit):
            clock[0] += seconds
            return answers.pop(0) if answers else []
        in_place.rows, in_place.time = slow, type("Clock", (), {"time": staticmethod(lambda: clock[0])})
        try:
            return in_place.hunt("m.py", [{"name": n, "line": k, "spec": {}} for k, n in enumerate("abc", 1)])
        finally:
            in_place.rows, in_place.time = rows, now

    def test_the_rest_is_named(self):
        got, why = self.hunt([[{"start": "a", "line": 1}, {"name": "a", "line": 1, "ran": 5}, {"start": "b", "line": 2}]], in_place.FILE_SECONDS + 1)
        self.assertIsNone(why)
        self.assertEqual(got[("a", 1)]["ran"], 5)
        self.assertEqual([got[(n, k)]["skipped"] for n, k in (("b", 2), ("c", 3))], [in_place.LATE] * 2)

    def test_an_input_that_stops_the_run_is_still_blamed(self):
        got, why = self.hunt([[{"start": "a", "line": 1}], [{"name": "b", "line": 2, "ran": 1}, {"name": "c", "line": 3, "ran": 1}]], 1)
        self.assertIsNone(why)
        self.assertIn("generated input stopped", got[("a", 1)]["skipped"])
        self.assertEqual((got[("b", 2)]["ran"], got[("c", 3)]["ran"]), (1, 1))


if __name__ == "__main__":
    unittest.main()
