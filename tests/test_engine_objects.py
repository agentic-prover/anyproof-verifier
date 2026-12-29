"""Classes of real projects: a method is checked although other parts of its class cannot be, and nothing that such a part
could change is ever claimed (universal.gate_python, `wires`)."""
import unittest

from ap.engine import project, testing, universal

GOOD = '''
import os, logging
from typing import Optional
log = logging.getLogger(__name__)
class BadAge(ValueError):
    """Raised for an impossible age."""
class Worse(BadAge):
    def __init__(self, message: str, code: int = 3) -> None:
        super().__init__(message)
        self.code = code
# ensures: result >= 0
# raises ValueError: age < 0
def check_age(age: int) -> int:
    if age < 0:
        raise BadAge("no")
    return age
# raises ValueError: age < 10
def wrong(age: int) -> int:
    if age < 20:
        raise Worse("no")
    return age
# ensures: result == x
def noted(x: int) -> "Foo[Bar]":
    y: Unknown = x
    return y
def helper(x: int, log: logging.Logger = None) -> Other:
    return x + 1
# ensures: result == x + 1
def uses(x: int) -> int:
    return helper(x)
from dataclasses import dataclass
@dataclass
class Box:
    w: int
    h: int
    # requires: self.w >= 0 and self.h >= 0
    # ensures: result >= 0
    def area(self) -> int:
        return self.w * self.h
    def save(self, path):
        with open(path) as fh: fh.write("x")
    @cached
    def slow(self): return 1
    # ensures: result == 1
    def usesslow(self) -> int:
        return self.slow
    def swallow(self) -> int:
        try:
            self.save("x")
        except Exception:
            pass
        return 1
@dataclass
class Cube(Box):
    d: int
    # requires: self.w >= 0 and self.h >= 0 and self.d >= 0
    # ensures: result >= 0
    def volume(self) -> int:
        return self.area() * self.d
'''
BAD = '''
from enum import Enum
LIMIT = 3
def cost(): return open("x")
class A:
    LIMIT = cost()
    def f(self, n: int = LIMIT) -> int:
        return n
    # ensures: result == 1
    def g(self) -> int:
        try:
            return self.f() * 0 + 1
        except Exception:
            return 1
class C(Enum):
    X = 1
    Y = cost()
# ensures: result == 1
def members(x: int) -> int:
    return len(list(C))
class P:
    def __init__(self, a: int):
        self.a = a
    @property
    def b(self) -> int: return self.a
    @b.setter
    def b(self, v): self.a = v
    def __eq__(self, o): return open("x") == o
    def __bool__(self): return bool(open("x"))
    # ensures: result == 0
    def eq(self, o: int) -> int:
        return 1 if self == o else 0
    # ensures: result == 1
    def truth(self) -> int:
        return 1 if self else 0
    def setb(self) -> int:
        self.b = 3
        return self.a
    # ensures: result == self.a
    def fine(self) -> int:
        return self.a
class Q(P):
    def __init__(self, a: int, c: int):
        super().__init__(a)
        self.c = c
    # ensures: result == self.a + self.c
    def both(self) -> int:
        return super().fine() + self.c
class R(P):
    # ensures: result == 5
    def fine(self) -> int:
        return 5
    # ensures: result == 5
    def call(self) -> int:
        return self.fine()
class S(P):
    save = 1; other = cost()
    def m(self) -> int: return self.save
'''

MORE = '''
from abc import ABC, abstractmethod
from typing import Generic, TypeVar, Optional, Dict
T = TypeVar("T")
class Conf(Weird):
    pass
class A:
    def __init__(self, a: int, *args, scale: int = 2, conf: Optional[Conf] = None, **kw) -> None:
        self.a = a; self.scale = scale; self.conf = conf
    # ensures: result == self.a
    def get(self) -> int:
        return self.a
    def uses(self) -> int:
        return self.conf.x
class G(Generic[T]):
    def __init__(self, k: int): self.k = k
    def m(self) -> int: return self.k + 1
class Shape(ABC):
    @abstractmethod
    def area(self) -> int: ...
    def twice(self) -> int: return 2 * self.area()
class Sq(Shape):
    def __init__(self, s: int): self.s = s
    def area(self) -> int: return self.s * self.s
    def bad(self) -> int: return 1 // self.twice()
# ensures: result == x
def f(x: int, ctx: Conf = None, *rest: int, y: int = 3, **kw: int) -> int:
    if ctx: return 0
    return x
# ensures: result != 7
def g(x: int, ctx: Conf = None, y: int = 3) -> int:
    return y
# ensures: result == y
def h(x: int, *, y: int) -> int:
    return y
'''


class Objects(unittest.TestCase):
    def ask(self, text, name):
        spec = project.source_specs(text, "python").get(name)
        return universal.check(text, "python", name, spec), testing.python(text, name, spec)

    def test_what_can_be_checked_is_checked(self):
        for name in ("check_age", "noted", "uses", "Box.area", "Cube.volume"):
            got, ran = self.ask(GOOD, name)
            self.assertEqual(got["status"], "paths_proved", (name, got))
            self.assertTrue(ran["ran"] and not ran["failure"], (name, ran))

    def test_an_error_class_of_the_file_counts_as_the_class_it_extends(self):
        got, ran = self.ask(GOOD, "wrong")
        self.assertEqual(got["status"], "counterexample_confirmed")
        self.assertEqual(got["failures"][0]["outcome"], "Worse")
        self.assertIn(ran["failure"]["inputs"]["age"], range(10, 20))

    def test_what_reaches_a_part_that_is_not_analysed_gets_no_answer(self):
        # among them: the function catches the refusal and goes on; ==, truth and assignment lead there without a call
        for text, names in ((GOOD, ("Box.usesslow", "Box.swallow", "Box.save")),
                            (BAD, ("A.f", "A.g", "members", "P.eq", "P.truth", "P.setb", "S.m"))):
            for name in names:
                got, ran = self.ask(text, name)
                self.assertEqual(got["status"], "unsupported", (name, got))
                self.assertFalse(ran.get("ran"), (name, ran))
                self.assertTrue(ran["skipped"], name)

    def test_inherited_methods_and_super(self):
        for name in ("P.fine", "Q.both", "R.call"):
            got, ran = self.ask(BAD, name)
            self.assertEqual(got["status"], "inconclusive", (name, got))
            self.assertIn("as their constructor builds them", got["reason"])
            self.assertTrue(ran["ran"] and not ran["failure"], (name, ran))

    def test_constructors_and_parameters_that_may_be_left_out(self):
        for name in ("A.get", "G.m", "Sq.area", "f"):       # what is left at its default is never proved over
            got, ran = self.ask(MORE, name)
            self.assertEqual(got["status"], "inconclusive", (name, got))
            self.assertTrue(ran["ran"] and not ran["failure"], (name, ran))
        self.assertIn("ctx, rest, kw left at the default", self.ask(MORE, "f")[0]["reason"])
        self.assertIn("with the default of conf", self.ask(MORE, "A.get")[0]["reason"])
        self.assertEqual(self.ask(MORE, "h")[0]["status"], "paths_proved")
        for name in ("Sq.bad", "g", "A.uses"):
            got, ran = self.ask(MORE, name)
            self.assertEqual(got["status"], "counterexample_confirmed", (name, got))
            self.assertTrue(ran["failure"] or name == "g", name)       # chance need not meet the 7
        self.assertEqual(self.ask(MORE, "g")[0]["failures"][0]["inputs"]["ctx"], "(left out)")

    def test_a_class_without_objects_gets_no_answer(self):
        got, ran = self.ask(MORE, "Shape.twice")
        self.assertEqual(got["status"], "inconclusive")
        self.assertIn("nothing was run", got["reason"])
        self.assertFalse(ran.get("ran"))

    def test_other_tools_never_get_a_wire(self):
        with self.assertRaises(universal.Refused):
            universal.gate_python(GOOD, "Box.area")
        self.assertIn(universal.WIRE, universal.gate_python(GOOD, "Box.area", wires=True))

    def test_lines_stay_where_they_are(self):
        text = "class A:\n    def f(\n        self,\n        x: Dict[\n            str, Foo],\n    ) -> List[\n        Foo\n    ]:\n        return 1 / 0\n" \
               "def g(x: int) -> int:\n    return A().f(x)\n"
        kept = universal.gate_python(text, "g", wires=True)
        self.assertEqual(kept.count("\n"), text.count("\n"))
        got = universal.check(text, "python", "g")
        self.assertEqual((got["status"], got["failures"][0]["line"]), ("counterexample_confirmed", 9), got)


if __name__ == "__main__":
    unittest.main()
