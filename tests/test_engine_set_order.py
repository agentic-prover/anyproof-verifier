"""The order of a set of texts or objects is another one in every run of Python: no proof may rest on it."""
import unittest

from ap.engine import universal

HEAD = """from typing import Set
import collections
X = {'a', 'bb'}
def a() -> int:
    return 1
def b() -> int:
    return 2
class K:
    def __init__(self, v: int):
        self.v = v
"""
READS = {       # every one gives a different result from run to run
    "for": "    for c in {'a', 'bb'}:\n        return len(c)\n    return 0\n",
    "list": "    return len(list({'a', 'bb'})[0])\n",
    "set()": "    return len(tuple(set(['a', 'bb']))[0])\n",
    "frozenset": "    return len(list(frozenset(['a', 'bb']))[0])\n",
    "pop": "    return len({'a', 'bb'}.pop())\n",
    "next": "    return len(next(iter({'a', 'bb'})))\n",
    "star": "    x, *_ = {'a', 'bb'}\n    return len(x)\n",
    "a comprehension": "    return [len(x) for x in {y for y in ['a', 'bb']}][0]\n",
    "join": "    return 1 if ''.join({'a', 'bb'}) == 'abb' else 2\n",
    "a text of the set": "    return 1 if f\"{ {'a', 'bb'} }\"[2] == 'a' else 2\n",
    "max with a key": "    return 1 if max({'xa', 'ya'}, key=len) == 'xa' else 2\n",
    "functions": "    for g in {a, b}:\n        return g()\n    return 0\n",
    "objects": "    for k in {K(1), K(2)}:\n        return k.v\n    return 0\n",
    "bytes": "    return len(list({b'a', b'bb'})[0])\n",
    "a module value": "    return len(list(X)[0])\n",
    "a library": "    return len(collections.Counter({'a', 'bb'}).most_common(1)[0][0])\n",
    "union": "    return len(list({'a'}.union({'bb'}))[0])\n",
    "in place": "    s = {'a'}\n    s |= {'bb'}\n    return len(list(s)[0])\n",
    "a view": "    return len(list({'a': 1, 'bb': 2, 'z': 0}.keys() - {'z'})[0])\n",
    "a view in place": "    k = {'a': 1, 'bb': 2, 'z': 0}.keys()\n    k -= {'z'}\n    return len(list(k)[0])\n",
    "a view in a dict": "    d = {1: {'a': 1, 'bb': 2, 'z': 0}.keys()}\n    d[1] -= {'z'}\n    return len(list(d[1])[0])\n",
    "numbers that shared a set with texts":
        "    s = {'a', 'b', 'c', 'd', 1, 9, 17}\n    for c in ('a', 'b', 'c', 'd'):\n        s.discard(c)\n    return list(s)[0]\n",
    "a refusal that is caught": "    try:\n        return len(list({'a', 'bb'})[0]) * 0\n    except Exception:\n        return 0\n",
    "an address": "    return 1 if repr(K(1))[-3] in '02468ace' else 2\n",
}
FINE = {
    "in": ("    return 1 if 'a' in {'a', 'b'} and 'c' not in X else 0\n", "result == 1"),
    "len": ("    s = {'a', 'b'} | {'c'}\n    s.add('d')\n    s -= {'a'}\n    return len(s)\n", "result == 3"),
    "numbers": ("    t = 0\n    for x in {1, 2, 3} & {2, 3, 4}:\n        t += x\n    return t\n", "result == 5"),
    "sorted": ("    return 1 if sorted({'b', 'a'})[0] == 'a' and max({'a', 'b'}) == 'b' else 0\n", "result == 1"),
    "one element": ("    return 1 if {'a'}.pop() == 'a' else 0\n", "result == 1"),
    "comparisons": ("    return 1 if {'a', 'b'} == {'b', 'a'} and frozenset({'a'}) < {'a', 'b'} else 0\n", "result == 1"),
    "types": ("    s: set[int] = set()\n    s.add(3)\n    return 1 if isinstance(s, set) and isinstance({1}, (set, list)) "
              "and not isinstance(s, frozenset) else 0\n", "result == 1"),
    "texts of plain sets": ("    return 1 if str({1}) + str(set()) == '{1}set()' else 0\n", "result == 1"),
}


def status(body, ensures):
    text = HEAD + "# ensures: %s\ndef f(n: int) -> int:\n%s" % (ensures, body)
    return universal.check(text, "python", "f", {"requires": [], "ensures": [ensures]}, max_paths=20)


class SetOrder(unittest.TestCase):
    def test_an_order_that_varies_is_never_the_ground_of_a_proof(self):
        for what, body in READS.items():
            with self.subTest(what):
                r = status(body, "result >= 0")         # true, and still not provable from one order
                self.assertEqual(r["status"], "unsupported", r)
                self.assertRegex(r["reason"], "order of a set|shows its address")

    def test_what_does_not_depend_on_the_order_is_still_proved(self):
        for what, (body, ensures) in FINE.items():
            with self.subTest(what):
                r = status(body, ensures)
                self.assertEqual(r["status"], "paths_proved", r)


if __name__ == "__main__":
    unittest.main()
