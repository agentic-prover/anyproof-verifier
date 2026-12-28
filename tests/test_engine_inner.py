"""Lambdas and inner functions, names by scope, texts with addresses, and values that functions and classes keep."""
import unittest

from ap.engine import project, universal

E = "# ensures: %s\ndef f(n: int) -> int:\n"
GOOD = {
    "lambda": E % "result == n + 1" + "    g = lambda x: x + 1\n    return g(n)\n",
    "closure": E % "result >= n" + "    def g(x):\n        if x < 0:\n            return n - x\n        return x + n\n    return g(n - n)\n",
    "nonlocal": E % "result == n + 2" + "    k = n\n    def g():\n        nonlocal k\n        k += 1\n    g()\n    g()\n    return k\n",
    "sorted key": "# ensures: result[0] >= result[1]\ndef f(a: int, b: int) -> list:\n    return sorted([a, b], key=lambda x: -x)\n",
    "inner loop": E % "result == 3 * n" + "    def g(m):\n        t = 0\n        for i in range(3):\n            t += m\n        return t\n    return g(n)\n",
    "texts": "# ensures: len(result) > 0\ndef f(n: bool) -> str:\n    return f'{n}' + str(n) + '%s' % n + '{}'.format(n)\n",
    "map str": "# ensures: result == 'True'\ndef f(n: int) -> str:\n    return ''.join(map(str, [True]))\n",
}
WRONG = {
    "late binding": E % "result == 0" + "    fs = [lambda: i for i in range(3)]\n    return fs[0]()\n",
    "square": E % "result > 0" + "    g = lambda x: x * x\n    return g(n)\n",
    "own abs": E % "result >= 0" + "    def abs(x):\n        return x\n    return abs(n)\n",
    "inner default": E % "result == 1" + "    def g(x, seen=[]):\n        seen.append(x)\n        return len(seen)\n    g(1)\n    return g(2)\n",
}
OPEN = "    open('ap_should_not_exist', 'w')\n"
ONE = E % "result == 1"
NEVER = {
    "open in a comprehension": ONE + "    a = [open for open in [1]]\n" + OPEN + "    return 1\n",
    "open in a lambda": ONE + "    g = lambda open: 1\n" + OPEN + "    return g(1)\n",
    "open in an inner function": ONE + "    def g(open):\n        return 1\n" + OPEN + "    return g(1)\n",
    "text of a lambda": E % "result > 0" + "    return len(str(lambda: 0))\n",
    "f-string": E % "result > 0" + "    return len(f'{f!r:>90}')\n",
    "percent": E % "result > 0" + "    s = '%s'\n    s %= f\n    return len(s)\n",
    "format": E % "result > 0" + "    return len('{}'.format([].append))\n",
    "str as a value": E % "result > 0" + "    t = str\n    return len(t(f))\n",
    "str as a key": E % "result == 0" + "    g = lambda: 0\n    h = lambda: 1\n    return sorted([g, h], key=str)[0]()\n",
    "caught": E % "result == 7" + "    try:\n        return len(str(f))\n    except Exception:\n        return 7\n",
    "iterator": E % "result > 0" + "    return len(str(map(len, [])))\n",
    "function attribute": ONE + "    try:\n        f.k += 1\n    except Exception:\n        f.k = 1\n    return f.k\n",
    "default list": "def g(x: int, seen=[]) -> int:\n    seen.append(x)\n    return len(seen)\n" + ONE + "    return g(n)\n",
    "default of a method": "class A:\n    def g(self, x: int, seen=[]) -> int:\n        seen.append(x)\n        return len(seen)\n"
                           + ONE + "    return A().g(n)\n",
    "class attribute": "class A:\n    seen = []\n    def g(self, x: int) -> int:\n        self.seen.append(x)\n"
                       "        return len(self.seen)\n" + ONE + "    return A().g(n)\n",
    "class under another name": "class A:\n    k = 0\n" + ONE + "    b = A\n    b.k = b.k + 1\n    return b.k\n",
    "counter": "from collections import Counter\nC = Counter()\n" + ONE + "    c = C\n    c['a'] += 1\n    return c['a']\n",
    "own range": ONE + "    range = max\n    k = 0\n    for i in range([1]):\n        k = 1\n    return k\n",
    "global in an inner one": "K = 0\n" + ONE + "    def g():\n        global K\n        K += 1\n    g()\n    return K\n",
    "invariant and a closure": "# requires: n >= 0\n# ensures: result == n\ndef f(n: int) -> int:\n    i = 0\n    g = lambda: i\n"
                               "    # invariant: 0 <= i and i <= n\n    while i < n:\n        i += 1\n    return g()\n",
}


def ask(text):
    return universal.check(text, "python", "f", project.source_specs(text, "python").get("f"), max_paths=20)


class Good(unittest.TestCase):
    def test_correct_ones_are_proved(self):
        for name, text in GOOD.items():
            with self.subTest(name):
                got = ask(text)
                self.assertEqual(got["status"], "paths_proved", got)


class Wrong(unittest.TestCase):
    def test_wrong_ones_are_refuted(self):
        for name, text in WRONG.items():
            with self.subTest(name):
                got = ask(text)
                self.assertEqual(got["status"], "counterexample_confirmed", got)


class Never(unittest.TestCase):
    def test_nothing_that_differs_between_calls_or_runs_is_proved(self):
        for name, text in NEVER.items():
            with self.subTest(name):
                got = ask(text)
                self.assertNotIn(got["status"], ("paths_proved", "bounded_proof", "bounded_no_violation"), got)


if __name__ == "__main__":
    unittest.main()
