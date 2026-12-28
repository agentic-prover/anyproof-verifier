"""A function that depends on the clock, the machine's state or another module's insides is not analysed as if it did not."""
import os
import tempfile
import unittest

from ap.engine import langtest, names, project, testing, universal

REFUSED = {
    "today": ("from datetime import date\n", "    return date.today().year\n"),
    "now": ("from datetime import datetime\n", "    return datetime.now().year\n"),
    "now by another name": ("from datetime import datetime\n", "    d = datetime\n    return d.utcnow().year\n"),
    "the time zone": ("from datetime import datetime\n", "    return datetime(2020, 1, 1).astimezone().hour\n"),
    "seconds since 1970": ("from datetime import datetime\n", "    return int(datetime(2020, 1, 1).timestamp())\n"),
    "a format of seconds": ("from datetime import datetime\n", "    return len(datetime(2020, 1, 1).strftime('%s'))\n"),
    "open through json": ("import json\n", "    return len(json.codecs.builtins.open('/etc/hosts').read())\n"),
    "another module by from": ("from json import codecs\n", "    return len(codecs.__name__)\n"),
    "a module as a value": ("import json\n", "    m = json\n    return len(m.codecs.lookup('utf-8'))\n"),
    "a private part": ("import collections\n", "    return len(collections._sys.argv)\n"),
    "not offered": ("import base64\n", "    return base64.main()\n"),
    "random numbers": ("from statistics import NormalDist\n", "    return int(NormalDist(0, 1).samples(1)[0])\n"),
    "the decimal context": ("import decimal\n", "    return decimal.getcontext().prec\n"),
    "attrgetter": ("import operator\n", "    return operator.attrgetter('__globals__')(f) and 1\n"),
    "methodcaller": ("import operator\nfrom datetime import date\n", "    return operator.methodcaller('today')(date).year\n"),
    "a generator's frame": ("", "    return len((x for x in [1]).gi_frame.f_builtins)\n"),
    "a format that reads": ("", "    return len('{0.__class__}'.format(n))\n"),
}
FINE = {
    "json": ("import json\n", "    return len(json.loads('[1, 2]'))\n", "result == 2"),
    "a part of json": ("import json\n", "    try:\n        json.loads('[')\n    except json.decoder.JSONDecodeError:\n"
                                        "        return 1\n    return 0\n", "result == 1"),
    "an exception of re": ("import re\n", "    try:\n        re.compile('(')\n    except (re.error, ValueError):\n"
                                           "        return 1\n    return 0\n", "result == 1"),
    "urllib": ("import urllib.parse\n", "    return len(urllib.parse.quote(' '))\n", "result == 3"),
    "math": ("import math\n", "    return math.gcd(12, 18) + math.floor(math.pi)\n", "result == 9"),
    "attrgetter": ("import operator\n", "    return operator.itemgetter(1)([4, 5])\n", "result == 5"),
    "a date": ("from datetime import date\n", "    return (date(2020, 3, 1) - date(2020, 2, 1)).days\n", "result == 29"),
    "a field called now": ("class K:\n    def __init__(self, now: int):\n        self.now = now\n",
                           "    return K(3).now\n", "result == 3"),
}


def check(head, body, ensures):
    text = head + "# ensures: %s\ndef f(n: int) -> int:\n%s" % (ensures, body)
    return universal.check(text, "python", "f", {"requires": [], "ensures": [ensures]}, max_paths=20)


class Outside(unittest.TestCase):
    def test_refused(self):
        for what, (head, body) in REFUSED.items():
            with self.subTest(what):
                r = check(head, body, "result == result")
                self.assertEqual(r["status"], "unsupported", r)

    def test_testing_and_the_tools_refuse_it_too(self):
        for what, (head, body) in REFUSED.items():
            with self.subTest(what):
                got = testing.python(head + "def f(n: int) -> int:\n" + body, "f", {"ensures": ["result == result"]})
                self.assertIn("skipped", got)

    def test_what_is_offered_works(self):
        for what, (head, body, ensures) in FINE.items():
            with self.subTest(what):
                r = check(head, body, ensures)
                self.assertEqual(r["status"], "paths_proved", r)


class GeneratedInputs(unittest.TestCase):
    def test_parameters_declared_with_typing(self):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "a.py"), "w") as fh:
                fh.write("from typing import List, Optional\n# ensures: result < 10\n"
                         "def f(xs: List[int], k: Optional[int]) -> int:\n    return len(xs)\n")
            got = project.check_file(d, "a.py", backend="tested")["functions"][0]
        self.assertEqual(got["status"], "counterexample_confirmed", got)       # also: a list of ten or more

    def test_long_lists_and_texts(self):
        import random
        rng = random.Random(1)
        self.assertGreater(max(len(langtest.make("list:int", rng, [])) for _ in range(200)), 9)
        self.assertGreater(max(len(langtest.make("str", rng, [])) for _ in range(200)), 9)

    def test_paths_are_not_run(self):
        got = testing.python("from pathlib import Path\ndef f(s: str) -> str:\n    return Path(s).read_text()\n", "f", {})
        self.assertIn("touch files", got["skipped"])

    def test_the_order_of_a_set_is_noticed(self):
        for text in ("def f():\n    return list({'a', 'b'})[0]\n", "def f():\n    return set('ab').pop()\n",
                     "def f(d):\n    return list(d.keys() - ['a'])\n"):
            self.assertIn("order", names.set_order(text) or "", text)
        for text in ("def f(s):\n    return s in {'a', 'b'}\n", "def f(s):\n    return len(set(s))\n",
                     "def f(s):\n    return sorted({x for x in s}) if isinstance(s, (set, list)) else s\n"):
            self.assertIsNone(names.set_order(text), text)


if __name__ == "__main__":
    unittest.main()
