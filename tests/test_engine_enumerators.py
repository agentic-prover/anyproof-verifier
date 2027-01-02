"""An enumerator, or a number with a point, next to an int: the tracer for C once counted it as 1, and false contracts were proved."""
import os
import tempfile
import unittest

from ap.engine import project

LOOP = """enum { SEATS = 5 };
// requires: fee >= 0 && fee <= 100
// ensures: result <= %d
int f(int fee) {
    int total = 0;
    for (int m = 0; m < 12; m++) {
        total += fee * SEATS;
    }
    return total;
}
"""
FACTOR = """// requires: v >= 0 && v <= 1000
// ensures: result <= 1500
int f(int v) {
    for (int y = 0; y < 20; y++) {
        v = (int)(v * 1.05);
    }
    return v;
}
"""
PROVED = ("paths_proved", "tool_proved", "model_proved", "bounded_proof", "conditional")


class Enumerators(unittest.TestCase):
    def status(self, name, text):
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            with open(os.path.join(d, name), "w", encoding="utf-8") as fh:
                fh.write(text)
            return project.check_file(d, name, fresh=True, backend="traced")["functions"][0]["status"]

    def test_an_enumerator_keeps_its_value(self):
        for name in ("m.c", "m.cpp"):
            self.assertNotIn(self.status(name, LOOP % 1200), PROVED, name)
        self.assertEqual(self.status("m.c", LOOP % 6000), "paths_proved")

    def test_a_number_with_a_point_keeps_its_value(self):
        for name in ("m.c", "m.cpp"):
            self.assertNotIn(self.status(name, FACTOR), PROVED, name)
            self.assertNotIn(self.status(name, FACTOR.replace("v * 1.05", "1.05f * v")), PROVED, name)


if __name__ == "__main__":
    unittest.main()
