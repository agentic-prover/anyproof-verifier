import math
import re
import json
from decimal import Decimal
from collections import Counter
import os


def hyp(a: int, b: int) -> float:
    return math.sqrt(a * a + b * b)

def root(x: int) -> float:
    return math.sqrt(x)

# requires: x >= 0
# ensures: result >= 0.0
def root_ok(x: int) -> float:
    return math.sqrt(x)

def is_id(s: str) -> bool:
    return re.match(r"^[a-z]+$", s) is not None

def first_digit(s: str) -> int:
    m = re.search(r"\d", s)
    return int(m.group(0))

def load_count(s: str) -> int:
    return len(json.loads(s))

def cents(units: int) -> str:
    return str(Decimal(units) / Decimal(100))

def most(s: str) -> str:
    return Counter(s).most_common(1)[0][0]

def cwd(x: int) -> str:
    return os.getcwd()

def area(r: int) -> float:
    return math.pi * r * r
