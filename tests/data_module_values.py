import re
import math

LIMIT = 10
DOUBLE = LIMIT * 2
ID = re.compile(r"^[A-Z]{2}\d+$")
PATTERNS = [re.compile(r"\d+"), re.compile(r"[a-z]+")]
STOP = frozenset({"a", "the"})
TAU = 2 * math.pi
counter = 0
counter = 1


# ensures: result <= 20
def cap(x: int) -> int:
    return x if x < DOUBLE else DOUBLE

def is_id(s: str) -> bool:
    return ID.match(s) is not None

def hits(s: str) -> int:
    n = 0
    for p in PATTERNS:
        if p.search(s):
            n += 1
    return 10 // n

def keep(w: str) -> bool:
    return w not in STOP

def turn(k: int) -> float:
    return k * TAU

def bump(x: int) -> int:
    return x + counter
