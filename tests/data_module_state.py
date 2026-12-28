CACHE = {}
SEEN = []

def remember(x: int) -> int:
    SEEN.append(x)
    return len(SEEN)

def cached(x: int) -> int:
    if x in CACHE:
        return CACHE[x] + 1
    CACHE[x] = x
    return x

TABLE = {"a": 1}
ROWS = [1, 2, 3]

def sneaky(x: int) -> int:
    t = ROWS
    t.append(x)
    return len(t)

def look(k: str) -> int:
    return TABLE.get(k, 0)

class Box:
    items = []
