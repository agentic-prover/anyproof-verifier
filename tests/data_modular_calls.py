# requires: lo <= hi
# ensures: lo <= result and result <= hi
def clamp(x: int, lo: int, hi: int) -> int:
    if x < lo:
        return lo
    if x > hi:
        return hi
    return x

# ensures: 0 <= result and result <= 100
def percent(x: int) -> int:
    return clamp(x, 0, 100)

# ensures: result >= 0
def bad_caller(x: int, lo: int, hi: int) -> int:
    return clamp(x, lo, hi) - lo

# ensures: result == x
def too_much(x: int) -> int:
    return clamp(x, 0, 100)

# ensures: result >= 0
def lying(x: int) -> int:
    return x - 1

# ensures: result >= 0
def trusts_liar(x: int) -> int:
    return lying(x) + 1

# requires: 0 <= a and a <= 1000 and 0 <= b and b <= 1000
# ensures: 0 <= result and result <= 200
def both(a: int, b: int) -> int:
    return percent(a) + percent(b)

# requires: lo <= hi
# ensures: result >= lo
def weak_clamp(x: int, lo: int, hi: int) -> int:
    return clamp(x, lo, hi)

# ensures: result <= 10
def needs_more(x: int) -> int:
    v = weak_clamp(x, 0, 10)
    if v > 10:
        return 1 // 0
    return v
