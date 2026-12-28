# ensures: result >= 0
def count_pos(xs: list[int]) -> int:
    c = 0
    for x in xs:
        if x > 0:
            c += 1
    return c

# ensures: forall(i, 0, len(xs), result >= xs[i])
def largest(xs: list[int]) -> int:
    best = xs[0]
    for x in xs:
        if x > best:
            best = x
    return best

# requires: n >= 0
# ensures: result == 3 * n
def triple(n: int) -> int:
    r = 0
    for k in range(n):
        r += 3
    return r

# requires: n >= 0
# ensures: result == 3 * n + 1
def triple_wrong(n: int) -> int:
    r = 0
    for k in range(n):
        r += 3
    return r

def pick(xs: list[int], n: int) -> int:
    t = 0
    for k in range(n):
        t += xs[k]
    return t

# requires: 0 <= n and n <= len(xs)
def pick_ok(xs: list[int], n: int) -> int:
    t = 0
    for k in range(n):
        t += xs[k]
    return t

# requires: lo <= hi
# ensures: result == hi - lo
def span(lo: int, hi: int) -> int:
    c = 0
    for k in range(lo, hi):
        c += 1
    return c

def first_neg(xs: list[int]) -> int:
    for x in xs:
        if x < 0:
            return x
    return 0

def with_break(xs: list[int]) -> int:
    seen = 0
    for x in xs:
        if x == 0:
            break
        seen += 1
    else:
        seen = -1
    return 10 // (seen + 1)
