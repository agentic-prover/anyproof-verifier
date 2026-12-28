"""Basic statistics over lists of numbers."""


# ensures: implies(len(xs) == 0, result == 0)
# ensures: implies(len(xs) == 1, result == xs[0])
# ensures: implies(forall(i, 0, len(xs), xs[i] >= 0), result >= 0)
def total(xs: list[int]) -> int:
    acc = 0
    for x in xs:
        acc += x
    return acc


# ensures: implies(len(xs) == 1, result == xs[0])
# ensures: implies(forall(i, 0, len(xs), xs[i] >= 0), result >= 0)
# raises ValueError: len(xs) == 0
def mean(xs: list[int]) -> float:
    if len(xs) == 0:
        raise ValueError("mean of empty list")
    return total(xs) / len(xs)


# ensures: implies(len(xs) == 1, result == xs[0])
# ensures: implies(len(xs) == 2, result == (xs[0] + xs[1]) / 2)
# raises ValueError: len(xs) == 0
def median(xs: list[float]) -> float:
    if len(xs) == 0:
        raise ValueError("median of empty list")
    ordered = sorted(xs)
    mid = len(ordered) // 2
    if len(ordered) % 2 == 1:
        return ordered[mid]
    return (ordered[mid - 1] + ordered[mid]) / 2


# requires: len(xs) > 0
# ensures: len(result) == 2
# ensures: result[0] <= result[1]
# ensures: forall(i, 0, len(xs), result[0] <= xs[i] and xs[i] <= result[1])
def min_max(xs: list[int]) -> list[int]:
    lo = xs[0]
    hi = xs[0]
    for i in range(1, len(xs)):
        if xs[i] < lo:
            lo = xs[i]
        elif xs[i] > hi:
            hi = xs[i]
    return [lo, hi]


# ensures: len(result) == len(xs)
# ensures: implies(len(xs) > 0, result[0] == xs[0])
# ensures: forall(i, 1, len(xs), result[i] == result[i - 1] + xs[i])
def running_totals(xs: list[int]) -> list[int]:
    out: list[int] = []
    acc = 0
    for x in xs:
        acc += x
        out.append(acc)
    return out
