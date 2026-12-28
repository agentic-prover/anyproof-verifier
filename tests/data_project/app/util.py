import os

LIMIT = 100
STATE = []


# requires: lo <= hi
# ensures: lo <= result and result <= hi
def clamp(x: int, lo: int, hi: int) -> int:
    return lo if x < lo else hi if x > hi else x


def half(x: int) -> int:
    return x // 2


def ratio(a: int, b: int) -> int:
    return a // b


def remember(x: int) -> int:
    STATE.append(x)
    return len(STATE)


def where() -> str:
    return os.getcwd()
