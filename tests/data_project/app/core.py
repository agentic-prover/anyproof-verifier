from .util import clamp, half, ratio, remember, where, LIMIT
from . import util
from app.util import half as halve


# ensures: 0 <= result and result <= 100
def percent(x: int) -> int:
    return clamp(x, 0, LIMIT)

# ensures: result <= 50
def half_percent(x: int) -> int:
    return halve(percent(x))

def share(total: int, parts: int) -> int:
    return util.ratio(total, parts)

def log(x: int) -> int:
    return remember(x)

def place(x: int) -> str:
    return where()
