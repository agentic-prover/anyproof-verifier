"""Input validators."""

MIN_PORT = 1
MAX_PORT = 65535
USERNAME_MIN = 3
USERNAME_MAX = 16


# ensures: result == (MIN_PORT <= port and port <= MAX_PORT)
def is_valid_port(port: int) -> bool:
    return MIN_PORT <= port <= MAX_PORT


# ensures: result == port
# raises ValueError: port < MIN_PORT or port > MAX_PORT
def check_port(port: int) -> int:
    if not is_valid_port(port):
        raise ValueError("port out of range")
    return port


# ensures: result == value
# ensures: 0.0 <= result and result <= 100.0
# raises ValueError: value < 0.0 or value > 100.0
def check_percentage(value: float) -> float:
    if value < 0.0 or value > 100.0:
        raise ValueError("percentage must be between 0 and 100")
    return value


# ensures: implies(result, len(name) >= USERNAME_MIN and len(name) <= USERNAME_MAX)
# ensures: implies(result, "a" <= name[0] and name[0] <= "z")
# ensures: implies(result, forall(i, 0, len(name), ("a" <= name[i] and name[i] <= "z") or ("0" <= name[i] and name[i] <= "9") or name[i] == "_"))
def is_valid_username(name: str) -> bool:
    if len(name) < USERNAME_MIN or len(name) > USERNAME_MAX:
        return False
    first = name[0]
    if not ("a" <= first <= "z"):
        return False
    for ch in name:
        is_letter = "a" <= ch <= "z"
        is_digit = "0" <= ch <= "9"
        if not (is_letter or is_digit or ch == "_"):
            return False
    return True


# ensures: result == forall(i, 0, len(values), lo <= values[i] and values[i] <= hi)
def all_in_range(values: list[int], lo: int, hi: int) -> bool:
    for v in values:
        if v < lo or v > hi:
            return False
    return True
