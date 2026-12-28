"""Scheduling helpers. Times are integer minutes since midnight."""

MINUTES_PER_DAY = 1440
OPEN_MINUTE = 540  # 09:00
CLOSE_MINUTE = 1020  # 17:00


# requires: 0 <= minute_of_day and minute_of_day < MINUTES_PER_DAY
# ensures: 0 <= result and result < MINUTES_PER_DAY
# ensures: (result - minute_of_day - delta) % MINUTES_PER_DAY == 0
def add_minutes(minute_of_day: int, delta: int) -> int:
    return (minute_of_day + delta) % MINUTES_PER_DAY


# requires: start_a <= end_a
# requires: start_b <= end_b
# ensures: result == (start_a < end_b and start_b < end_a)
def intervals_overlap(start_a: int, end_a: int, start_b: int, end_b: int) -> bool:
    # half-open intervals [start, end): touching ends do not overlap
    if end_a <= start_b:
        return False
    if end_b <= start_a:
        return False
    return True


# ensures: OPEN_MINUTE <= result and result <= CLOSE_MINUTE
# ensures: implies(OPEN_MINUTE <= minute and minute <= CLOSE_MINUTE, result == minute)
def clamp_to_opening(minute: int) -> int:
    if minute < OPEN_MINUTE:
        return OPEN_MINUTE
    if minute > CLOSE_MINUTE:
        return CLOSE_MINUTE
    return minute


# ensures: 0 <= result and result <= end - start
# ensures: result <= CLOSE_MINUTE - OPEN_MINUTE
# ensures: implies(OPEN_MINUTE <= start and end <= CLOSE_MINUTE, result == end - start)
# raises ValueError: end < start
def open_duration(start: int, end: int) -> int:
    if end < start:
        raise ValueError("end before start")
    return clamp_to_opening(end) - clamp_to_opening(start)


# requires: len(starts) == len(ends)
# requires: forall(i, 0, len(starts), starts[i] <= ends[i])
# ensures: result >= 0
# ensures: result <= len(starts) * (CLOSE_MINUTE - OPEN_MINUTE)
def total_open_minutes(starts: list[int], ends: list[int]) -> int:
    total = 0
    i = 0
    while i < len(starts):
        total += open_duration(starts[i], ends[i])
        i += 1
    return total
