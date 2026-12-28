"""Small string utilities."""

ELLIPSIS = "..."


# ensures: len(result) <= len(s)
# ensures: implies(len(s) == 0, result == "")
def normalise_spaces(s: str) -> str:
    # collapse runs of whitespace into one space and trim both ends
    return " ".join(s.split())


# requires: max_len >= 3
# ensures: len(result) <= max_len
# ensures: implies(len(s) <= max_len, result == s)
# ensures: implies(len(s) > max_len, len(result) == max_len)
def truncate(s: str, max_len: int) -> str:
    if len(s) <= max_len:
        return s
    return s[: max_len - len(ELLIPSIS)] + ELLIPSIS


# requires: len(fill) == 1
# ensures: len(result) == max(len(s), width)
# ensures: implies(len(s) >= width, result == s)
def pad_left(s: str, width: int, fill: str) -> str:
    missing = width - len(s)
    if missing <= 0:
        return s
    return fill * missing + s


# requires: len(ch) == 1
# ensures: -1 <= result and result < len(s)
# ensures: implies(result >= 0, s[result] == ch)
# ensures: implies(result >= 0, forall(i, 0, result, s[i] != ch))
# ensures: implies(result == -1, forall(i, 0, len(s), s[i] != ch))
def find_char(s: str, ch: str) -> int:
    for i in range(len(s)):
        if s[i] == ch:
            return i
    return -1


# ensures: len(result) == 2
# ensures: len(result[0]) >= 1
# ensures: len(result[0]) + len(result[1]) + 1 == len(line)
# raises ValueError: forall(i, 0, len(line), line[i] != "=") or line[0] == "="
def parse_key_value(line: str) -> list[str]:
    idx = find_char(line, "=")
    if idx < 0:
        raise ValueError("missing '='")
    if idx == 0:
        raise ValueError("empty key")
    key = line[:idx]
    value = line[idx + 1 :]
    return [key, value]
