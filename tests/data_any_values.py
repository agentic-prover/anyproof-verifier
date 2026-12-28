from typing import Any, Dict, List


def title(rec: Dict[str, Any]) -> str:
    return rec["title"]

def title_ok(rec: Dict[str, Any]) -> str:
    return str(rec.get("title", ""))

def count(rows: List[Dict[str, Any]]) -> int:
    n = 0
    for r in rows:
        if r.get("ok"):
            n += 1
    return n

def size(x: Any) -> int:
    return len(x)

def describe(x: Any) -> str:
    if x is None:
        return "none"
    if isinstance(x, bool):
        return "flag"
    if isinstance(x, (int, float)):
        return "number"
    if isinstance(x, str):
        return "text"
    return "other"

def total(d: dict) -> int:
    return sum(d.values())

def first(xs: list) -> Any:
    return xs[0] if xs else None
