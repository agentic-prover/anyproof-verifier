"""Pagination helpers. Pages are numbered from 1."""


# requires: total_items >= 0
# requires: page_size > 0
# ensures: result >= 0
# ensures: result * page_size >= total_items
# ensures: (result - 1) * page_size < total_items
def page_count(total_items: int, page_size: int) -> int:
    return (total_items + page_size - 1) // page_size


# requires: page >= 1
# requires: page_size > 0
# ensures: result == (page - 1) * page_size
# ensures: result >= 0
def page_offset(page: int, page_size: int) -> int:
    return (page - 1) * page_size


# requires: total_items >= 0
# requires: page_size > 0
# ensures: result >= 1
# ensures: result <= max(1, (total_items + page_size - 1) // page_size)
# ensures: implies(page >= 1 and page * page_size <= total_items, result == page)
def clamp_page(page: int, total_items: int, page_size: int) -> int:
    last = page_count(total_items, page_size)
    if last < 1:
        last = 1
    if page < 1:
        return 1
    if page > last:
        return last
    return page


# requires: page >= 1
# requires: total_items >= 0
# requires: page_size > 0
# ensures: len(result) == 2
# ensures: 0 <= result[0] and result[0] <= result[1] and result[1] <= total_items
# ensures: result[1] - result[0] <= page_size
def slice_bounds(page: int, total_items: int, page_size: int) -> list[int]:
    start = page_offset(page, page_size)
    if start > total_items:
        start = total_items
    end = start + page_size
    if end > total_items:
        end = total_items
    return [start, end]


# ensures: len(result) <= page_size
# ensures: len(result) <= len(items)
# ensures: implies(page == 1 and len(items) <= page_size, len(result) == len(items))
# raises ValueError: page < 1 or page_size < 1
def page_items(items: list[int], page: int, page_size: int) -> list[int]:
    if page < 1 or page_size < 1:
        raise ValueError("page and page_size must be positive")
    bounds = slice_bounds(page, len(items), page_size)
    out: list[int] = []
    for i in range(bounds[0], bounds[1]):
        out.append(items[i])
    return out
