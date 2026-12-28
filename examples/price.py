# requires: price >= 0
# ensures: 0 <= result <= price
def discounted(price: int, off: int) -> int:
    off = min(off, 100)
    return price - price * off // 100
