"""Pricing helpers. All money amounts are integer cents."""

BASIS_POINTS = 10000


# requires: price_cents >= 0
# requires: 0 <= percent and percent <= 100
# ensures: 0 <= result and result <= price_cents
# ensures: implies(percent == 0, result == price_cents)
# ensures: implies(percent == 100, result == 0)
def apply_discount(price_cents: int, percent: int) -> int:
    discount = price_cents * percent // 100
    return price_cents - discount


# requires: amount_cents >= 0
# requires: rate_bp >= 0
# ensures: result >= amount_cents
# ensures: implies(rate_bp == 0, result == amount_cents)
def add_tax(amount_cents: int, rate_bp: int) -> int:
    # tax rounded half up to the nearest cent
    tax = (amount_cents * rate_bp + BASIS_POINTS // 2) // BASIS_POINTS
    return amount_cents + tax


# requires: amount_cents >= 0
# ensures: result % 5 == 0
# ensures: abs(result - amount_cents) <= 2
def round_to_nickel(amount_cents: int) -> int:
    remainder = amount_cents % 5
    if remainder <= 2:
        return amount_cents - remainder
    return amount_cents + (5 - remainder)


# requires: forall(i, 0, len(prices), prices[i] >= 0)
# requires: forall(i, 0, len(quantities), quantities[i] >= 0)
# ensures: result >= 0
# ensures: implies(len(prices) == 0, result == 0)
# ensures: implies(len(prices) == 1, result == prices[0] * quantities[0])
# raises ValueError: len(prices) != len(quantities)
def cart_total(prices: list[int], quantities: list[int]) -> int:
    if len(prices) != len(quantities):
        raise ValueError("prices and quantities must have the same length")
    total = 0
    for i in range(len(prices)):
        total += prices[i] * quantities[i]
    return total


# requires: price_cents >= 0
# requires: 0 <= percent and percent <= 100
# requires: rate_bp >= 0
# ensures: result >= 0
# ensures: result % 5 == 0
# ensures: implies(percent == 100, result == 0)
def final_price(price_cents: int, percent: int, rate_bp: int) -> int:
    discounted = apply_discount(price_cents, percent)
    taxed = add_tax(discounted, rate_bp)
    return round_to_nickel(taxed)
