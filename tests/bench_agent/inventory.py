"""Inventory items and stock operations."""

from dataclasses import dataclass


@dataclass
class Item:
    sku: str
    name: str
    unit_cents: int
    quantity: int
    reorder_level: int

    # ensures: result == self.unit_cents * self.quantity
    def value(self) -> int:
        return self.unit_cents * self.quantity

    # ensures: result == (self.quantity <= self.reorder_level)
    def needs_reorder(self) -> bool:
        return self.quantity <= self.reorder_level


# ensures: result.quantity == item.quantity - amount
# ensures: result.quantity >= 0
# ensures: result.sku == item.sku and result.unit_cents == item.unit_cents
# raises ValueError: amount < 0 or amount > item.quantity
def remove_stock(item: Item, amount: int) -> Item:
    if amount < 0:
        raise ValueError("amount must not be negative")
    if amount > item.quantity:
        raise ValueError("not enough stock")
    return Item(
        sku=item.sku,
        name=item.name,
        unit_cents=item.unit_cents,
        quantity=item.quantity - amount,
        reorder_level=item.reorder_level,
    )


# ensures: result >= 0
# ensures: implies(item.quantity > item.reorder_level, result == 0)
# ensures: implies(item.quantity <= item.reorder_level and target >= item.quantity, result == target - item.quantity)
def restock_amount(item: Item, target: int) -> int:
    if not item.needs_reorder():
        return 0
    missing = target - item.quantity
    if missing < 0:
        return 0
    return missing


# ensures: 0 <= result and result <= len(stock)
# ensures: implies(len(stock) == 0, result == 0)
def count_low_stock(stock: dict[str, int], threshold: int) -> int:
    count = 0
    for sku in stock:
        if stock[sku] <= threshold:
            count += 1
    return count
