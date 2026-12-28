"""Pin the contract consumed by the source proof through compiled checking."""
from dataclasses import dataclass

from . import contracts, verified
from .core import require


@dataclass(frozen=True)
class Inputs:
    # An empty digest denotes absence. None would disable contracts.load's check.
    record: str
    revision: tuple

    @classmethod
    def capture(cls, db, path):
        record = contracts.record_digest(db, db.relative(path))
        return cls(record, contracts.checker_revision())

    def source(self, db, path, symbol, claim, rules):
        # An outer before/after comparison alone misses a transient replacement
        # while the source checker reads helper requirements.
        return verified.check(db, path, symbol, claim, rules, expected_record=self.record)

    def validate(self, db, path):
        require(self == Inputs.capture(db, path),
                "Contract or proof checker changed during compiled verification. Retry.")
