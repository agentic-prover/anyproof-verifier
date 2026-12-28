"""Test the decoder with real compiled blocks and single-instruction changes."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ap import kernel, update_caller


def sample(xs):
    raw = ("from cart import fill as apply\n\ndef order():\n"
           f"    items = {xs}\n    apply(items, 0, {len(xs)}, -3)\n    assert items == {xs}\n")
    return update_caller.compiled(raw.encode(), "order", {"unit": "fill"})


def check(examples):
    root = Path(kernel.__file__).parent
    syntax = (root / "SequenceSource.lean").read_text().split("def declaration")[0]
    mode = (root / "Fill.lean").read_text().split("inductive FillMode")[1].split("def fillHeader")[0]
    args = (root / "FillBoundary.lean").read_text().split("def updateArgs")[1].split("def updateCaller")[0]
    decoder = (root / "UpdateCaller.lean").read_text().split("def updateLink")[0]
    text = (syntax + "inductive FillMode" + mode + "def updateArgs" + args + "end AnyProof.Flow\n" +
            decoder + "end AnyProof.Flow\nopen AnyProof.Flow\n")
    names = set()
    for i, expr in enumerate(examples):
        name = f"checkedBlock{i}"
        names.add(name)
        text += f"theorem {name} : {expr} := by decide\n#print axioms {name}\n"
    kernel.check_lean_module(text, names)


@unittest.skipUnless(sys.implementation.name == "cpython" and sys.version_info[:2] == (3, 12)
                     and kernel.LEAN.is_file(), "Requires Lean and CPython 3.12")
class CallerCode(unittest.TestCase):
    def test_update_caller_literals(self):
        examples = []
        for xs in ([], [1], [1, -3], [1, -3, 1], list(range(32))):
            _, _, pool, words = sample(xs)
            examples.append(f"decodeUpdate [{pool}] {words} = some ⟨{xs}, [0, {len(xs)}, -3], some {xs}⟩")
        check(examples)
        for bad in (False, (1, True), (1, None), 1.0, "1"):
            with self.assertRaises(ValueError):
                update_caller.constant(bad)

    def test_update_caller_instruction_drift(self):
        tables, module, pool, words = sample([2, 4, 8])
        cases = []
        for old, new in [((103, 0), (103, 1)), ((162, 1), (162, 2)), ((125, 0), (125, 1)),
                         ((116, 1), (116, 0)), ((0, 0), (0, 1)), ((124, 0), (124, 1)),
                         ((171, 4), (171, 3)), ((1, 0), (9, 0)), ((107, 40), (107, 92)),
                         ((115, 2), (115, 1)), ((74, 0), (9, 0)), ((130, 1), (130, 0)),
                         ((121, 0), (121, 1))]:
            changed = words.copy()
            changed[words.index(old)] = new
            cases.append(f"decodeUpdate [{pool}] {changed} = none")
        cases.append(f"decodeUpdate [{pool}] {words[:-1]} = none")
        wrong = pool.replace(".scalar (-3)", ".scalar (3)")
        self.assertNotEqual(wrong, pool)
        cases.append(f"decodeUpdate [{wrong}] {words} ≠ some ⟨[2,4,8], [0,3,-3], some [2,4,8]⟩")
        ids = " ".join(str(list(n.encode())) for n in ("cart", "fill", "apply", "order", "items"))
        cases.append(f"updateBindings {ids} {tables} {module} = true")
        for op, slot in [(108, 1), (109, 0), (90, 3)]:
            changed = module.copy()
            i = next(i for i, pair in enumerate(module) if pair[0] == op)
            changed[i] = (op, slot)
            cases.append(f"updateBindings {ids} {tables} {changed} = false")
        check(cases)
