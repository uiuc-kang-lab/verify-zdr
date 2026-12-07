"""Specialize the native wide Euclidean-division recurrence to the field and single-word spills."""

import json
from pathlib import Path
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "client-p384-wide-remainder"))
import kernel
import driver
import proof as division
from dispatch import P

sys.path.append(str(HERE.parent / "client-p384-products"))
import words


def run(path, solver):
    entries, code = division.linked(path)
    if (P >> 256) != ((1 << 128) - 1):
        raise ValueError("field lacks required leading estimator words")
    # The carry proof for the word product already reads each pair before
    # storing its output. Replay it on exactly coincident source/destination.
    pc = int(entries["bn_mul_words"]["pc"], 16)

    class InPlace(words.WordMachine):
        def run(self, start, end, hook=lambda machine, target: False):
            if self.readonly != self.writable:
                raise ValueError("the two spans must coincide exactly")
            self.readonly = []
            super().run(start, end, hook)

    with patch.object(words, "D", words.A), patch.object(words, "WordMachine", InPlace):
        product = {n: words.row(solver, code, pc, n, False) for n in range(1, 7)}
        for n in product:
            words.polynomial(solver, n, False)
    # The same normalized top two divisor words drive the pinned quotient
    # estimator. Low divisor words enter both the estimation bounds and the
    # full seven-word correction, and must be replaced consistently.
    targets = {division.DST, division.QUOT, division.TMP, division.NUM, division.DEN}
    expand = int(entries["bn_wexpand"]["pc"], 16)
    copy = int(entries["BN_copy"]["pc"], 16)
    instances = []

    class PreserveFlags(driver.WideMachine):
        def store(self, address, value):
            if address < division.DST + 24 and division.DST + 20 < address + value.size // 8:
                raise ValueError("field remainder changed returned operand flags")
            super().store(address, value)

    initialize = division.initialize

    def guarded_normalizer(instructions):
        return initialize(instructions, machine_type=PreserveFlags)

    with patch.object(division, "initialize", guarded_normalizer):
        normalizer_widths = division.correct_top(solver, code)

    class Materialized(PreserveFlags):
        def __init__(self, instructions):
            super().__init__(instructions)
            self.seeded = set()
            self.created = set()
            instances.append(self)

        def store(self, address, value):
            if address in targets and address not in self.seeded and value.size == 64:
                self.seeded.add(address)
                return
            super().store(address, value)

        def run(self, start, end, hook=lambda machine, target: False):
            def materialize(machine, target):
                if target in (expand, copy):
                    obj = self.addr(self.read("x0"))
                    if obj in targets and obj not in self.created:
                        self.store(obj, division.constant(division.DATA[obj]))
                        self.created.add(obj)
                return hook(machine, target)

            super().run(start, end, materialize)

    with (
        patch.object(kernel, "N", P),
        patch.object(driver, "N", P),
        patch.object(division, "N", P),
        patch.object(driver, "WideMachine", Materialized),
    ):
        kernel.math_digit(solver)
        cases = {}
        windows = {}
        for t in range(8):
            count = kernel.recurrence(solver, t)
            walked = driver.schedule(solver, code, entries, t)
            if count != walked:
                raise ValueError("different actual field quotient window count")
            cases[t] = count
        for i in range(2):
            windows[i] = kernel.paths(solver, code, "estimate", i)
    if not all(m.created == targets for m in instances):
        raise ValueError("unmaterialized remainder storage")
    return dict(
        retained_destination_flags=True,
        normalizer_output_widths=normalizer_widths,
        original_old_pointers_unreadable=True,
        aliased_word_product_addresses=product,
        field_division_windows=cases,
        verified_estimator_paths=windows,
    )


if __name__ == "__main__":
    print(json.dumps(run(Path(sys.argv[1]), Path(sys.argv[2])), sort_keys=True))
