"""Specialize the native Euclidean reduction proof to the selected field prime."""

from unittest.mock import patch

import proof as remainder
from layout import require
from machine import Machine, constant
from words import solve


def prove(solver, code, entries, p):
    # Leave the old limb pointers of the result and all four acquired scratch
    # objects completely unreadable until a successful materializing helper.
    # In particular, the initial result need not have a preallocated array.
    targets = {
        remainder.DST,
        remainder.QUOT,
        remainder.TMP,
        remainder.NUM,
        remainder.DEN,
    }
    expand = int(entries["bn_wexpand"]["pc"], 16)
    copy = int(entries["BN_copy"]["pc"], 16)
    original_init = remainder.initialize
    instances = []

    class Storage(Machine):
        def __init__(self, instructions):
            super().__init__(instructions)
            self.seeded = set()
            self.created = set()

        def store(self, address, value):
            if address in targets and address not in self.seeded and value.size == 64:
                self.seeded.add(address)
                return
            super().store(address, value)

        def run(self, pc, end, hook=lambda m, d: False):
            def materialize(m, target):
                if target in (expand, copy):
                    obj = self.addr(self.read("x0"))
                    if obj in targets and obj not in self.created:
                        self.store(obj, constant(remainder.DATA[obj]))
                        self.created.add(obj)
                return hook(m, target)

            super().run(pc, end, materialize)

    def fresh(instructions, symbolic_saved=False):
        m = original_init(instructions, symbolic_saved, machine_type=Storage)
        instances.append(m)
        return m

    remainder.partitions(solver)
    remainder.quotient_word(solver, code)
    remainder.correct_top(solver, code)
    remainder.scratch_separation(solver, code)
    touched = set()
    with patch.object(remainder, "N", p), patch.object(remainder, "initialize", fresh):
        for case in remainder.CASES:
            touched.update(
                remainder.success(solver, code, entries, *case, separate=True)
            )
    require(all(m.created == targets for m in instances), "missing storage acquisition")
    solve(
        solver,
        "QF_LIA",
        ["(declare-const x Int)"],
        [f"(and (<= 0 x) (< x {1 << 384}))"],
        f"(= (mod x {p}) (ite (< x {p}) x (- x {p})))",
    )
    return {
        "modulus": format(p, "x"),
        "symbolic_input_classes": len(instances),
        "distinct_addresses": len(touched),
        "first_materialized_objects": len(targets),
        "entry": "BN_nnmod",
        "result": "normalized nonnegative x mod p; unchanged for x<p",
    }
