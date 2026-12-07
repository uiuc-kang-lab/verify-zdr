"""Positive call events at the original public wNAF row boundary."""
from itertools import product
from types import FunctionType

import loop
import mulpath as w
from width import Counterexample


class RowRun(w.Run):
    """Record only the public caller's point-copy and blinding API arguments."""

    def __init__(self, code, symbols):
        super().__init__(code, symbols)
        self.copy_sources = []
        self.wrappers = 0
        self.methods = 0
        self.events = []

    def one(self, pc):
        if pc == self.sym["EC_POINT_copy"][0]:
            self.check(self.reg("x0") == w.OUT)
            self.events.append("copy")
            self.copy_sources.append(self.nodes[self.pointer(1)])
        if pc == self.sym["ossl_ec_point_blind_coordinates"][0]:
            self.args(w.GROUP, w.OUT, w.CTX)
            self.check(self.reg("x30") == 0x3c999c)
            self.events.append("wrapper")
            self.wrappers += 1
        if pc == self.sym["ossl_ec_GFp_simple_blind_coordinates"][0]:
            self.args(w.GROUP, w.OUT, w.CTX)
            self.events.append("method")
            self.methods += 1
        super().one(pc)


def transitions(code, symbols, method, table):
    outcomes = []
    for row, empty, inverted in product(range(2), (False, True), (False, True)):
        letters = [0, *range(1, 16, 2), *range(-1, -16, -2)]
        for digit, exhausted in [(d, False) for d in letters] + [(0, True)]:
            runs = []

            def factory(body, sym):
                machine = RowRun(body, sym)
                runs.append(machine)
                return machine

            visit = FunctionType(loop.digit.__code__, {**loop.digit.__globals__, "Run": factory})
            visit(code, symbols, method, table, row, empty, inverted, digit, exhausted)
            machine, = runs
            required = int(empty and bool(digit) and not exhausted)
            if machine.events != (["copy", "wrapper", "method"] if required else []):
                raise Counterexample("wrong first-use event order")
            if machine.wrappers != required or machine.methods != required:
                raise Counterexample("row controls a different number of first-use calls")
            parent = w.POINTS[(w.Q, w.G)[row]]
            sources = [w.scale(abs(digit), parent)] if required else []
            if machine.copy_sources != sources:
                raise Counterexample("first copied point differs from selected odd multiple")
            outcomes.append({
                "row": row, "entered_empty": empty, "sign": inverted, "digit": digit,
                "exhausted": exhausted, "calls": machine.methods, "left_empty": bool(machine.pointer(19))
            })
    if any(o["left_empty"] != (o["entered_empty"] and not o["calls"]) for o in outcomes):
        raise Counterexample("row's empty flag disagrees with its successful call count")
    # Independent false specifications checked on the same original positive instructions.
    false_predictions = {
        "every_nonzero_digit": lambda r: int(bool(r["digit"])),
        "only_public_key_row": lambda r: int(bool(r["digit"]) and r["entered_empty"] and r["row"] == 0),
        "only_generator_row": lambda r: int(bool(r["digit"]) and r["entered_empty"] and r["row"] == 1),
        "empty_on_exhaustion_calls": lambda r: int(r["entered_empty"] and (r["exhausted"] or bool(r["digit"])))
    }
    rejected = {name: sum(o["calls"] != rule(o) for o in outcomes) for name, rule in false_predictions.items()}
    if min(rejected.values()) <= 0:
        raise ValueError("an incorrect count rule matched the native rows")
    return {"row_cases": len(outcomes), "copy_then_blind_cases": sum(o["calls"] for o in outcomes),
            "counterclaim_disagreements": rejected}
