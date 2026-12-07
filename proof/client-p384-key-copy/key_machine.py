"""Concolic AArch64 execution with relocation checks on all native memory accesses."""

from dataclasses import dataclass

from binding import Calls
from triton import SOLVER, MemoryAccess
from width import Counterexample


@dataclass
class Region:
    address: int
    length: int
    base: object
    writable: bool


class Proof(Calls):
    def __init__(self, code):
        super().__init__(code)
        self.regions = {}
        self.facts = []

    def region(self, name, address, length, writable=True, fixed=False):
        if fixed:
            base = self.a.bv(address, 64)
        else:
            var = self.t.newSymbolicVariable(64, name)
            base = self.a.variable(var)
            self.t.setConcreteVariableValue(var, address)
        self.regions[name] = Region(address, length, base, writable)
        return base

    def store(self, name, offset, size, value):
        loc = MemoryAccess(self.regions[name].address + offset, size)
        if isinstance(value, int):
            self.t.concretizeMemory(loc)
            self.t.setConcreteMemoryValue(loc, value)
        else:
            self.t.assignSymbolicExpressionToMemory(self.t.newSymbolicExpression(value), loc)

    def load(self, name, offset, size):
        return self.t.getMemoryAst(MemoryAccess(self.regions[name].address + offset, size))

    def unknown(self, name, offset, size, seed, alias):
        return self.mem(self.regions[name].address + offset, size, seed, alias)

    def check(self, *facts):
        self.facts.extend(facts)

    def finish(self):
        # Triton's memory SSA is keyed by representative addresses. Prove every
        # access translates to the same object and offset at other disjoint bases.
        ordered = sorted(self.regions.values(), key=lambda region: region.address)
        for region in ordered:
            last = region.base + region.length
            self.domain.extend([region.base != 0, self.a.bvugt(last, region.base)])
        for i, region in enumerate(ordered):
            for other in ordered[i + 1 :]:
                if region.address + region.length > other.address:
                    raise ValueError("overlapping representative layout")
                self.domain.append(
                    self.a.lor(
                        [
                            self.a.bvule(region.base + region.length, other.base),
                            self.a.bvule(other.base + other.length, region.base),
                        ]
                    )
                )
        for is_write, accesses in [(False, self.reads), (True, self.writes)]:
            for addr, size in accesses:
                pos = addr.evaluate()
                matches = [
                    region
                    for region in ordered
                    if region.address <= pos and pos + size <= region.address + region.length
                ]
                if len(matches) != 1 or (is_write and not matches[0].writable):
                    raise Counterexample(f"memory access outside its frame at {pos:#x} size {size}")
                region = matches[0]
                self.check(addr == region.base + (pos - region.address))
        for solver in (SOLVER.BITWUZLA, SOLVER.Z3):
            self.t.setSolver(solver)
            super().check(*self.facts)
        return {"steps": self.steps, "reads": len(self.reads), "writes": len(self.writes)}

    def run(self, entry, stop, hooks):
        self.start(entry)
        while (pc := self.t.getConcreteRegisterValue(self.t.registers.pc)) != stop:
            if self.steps > 1500:
                raise ValueError("unexpected native cycle")
            if pc in hooks:
                hooks[pc]()
                continue
            if pc not in self.code:
                raise Counterexample(f"unexpected callee or error path {pc:#x}")
            self.step(pc)
            target = self.t.getConcreteRegisterValue(self.t.registers.pc)
            if self.reg("pc").isSymbolized():
                self.check(self.reg("pc") == target)

    def ret(self, address, result):
        # Callees may overwrite their own stack. Kill any remnants underneath
        # the calling SP, so later reads cannot rely on accidental preservation.
        sp = self.reg("sp")
        stack = self.regions["stack"]
        offset = sp.evaluate() - stack.address
        if not 0 <= offset <= stack.length or offset % 16:
            raise Counterexample("invalid call frame")
        self.check(sp == stack.base + offset, self.reg("x30") == address)
        for j in range(0, offset, 8):
            self.unknown("stack", j, 8, 0xA55A, f"callee_{address:x}_{self.steps}_{j}")

        self.skip(address, result)
