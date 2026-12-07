"""Symbolically execute the original AArch64 issuer up to the Linux ioctl."""

from dataclasses import dataclass
import hashlib
import struct

from triton import (
    ARCH,
    EXCEPTION,
    MODE,
    SOLVER,
    SOLVER_STATE,
    Instruction,
    MemoryAccess,
    TritonContext,
)

from wire_vectors import CAPACITIES, writes


ENTRY = 0xB139A4
SVC = 0xB891AC
ALLOC, FREE, REALLOC, ZEROED = 0xB0F1D4, 0xB0F1D8, 0xB0F1DC, 0xB0F1E0
WRITER = 0xB39FC0


class Counterexample(ValueError):
    """A concrete witness or a satisfiable symbolic negation violated a claim."""


@dataclass
class Region:
    name: str
    witness: int
    size: int
    pointer: object
    writable: bool


class Request:
    """Map symbolic addresses to disjoint concrete representatives for Triton memory.

    Every fetch, load, store, branch and allocator argument is checked against its
    symbolic expression before the trace is accepted. Removing dead regions lets
    a later allocation reuse their actual addresses.
    """

    def __init__(self, image):
        self.image = image
        self.t = TritonContext(ARCH.AARCH64)
        self.t.setMode(MODE.AST_OPTIMIZATIONS, True)
        self.t.setMode(MODE.CONSTANT_FOLDING, True)
        self.a = self.t.getAstContext()
        self.r = self.t.registers
        self.regions = []
        self.domain = []
        self.claims = []
        self.immutable = set()
        self.steps = []
        self.heap = []
        self.allocations = []
        self.writes = 0
        self.prefix = []
        self.hook_count = 0
        self.events = []
        self.solver_batches = {}
        self.cutpoints = []
        self.calls = []
        self.stack_low = 0
        self.segments = []
        offset = struct.unpack_from("<Q", image, 32)[0]
        stride, count = struct.unpack_from("<HH", image, 54)
        for i in range(count):
            kind, flags, off, addr, _, filesz, memsz, _ = struct.unpack_from(
                "<IIQQQQQQ", image, offset + stride * i
            )
            if kind == 1:
                self.segments.append((addr, memsz, off, filesz, flags))

    def static(self, address, size, flags):
        for base, _, off, filesz, actual in self.segments:
            if actual == flags and base <= address and address + size <= base + filesz:
                return self.image[off + address - base : off + address - base + size]
        raise ValueError(f"unmapped {flags=} {address=:#x} {size=}")

    def bv(self, value, width=64):
        return self.a.bv(value, width)

    def symbol(self, name, witness, bits=64):
        v = self.t.newSymbolicVariable(bits, name)
        node = self.a.variable(v)
        self.t.setConcreteVariableValue(v, witness)
        return node

    def reg(self, register, expr):
        self.t.assignSymbolicExpressionToRegister(
            self.t.newSymbolicExpression(expr), register
        )

    def mem(self, address, expr):
        m = MemoryAccess(address, expr.getBitvectorSize() // 8)
        self.t.assignSymbolicExpressionToMemory(self.t.newSymbolicExpression(expr), m)

    def region(self, name, witness, size, writable=True):
        p = self.symbol(name, witness)
        b = self.a
        end = p + self.bv(size)
        self.domain.extend([b.distinct(p, self.bv(0)), b.bvugt(end, p)])
        for base, length, *_ in self.segments:
            self.domain.append(
                b.lor([b.bvule(end, self.bv(base)), b.bvule(self.bv(base + length), p)])
            )
        for other in self.regions:
            self.domain.append(
                b.lor(
                    [
                        b.bvule(end, other.pointer),
                        b.bvule(other.pointer + self.bv(other.size), p),
                    ]
                )
            )
        region = Region(name, witness, size, p, writable)
        self.regions.append(region)
        return region

    def add(self, name, left, right):
        if isinstance(right, int):
            right = self.bv(right, left.getBitvectorSize())
        node = self.a.equal(left, right)
        if not node.evaluate():
            if not all(p.evaluate() for p in self.domain):
                raise ValueError("invalid allocation witness")
            raise Counterexample(
                f"{name} at step {len(self.steps)} ({self.steps[-1]:#x}): witness mismatch"
            )
        if node.isSymbolized():
            self.claims.append((name, node))

    def havoc(self, name):
        for suffix in [
            *(f"x{i}" for i in range(19)),
            "x30",
            *(f"q{i}" for i in range(32)),
            "n",
            "z",
            "c",
            "v",
        ]:
            r = getattr(self.r, suffix)
            self.t.symbolizeRegister(r, name + "_" + suffix)

    def initialize(self):
        for i in range(19, 30):
            self.t.symbolizeRegister(getattr(self.r, f"x{i}"), f"initial_x{i}")
        self.havoc("initial_volatile")
        self.stack = self.region("stack", 0x11000000, 1040)
        for i in range(self.stack.size):
            self.t.symbolizeMemory(
                MemoryAccess(self.stack.witness + i, 1), f"stack_byte_{i}"
            )
        self.domain.append(self.a.equal(self.stack.pointer & self.bv(15), self.bv(0)))
        self.reg(self.r.sp, self.stack.pointer + self.bv(self.stack.size))
        obj = self.region("issuer", 0x22000000, 8, False)
        source = self.region("binding", 0x33000000, 32, False)
        result = self.region("result", 0x44000000, 32)
        for i in range(obj.size):
            self.t.symbolizeMemory(MemoryAccess(obj.witness + i, 1), f"issuer_byte_{i}")
        self.fd = self.symbol("descriptor", 0xFFFFFFFF, 32)
        self.mem(obj.witness, self.fd)
        self.mem(obj.witness + 4, self.bv(0, 8))
        for i in range(result.size):
            self.t.symbolizeMemory(
                MemoryAccess(result.witness + i, 1), f"result_byte_{i}"
            )
        self.binding = []
        for i in range(32):
            b = self.symbol(f"binding_{i}", 0, 8)
            self.mem(source.witness + i, b)
            self.binding.append(b)
        self.pieces = [[self.bv(b, 8) for b in piece] for piece in writes(bytes(32))]
        self.pieces[7] = self.binding
        self.reg(self.r.x0, obj.pointer)
        self.reg(self.r.x1, source.pointer)
        self.reg(self.r.x8, result.pointer)
        self.reg(self.r.pc, self.bv(ENTRY))
        self.stack_low = self.stack.witness + self.stack.size
        # The concrete memory backing for immutable loads comes directly from the ELF.
        for p, n in [(0x200480, 16), (0x5EF691, 35), (0x5EF84D, 1)]:
            self.t.setConcreteMemoryAreaValue(p, self.static(p, n, 4))
            self.immutable.update(range(p, p + n))

    def locate(self, address, size):
        return next(
            (
                r
                for r in self.regions
                if r.witness <= address and address + size <= r.witness + r.size
            ),
            None,
        )

    def access(self, m, write):
        address, size = m.getAddress(), m.getSize()
        reg = self.locate(address, size)
        if reg:
            if write and not reg.writable:
                raise ValueError("write to read-only input " + reg.name)
            expected = reg.pointer + self.bv(address - reg.witness)
            if reg is self.stack:
                self.stack_low = min(self.stack_low, address)
        elif not write and all(
            p in self.immutable for p in range(address, address + size)
        ):
            expected = self.bv(address)
        else:
            raise ValueError(
                f"outside live memory: {self.steps[-1]:#x} {address:#x}+{size} write={write}"
            )
        self.add("write address" if write else "read address", m.getLeaAst(), expected)

    def word(self, name):
        return self.t.getRegisterAst(getattr(self.r, name))

    def allocation(self, pc):
        sizes = (32, 8, 16, 32, 64, 128, 12288)
        number = len(self.allocations)
        lr = self.word("x30")
        self.calls.append([pc, lr.evaluate()])
        self.add("allocator return PC", lr, lr.evaluate())
        if pc == FREE:
            old = self.heap[0]
            for i, byte in enumerate(self.binding):
                self.add(
                    "released binding",
                    self.at_pointer("binding copy", old.pointer + self.bv(i), 1),
                    byte,
                )
            self.add("free binding pointer", self.word("x0"), old.pointer)
            self.add("free size", self.word("x1"), 32)
            self.add("free alignment", self.word("x2"), 1)
            self.regions.remove(old)
            self.havoc("release_binding")
        else:
            new_size = sizes[number]
            want = ALLOC if number < 2 else ZEROED if number == 6 else REALLOC
            if pc != want:
                raise ValueError("unexpected allocation call")
            retained = []
            if pc == REALLOC:
                old = self.heap[-1]
                self.add("realloc pointer", self.word("x0"), old.pointer)
                self.add("realloc old size", self.word("x1"), old.size)
                self.add("realloc alignment", self.word("x2"), 1)
                self.add("realloc new size", self.word("x3"), new_size)
                retained = [
                    self.t.getMemoryAst(MemoryAccess(old.witness + i, 1))
                    for i in range(old.size)
                ]
                self.regions.remove(old)
            else:
                self.add("allocation size", self.word("x0"), new_size)
                self.add("allocation alignment", self.word("x1"), 1)
            reg = self.region(
                f"allocation_{number}", 0x55000000 + number * 0x10000, new_size
            )
            self.heap.append(reg)
            self.allocations.append((pc, new_size))
            if pc != ZEROED:
                for i in range(new_size):
                    self.mem(
                        reg.witness + i,
                        retained[i]
                        if i < len(retained)
                        else self.symbol(f"heap_{number}_byte_{i}", 0x43, 8),
                    )
            self.havoc(reg.name)
            self.reg(self.r.x0, reg.pointer)
        # Ordinary callees own the storage below their incoming SP. No byte there
        # may carry a live caller fact across the call, even if a future frame reuses it.
        limit = self.t.getConcreteRegisterValue(self.r.sp)
        self.add(
            "allocator SP",
            self.word("sp"),
            self.stack.pointer + self.bv(limit - self.stack.witness),
        )
        if not self.stack.witness <= limit <= self.stack.witness + self.stack.size:
            raise ValueError("allocator stack outside placement")
        for a in range(self.stack.witness, limit):
            self.t.symbolizeMemory(
                MemoryAccess(a, 1),
                f"scratch_{self.hook_count}_{a - self.stack.witness}",
            )
        self.hook_count += 1
        self.reg(self.r.pc, lr)

    def at_pointer(self, name, pointer, width):
        address = pointer.evaluate()
        area = self.locate(address, width)
        if area:
            normalized = area.pointer + self.bv(address - area.witness)
        elif all(p in self.immutable for p in range(address, address + width)):
            normalized = self.bv(address)
        else:
            raise ValueError("invalid checkpoint pointer: " + name)
        self.add(name, pointer, normalized)
        return self.t.getMemoryAst(MemoryAccess(address, width))

    def writer_entry(self):
        vec = self.word("x0")
        base = self.at_pointer("Vec data slot", vec + self.bv(8), 8)
        used = len(self.prefix)
        self.add(
            "Vec capacity", self.at_pointer("Vec", vec, 8), CAPACITIES[self.writes]
        )
        self.add(
            "Vec length", self.at_pointer("Vec length slot", vec + self.bv(16), 8), used
        )
        chunk = self.pieces[self.writes]
        self.add("writer count", self.word("x2"), len(chunk))
        for i, byte in enumerate(self.prefix):
            self.add(
                f"prefix byte {i}",
                self.at_pointer("Vec data", base + self.bv(i), 1),
                byte,
            )
        for i, byte in enumerate(chunk):
            self.add(
                f"append byte {used + i}",
                self.at_pointer("append source", self.word("x1") + self.bv(i), 1),
                byte,
            )
        self.events.append([used, CAPACITIES[self.writes], len(chunk)])
        self.prefix.extend(chunk)
        self.writes += 1

    def checkpoint(self, pc):
        if pc == 0xB33870 and self.writes == 11:
            # The antecedent of the existing last-field specialization includes
            # the field index, absent option, canonical prefix and successful capacity growth.
            self.add("public_key field name", self.word("x2"), 0x5EF6AA)
            self.add("public_key field name size", self.word("x3"), 10)
            self.add(
                "public_key absent",
                self.at_pointer("field option", self.word("x4"), 8),
                2**64 - 1,
            )
            self.add(
                "public_key field index",
                self.at_pointer("field index", self.word("x1") + self.bv(8), 4),
                2,
            )
            self.add("return to serde", self.word("x30"), 0xB33AE8 + 928)
            self.cutpoints.append(pc)
        elif pc == 0xB13ED0 + 88:
            stack = self.word("sp")
            req = self.heap[-1]
            for off, value in [
                (96, 128),
                (104, req.pointer),
                (112, 77),
                (160, 2**64 - 1),
            ]:
                self.add(
                    "serializer status and Vec",
                    self.at_pointer("driver slot", stack + self.bv(off), 8),
                    value,
                )
            for off, value in [
                (0, 32),
                (8, self.heap[0].pointer),
                (24, 2**64 - 1),
                (48, 2**64 - 1),
            ]:
                self.add(
                    "driver input",
                    self.at_pointer("Request", self.word("x22") + self.bv(off), 8),
                    value,
                )
            for i, byte in enumerate(self.prefix):
                self.add(
                    "serializer return byte",
                    self.at_pointer("encoded request", req.pointer + self.bv(i), 1),
                    byte,
                )
            self.cutpoints.append(pc)
        elif pc == 0xB13ED0 + 324:
            self.add(
                "response allocation return", self.word("x0"), self.heap[-1].pointer
            )
            self.add("encoded vector pointer", self.word("x20"), self.heap[-2].pointer)
            self.add("encoded vector length", self.word("x24"), 77)
            self.cutpoints.append(pc)

    def run(self):
        self.initialize()
        while len(self.steps) < 8000:
            pc = self.t.getConcreteRegisterValue(self.r.pc)
            self.add("next PC", self.word("pc"), pc)
            if pc == SVC:
                break
            self.steps.append(pc)
            self.checkpoint(pc)
            self.add("SP alignment", self.word("sp") & self.bv(15), 0)
            if pc in (ALLOC, FREE, REALLOC, ZEROED):
                self.allocation(pc)
                continue
            if pc == WRITER:
                self.writer_entry()
            ins = Instruction(pc, self.static(pc, 4, 5))
            if self.t.processing(ins) != EXCEPTION.NO_FAULT:
                raise ValueError("unsupported AArch64 instruction: " + str(ins))
            for m, _ in ins.getLoadAccess():
                self.access(m, False)
            for m, _ in ins.getStoreAccess():
                self.access(m, True)
        else:
            raise ValueError("SVC not reached")
        for path in self.t.getPathConstraints():
            predicate = path.getTakenPredicate()
            if not predicate.evaluate():
                raise ValueError("unreachable branch witness")
            self.claims.append((f"branch at {path.getSourceAddress():#x}", predicate))
        self.add(
            "SVC stack",
            self.word("sp"),
            self.stack.pointer + self.bv(self.stack.size - 592),
        )
        self.add("syscall", self.word("x8"), 29)
        self.add("fd", self.word("x0"), self.a.sx(32, self.fd))
        self.add("ioctl number", self.word("x1"), 0xFFFFFFFFC0200A00)
        self.add(
            "ioctl iovecs",
            self.word("x2"),
            self.stack.pointer + self.bv(self.stack.size - 520),
        )
        req, resp = self.heap[-2:]
        for i, value in enumerate([req.pointer, 77, resp.pointer, 12288]):
            self.add(
                "iovec",
                self.t.getMemoryAst(
                    MemoryAccess(self.stack.witness + self.stack.size - 520 + 8 * i, 8)
                ),
                value,
            )
        expected = [b for chunk in self.pieces for b in chunk]
        if len(expected) != 77:
            raise ValueError("wrong reference length")
        for i, value in enumerate(expected):
            self.add(
                f"wire byte {i}",
                self.t.getMemoryAst(MemoryAccess(req.witness + i, 1)),
                value,
            )
        if (
            self.static(SVC, 4, 5) != bytes.fromhex("010000d4")
            or self.writes != 14
            or len(self.allocations) != 7
            or self.hook_count != 8
        ):
            raise ValueError("unexpected syscall, allocation or serializer path")
        if self.cutpoints != [0xB33870, 0xB13ED0 + 88, 0xB13ED0 + 324]:
            raise ValueError("missing native serde or driver cutpoint")
        return self.verify()

    def verify(self):
        domain = self.a.land(self.domain)
        if not domain.evaluate():
            raise ValueError("invalid placement witness")
        for name, solver in [("Z3", SOLVER.Z3), ("Bitwuzla", SOLVER.BITWUZLA)]:
            self.t.setSolver(solver)
            self.solver_batches[name] = self.verify_groups(domain)
        # All four reallocation returns may coincide with, or differ from, the
        # retired allocation. Exhibit every one of those placement patterns.
        for moves in range(16):
            last = self.heap[1].witness
            for i, area in enumerate(self.heap[2:6]):
                if moves & (1 << i):
                    last = area.witness
                self.t.setConcreteVariableValue(
                    area.pointer.getSymbolicVariable(), last
                )
            if not domain.evaluate():
                raise ValueError("excluded a valid reallocation placement")
        for area in self.heap[2:6]:
            self.t.setConcreteVariableValue(
                area.pointer.getSymbolicVariable(), area.witness
            )
        executed = [pc for pc in self.steps if pc not in (ALLOC, FREE, REALLOC, ZEROED)]
        return dict(
            witnessed_reallocation_patterns=16,
            executed_code_sha256=hashlib.sha256(
                b"".join(
                    struct.pack("<Q", pc) + self.static(pc, 4, 5)
                    for pc in [*executed, SVC]
                )
            ).hexdigest(),
            instructions=len(self.steps) - self.hook_count,
            writer_calls=self.events,
            allocations=self.allocations,
            allocator_calls=self.calls,
            cutpoints=self.cutpoints,
            path_predicates=len(self.t.getPathConstraints()),
            solver_batches=self.solver_batches,
            symbolic_conditions=len(self.claims),
            stack_bytes=self.stack.size + self.stack.witness - self.stack_low,
            trace_sha256=hashlib.sha256(
                b"".join(struct.pack("<Q", p) for p in self.steps)
            ).hexdigest(),
        )

    def verify_groups(self, domain):
        batches = 0
        for i in range(0, len(self.claims), 100):
            batches += 1
            group = self.claims[i : i + 100]
            bad = (
                self.a.lnot(self.a.land([node for _, node in group]))
                if len(group) > 1
                else self.a.lnot(group[0][1])
            )
            _, status, _ = self.t.getModel(
                self.a.land([domain, bad]), status=True, timeout=15000
            )
            if status != SOLVER_STATE.UNSAT:
                for name, node in group:
                    _, st, _ = self.t.getModel(
                        self.a.land([domain, self.a.lnot(node)]),
                        status=True,
                        timeout=15000,
                    )
                    if st == SOLVER_STATE.SAT:
                        raise Counterexample(
                            f"unproved {name}: solver status {st}: {node}"
                        )
                raise ValueError(f"failed grouped solver check {status}")
        return batches
