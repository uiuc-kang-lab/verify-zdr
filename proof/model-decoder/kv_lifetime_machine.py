"""A64 write-footprint interpreter for the BF16 last-layer and reset paths."""

from collections import Counter
from dataclasses import dataclass

from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
from capstone.arm64 import (
    ARM64_OP_FP,
    ARM64_OP_IMM,
    ARM64_OP_MEM,
    ARM64_OP_REG,
    ARM64_SFT_LSL,
)

from transition import Address as A

STEP = 0xB3DCFC
ATTENTION_RETURN = 0xB3F044
MATVEC = 0xB3F6B4
NORM = 0xB3A6C0
SILU = 0xB3A9D4
RESET = 0xB3F660
MEMSET = 0xB8D3B0
VOCAB = 151936
WEIGHTS = 1192099840
MASK = 2**64 - 1
PURE_FP = set(
    "add sub movi mvni dup fmov fneg fmul fabs fcmgt bit cmhi fadd fcvtzs smax cmgt smin eor scvtf shl fsub bic and bsl bif fdiv fcmeq fcmge orr neg not ushr sshr xtn fmla fmls fmax fmin".split()
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def decoded(code, start):
    decoder = Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    result = {ins.address: ins for ins in decoder.disasm(bytes(code), start)}
    require(len(result) * 4 == len(code), "incomplete AArch64 disassembly")
    return result


def register(ins, op):
    name = ins.reg_name(op.reg)
    return {"fp": "x29", "lr": "x30"}.get(name, name)


def shifted(value, op):
    require(op.shift.type in (0, ARM64_SFT_LSL), "unhandled register shift")
    return value if op.shift.value == 0 else value << op.shift.value


def plus(value, offset):
    return value.plus(offset) if isinstance(value, A) else (value + offset) & MASK


def width(name):
    return {"x": 8, "w": 4, "q": 16, "d": 8, "s": 4}[name[0]]


def scalar(name):
    return name.startswith(("x", "w")) or name == "sp"


@dataclass(frozen=True)
class Opaque:
    name: str


def vector_only(ins):
    args = ins.operands
    return (
        ins.mnemonic in PURE_FP
        and args
        and args[0].type == ARM64_OP_REG
        and not scalar(register(ins, args[0]))
        and all(op.type in (ARM64_OP_REG, ARM64_OP_IMM, ARM64_OP_FP) for op in args)
    )


class Machine:
    def __init__(self, areas):
        self.areas = areas
        self.x = {f"x{i}": Opaque(f"initial x{i}") for i in range(31)}
        self.x["sp"] = A("stack")
        self.cells = {}
        self.stores = Counter()
        self.visits = Counter()
        self.flags = None

    def value(self, name):
        if name in ("wzr", "xzr"):
            return 0
        if name.startswith("w"):
            v = self.x["x" + name[1:]]
            return v & 0xFFFFFFFF if isinstance(v, int) else v
        return self.x.get(name, Opaque(name))

    def put(self, name, value):
        if name not in ("wzr", "xzr") and scalar(name):
            key = "x" + name[1:] if name.startswith("w") else name
            if name.startswith("w"):
                require(not isinstance(value, A), "narrowed memory address")
                if isinstance(value, int):
                    value &= 0xFFFFFFFF
            self.x[key] = value

    def operand(self, ins, op):
        if op.type == ARM64_OP_IMM:
            return shifted(op.imm, op)
        require(op.type == ARM64_OP_REG, "unsupported operand")
        return shifted(self.value(register(ins, op)), op)

    def span(self, p, size):
        require(isinstance(p, A) and p.region in self.areas, f"unidentified memory {p}")
        lo, hi = self.areas[p.region]
        require(
            lo <= p.offset and p.offset + size <= hi,
            f"out of {p.region} bounds {p}/{size}",
        )

    def write(self, p, size, value):
        self.span(p, size)
        require(
            p.region not in ("weights", "projection", "layer"),
            "write to immutable checkpoint",
        )
        require(
            p.region != "stack" or p.offset + size <= 296 or p.offset >= 8464,
            "store overlaps retained K/V suffix",
        )
        self.stores[p.region, p.offset, size] += 1
        if (
            p.region in ("stack", "workspace")
            or p.region == "decoder"
            and p.offset < 104
        ):
            # Only scalar fields used by subsequent execution are materialized.
            # No partial store can preserve an overlapping, previously known field.
            for addr, n in tuple(self.cells):
                if (
                    addr.region == p.region
                    and addr.offset < p.offset + size
                    and p.offset < addr.offset + n
                ):
                    del self.cells[addr, n]
            self.cells[p, size] = value

    def read(self, p, size):
        self.span(p, size)
        return self.cells.get((p, size), Opaque(f"{p}/{size}"))

    def instruction(self, ins):
        pc, op, args = ins.address, ins.mnemonic, ins.operands
        self.visits[pc] += 1
        n = pc + 4
        at = lambda i: self.operand(ins, args[i])
        reg = lambda i: register(ins, args[i])
        if vector_only(ins):
            return n
        if op in ("add", "sub", "subs", "and", "ands", "lsl", "lsr", "bics"):
            a, b = at(1), at(2)
            if op == "add":
                val = plus(a, b)
            elif op in ("sub", "subs"):
                val = plus(a, -b)
            elif op in ("and", "ands"):
                val = a & b
            elif op == "bics":
                val = a & ~b
            elif op == "lsl":
                val = a << b
            else:
                val = a >> b
            self.put(reg(0), val)
            if op in ("subs", "ands", "bics"):
                self.flags = (a, b) if op == "subs" else (val, 0)
        elif op == "mov":
            self.put(reg(0), at(1))
        elif op == "movk":
            shift = args[1].shift.value
            self.put(reg(0), (at(0) & ~(0xFFFF << shift)) | at(1))
        elif op == "cmp":
            self.flags = (at(0), at(1))
        elif op == "csel":
            cond = ins.op_str.rsplit(", ", 1)[-1]
            self.put(reg(0), at(1) if self.condition(cond) else at(2))
        elif op == "b":
            n = at(0)
        elif op.startswith("b."):
            if self.condition(op[2:]):
                n = at(0)
        elif op in ("cbz", "cbnz", "tbnz"):
            test = at(0)
            require(isinstance(test, int), "unknown caller branch flag")
            if op == "tbnz":
                if test & (1 << at(1)):
                    n = at(2)
            elif (test == 0) == (op == "cbz"):
                n = at(1)
        elif op in ("ldr", "ldur", "ldp", "str", "strb", "stur", "stp"):
            mi = 2 if op in ("ldp", "stp") else 1
            desc = args[mi]
            require(desc.type == ARM64_OP_MEM, "unexpected address operand")
            base = ins.reg_name(desc.mem.base)
            p = self.value(base)
            delta = desc.mem.disp
            if desc.mem.index:
                require(desc.ext == 0, "unhandled index extension")
                delta += shifted(self.value(ins.reg_name(desc.mem.index)), desc)
            p = plus(p, delta)
            for i in range(mi):
                dest = reg(i)
                size = 1 if op == "strb" else width(dest)
                where = plus(p, i * size)
                if op.startswith("ld"):
                    self.put(dest, self.read(where, size))
                else:
                    self.write(where, size, self.value(dest))
            if ins.writeback:
                end = plus(p, at(mi + 1)) if len(args) > mi + 1 else p
                self.put(base, end)
        elif op == "ret":
            n = self.value(reg(0)) if args else self.value("x30")
        else:
            raise ValueError(f"unsupported instruction at {pc:#x}: {op} {ins.op_str}")
        return n

    def condition(self, cond):
        require(self.flags is not None, "unknown condition flags")
        a, b = self.flags
        require(isinstance(a, int) and isinstance(b, int), "symbolic comparison")
        return {
            "eq": a == b,
            "ne": a != b,
            "lo": a < b,
            "ls": a <= b,
            "hi": a > b,
            "hs": a >= b,
        }[cond]

    def abi_return(self, pc):
        for i in range(19):
            self.x[f"x{i}"] = Opaque(f"call {pc:#x}, x{i}")
        self.flags = None
        self.put("x30", pc + 4)

    def go(self, code, start, end):
        pc = start
        while pc != end:
            require(
                pc in code and sum(self.visits.values()) < 200000,
                f"unexpected path {pc}",
            )
            pc = self.instruction(code[pc])
