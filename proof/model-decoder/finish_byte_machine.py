"""Byte-precise A64 data movement for the responder's normal return."""

from dataclasses import dataclass

from capstone.arm64 import ARM64_OP_MEM
from kv_lifetime_machine import (
    MASK,
    A,
    Machine,
    Opaque,
    plus,
    register,
    require,
    vector_only,
    width,
)


@dataclass(frozen=True)
class Lane:
    word: object
    index: int


NONZERO_CAPACITY = Opaque("arbitrary nonzero owned capacity")


def octets(value, size):
    if isinstance(value, int):
        return tuple((value >> (8 * i)) & 255 for i in range(size))
    if isinstance(value, tuple):
        require(len(value) >= size, "short symbolic register")
        return value[:size]
    return tuple(Lane(value, i) for i in range(size))


def unpack(data):
    if all(isinstance(b, int) for b in data):
        return int.from_bytes(bytes(data), "little")
    if len(data) == 8 and isinstance(data[0], Lane) and data == octets(data[0].word, 8):
        return data[0].word
    return data


class FinishMachine(Machine):
    def __init__(self, result_mod16):
        super().__init__(
            {
                "stack": (-4096, 0),
                "started": (0, 632),
                "first": (0, 48),
                "second": (0, 48),
                "result": (0, 296),
            }
        )
        self.result_mod16 = result_mod16
        self.bytes = {}
        self.absolute_reads = {}
        self.stack_epochs = []

    def initial(self, address):
        if address.region == "stack":
            for limit, call in reversed(self.stack_epochs):
                if address.offset < limit:
                    return (call, address.offset)
        return (address.region, address.offset)

    def read(self, p, size):
        if isinstance(p, int):
            require(
                (p, size) in self.absolute_reads,
                "unexpected native absolute memory read",
            )
            return self.absolute_reads[p, size]
        self.span(p, size)
        data = []
        for i in range(size):
            address = p.plus(i)
            data.append(
                self.bytes[address] if address in self.bytes else self.initial(address)
            )
        return unpack(tuple(data))

    def write(self, p, size, value):
        self.span(p, size)
        require(p.region != "first", "write into incoming packet")
        self.bytes.update((p.plus(i), b) for i, b in enumerate(octets(value, size)))

    def value(self, name):
        if name.startswith(("q", "s", "d")) and name != "sp":
            data = self.x.get("q" + name[1:], Opaque(name))
            return unpack(octets(data, width(name)))
        return super().value(name)

    def put(self, name, value):
        if name.startswith(("q", "s", "d")) and name != "sp":
            n = width(name)
            self.x["q" + name[1:]] = unpack(octets(value, n) + (0,) * (16 - n))
        elif name.startswith("w") and name != "wzr" and not isinstance(value, int):
            super().put(name, unpack(octets(value, 4) + (0,) * 4))
        else:
            super().put(name, value)

    def condition(self, name):
        if name == "le":
            a, b = self.flags
            require(isinstance(a, int) and 0 <= a < 256 and b == 1, "signed stage test")
            return a <= b
        return super().condition(name)

    def instruction(self, ins):
        op, args = ins.mnemonic, ins.operands

        def reg(i):
            return register(ins, args[i])

        if op == "bl":
            self.put("x30", ins.address + 4)
            return args[0].imm
        if op == "blr":
            target = self.value(reg(0))
            self.put("x30", ins.address + 4)
            return target
        if op == "tbz":
            x = self.value(reg(0))
            require(isinstance(x, int), "unknown success discriminant")
            return ins.address + 4 if x & (1 << args[1].imm) else args[2].imm
        if op == "cbz" and self.value(reg(0)) == NONZERO_CAPACITY:
            return ins.address + 4
        if op == "movi":
            values = {
                "v0.2d, #0000000000000000": ("q0", 0),
                "v2.2d, #0000000000000000": ("q2", 0),
                "v0.2s, #1, lsl #24": ("q0", 0x0100000001000000),
            }
            require(ins.op_str in values, "unknown vector immediate")
            self.put(*values[ins.op_str])
            return ins.address + 4
        require(not vector_only(ins), "unmodelled vector operation")
        if op == "and" and isinstance(self.value(reg(1)), A):
            addr, mask = self.value(reg(1)), args[2].imm & MASK
            require(
                addr.region in ("stack", "result") and mask in (15, MASK - 15),
                "copy alignment",
            )
            base = self.result_mod16 if addr.region == "result" else 0
            low = (base + addr.offset) % 16
            self.put(reg(0), low if mask == 15 else addr.plus(-low))
            return ins.address + 4
        if op in ("ldrb", "ldurb", "strh"):
            mem = args[1].mem
            require(
                args[1].type == ARM64_OP_MEM and not mem.index and not ins.writeback,
                "byte access addressing",
            )
            where = plus(self.value(ins.reg_name(mem.base)), mem.disp)
            if op == "strh":
                self.write(where, 2, self.value(reg(0)))
            else:
                self.put(reg(0), self.read(where, 1))
            return ins.address + 4
        return super().instruction(ins)

    def external_return(self, pc):
        lr = self.value("x30")
        self.abi_return(pc)
        self.put("x30", Opaque(f"returned x30 at {pc:#x}"))
        for i in range(32):
            self.put(f"q{i}", Opaque(f"returned q{i} at {pc:#x}"))
        sp = self.value("sp")
        require(sp.region == "stack" and sp.offset % 16 == 0, "callee stack alignment")
        self.bytes = {
            p: v
            for p, v in self.bytes.items()
            if p.region != "stack" or p.offset >= sp.offset
        }
        self.stack_epochs.append((sp.offset, pc))
        return lr
