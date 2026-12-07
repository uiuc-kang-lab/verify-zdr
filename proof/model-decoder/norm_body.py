"""Execute the linked A64 RMSNorm path over arbitrary binary32 and BF16 bits."""

from collections import Counter
from dataclasses import dataclass
import struct

from transition import Address, signed

NORM = 0xB3A6C0
SQRT = 0xB3B7F0
WIDTH = 1024
RETURN = 0xB3E3F4
MASK = (1 << 64) - 1


@dataclass(frozen=True)
class NormLayout:
    entry: int
    sqrt: int
    reduction_end: int
    reduction_loop: int
    output_loop: int


FRAMED_LAYOUT = NormLayout(NORM, SQRT, 0xB3A780, 0xB3A70C, 0xB3A84C)


class Terms:
    """Hash-cons raw bit operations. Equal node IDs denote identical expressions."""

    def __init__(self):
        self.indices = {}
        self.nodes = []

    def make(self, operation, *args):
        key = (operation, *args)
        if key not in self.indices:
            self.indices[key] = len(self.nodes)
            self.nodes.append(key)
        return self.indices[key]


def plus(value, n):
    return value.plus(n) if isinstance(value, Address) else (value + n) & MASK


def logical_immediate(op):
    n, r, s = (op >> 22) & 1, (op >> 16) & 63, (op >> 10) & 63
    length = ((n << 6) | (63 ^ s)).bit_length() - 1
    width = 1 << length
    mask = (1 << width) - 1
    count = (s & (width - 1)) + 1
    if count == width:
        raise ValueError("reserved bitmask")
    value = (1 << count) - 1
    rotate = r & (width - 1)
    element = ((value >> rotate) | (value << (width - rotate))) & mask
    return sum(element << shift for shift in range(0, 64, width))


class Machine:
    def __init__(self, code, terms, width=WIDTH, return_pc=RETURN, layout=FRAMED_LAYOUT):
        self.width, self.return_pc = width, return_pc
        self.layout = layout
        self.code, self.t = code, terms
        self.x = [f"incoming_x{i}" for i in range(31)]
        self.x[:5] = [
            Address("input"),
            self.width,
            Address("descriptor"),
            Address("out"),
            self.width,
        ]
        self.x[30] = self.return_pc
        self.sp = Address("stack", 64)
        self.v = [[None] * 4 for _ in range(32)]
        self.pc = layout.entry
        self.z = self.c = None
        self.slots = {
            Address("descriptor"): 2,
            Address("descriptor", 8): Address("weight"),
            Address("descriptor", 16): self.width * 2,
        }
        self.output = {}
        self.reads, self.writes, self.pcs = Counter(), Counter(), Counter()
        self.reduction = self.sqrt_argument = None
        self.sqrt_calls = 0

    def read(self, addr, size):
        self.reads[(addr.region, addr.offset, size)] += 1
        if (
            addr.region == "input"
            and size == 4
            and 0 <= addr.offset <= 4 * self.width - 4
            and addr.offset % 4 == 0
        ):
            return self.t.make("input", addr.offset // 4)
        if addr.region == "weight" and size == 1 and 0 <= addr.offset < 2 * self.width:
            return self.t.make("byte", addr.offset)
        if size == 8 and addr in self.slots:
            return self.slots[addr]
        raise ValueError(f"unmapped or uninitialized read {addr}/{size}")

    def write(self, addr, size, value):
        self.writes[(addr.region, addr.offset, size)] += 1
        if addr.region == "stack" and size == 8 and addr.offset % 8 == 0 and 0 <= addr.offset <= 56:
            self.slots[addr] = value
        elif (
            addr.region == "out"
            and size == 4
            and addr.offset % 4 == 0
            and 0 <= addr.offset <= 4 * self.width - 4
        ):
            self.output[addr.offset // 4] = value
        else:
            raise ValueError(f"out-of-frame write {addr}/{size}")

    def scalar(self, d, value):
        self.v[d] = [value] + [self.t.make("bits", 0)] * 3

    def cmp(self, a, b):
        self.z, self.c = a == b, a >= b

    def execute(self):
        steps = 0
        while self.pc != self.return_pc:
            pc = self.pc
            if steps >= 40000 or pc % 4 or not self.layout.entry <= pc <= self.layout.entry + len(self.code) - 4:
                raise ValueError(f"unexpected control transfer to {pc:#x}")
            steps += 1
            self.pcs[pc] += 1
            (op,) = struct.unpack_from("<I", self.code, pc - self.layout.entry)
            d, n, m = op & 31, (op >> 5) & 31, (op >> 16) & 31
            self.pc += 4
            if pc == self.layout.reduction_end:
                self.reduction = self.v[0][0]
            if op & 0xFFE0FC00 in (0x6E20DC00, 0x1E200800, 0x1E202800, 0x1E201800):
                kind = {
                    0x6E20DC00: "mul",
                    0x1E200800: "mul",
                    0x1E202800: "add",
                    0x1E201800: "div",
                }[op & 0xFFE0FC00]
                size = 4 if op >> 24 == 0x6E else 1
                result = [self.t.make(kind, self.v[n][i], self.v[m][i]) for i in range(size)]
                if size == 1:
                    self.scalar(d, result[0])
                else:
                    self.v[d] = result
            elif op & ~0x1803FF == 0x5E040400:  # DUP Sd,Vn.S[lane]
                self.scalar(d, self.v[n][(op >> 19) & 3])
            elif op & ~31 == 0x2F00E400:  # MOVI Dd,#0
                self.v[d] = [self.t.make("bits", 0)] * 4
            elif op & 0xFFFFFC00 == 0x1E270000:  # FMOV Sd,Wn
                v = self.x[n]
                self.scalar(d, self.t.make("bits", v) if isinstance(v, int) else v[1])
            elif op & 0xFFFFFC00 == 0x1E220000:  # SCVTF Sd,Wn, exactly representable here
                v = signed(self.x[n] & 0xFFFFFFFF, 32)
                self.scalar(
                    d,
                    self.t.make("bits", int.from_bytes(struct.pack("<f", v), "little")),
                )
            elif op & ~((255 << 13) | 31) == 0x1E201000:  # FMOV Sd,#imm
                imm = (op >> 13) & 255
                sign, b6 = imm >> 7, (imm >> 6) & 1
                exponent = ((1 - b6) << 7) | (0x7C if b6 else 0) | ((imm >> 4) & 3)
                self.scalar(
                    d,
                    self.t.make("bits", sign << 31 | exponent << 23 | (imm & 15) << 19),
                )
            elif op & 0xFFC00000 == 0xAD400000:  # LDP Qt,Qt2,[Xn,#imm]
                addr = plus(self.x[n], 16 * signed((op >> 15) & 127, 7))
                for j, reg in enumerate((d, (op >> 10) & 31)):
                    self.v[reg] = [self.read(addr.plus(16 * j + 4 * i), 4) for i in range(4)]
            elif op & 0xFFC00000 in (0xA9800000, 0xA9000000, 0xA9400000, 0xA8C00000):
                mode, delta = (op >> 23) & 3, 8 * signed((op >> 15) & 127, 7)
                base = self.sp if n == 31 else self.x[n]
                addr = base if mode == 1 else base.plus(delta)
                for i, reg in enumerate((d, (op >> 10) & 31)):
                    if op & (1 << 22):
                        self.x[reg] = self.read(addr.plus(8 * i), 8)
                    else:
                        self.write(addr.plus(8 * i), 8, self.x[reg])
                if mode != 2:
                    if n != 31:
                        raise ValueError("unexpected GPR pair writeback")
                    self.sp = base.plus(delta)
            elif op & 0xFFC00000 in (0xF9000000, 0xF9400000, 0x39400000):
                size = 1 if op >> 24 == 0x39 else 8
                addr = (self.sp if n == 31 else self.x[n]).plus(size * ((op >> 10) & 4095))
                if op & (1 << 22):
                    value = self.read(addr, size)
                    self.x[d] = ("bits32", value) if size == 1 else value
                else:
                    self.write(addr, size, self.x[d])
            elif op & 0xFFE00C00 in (0xBC400400, 0xBC000400):  # LDR/STR St,[Xn],#imm
                if op & (1 << 22):
                    self.scalar(d, self.read(self.x[n], 4))
                else:
                    self.write(self.x[n], 4, self.v[d][0])
                self.x[n] = plus(self.x[n], signed((op >> 12) & 511, 9))
            elif op & 0xFFE0FFE0 == 0xAA0003E0:
                self.x[d] = 0 if m == 31 else self.x[m]
            elif op & 0xFFC00000 == 0x91000000:
                self.x[d] = plus(self.sp if n == 31 else self.x[n], (op >> 10) & 4095)
            elif op & 0xFFE0FC00 == 0x8B000000:
                self.x[d] = plus(self.x[n], self.x[m])
            elif op & 0xFFC00000 == 0xF1000000 or op & 0xFFE0FC00 == 0xEB000000:
                a = self.x[n]
                b = (op >> 10) & 4095 if op >> 24 == 0xF1 else self.x[m]
                self.cmp(a, b)
                if d != 31:
                    self.x[d] = (a - b) & MASK
            elif op & 0xFF800000 == 0x92000000:
                self.x[d] = self.x[n] & logical_immediate(op)
            elif op & 0xFF800000 in (0x52800000, 0x72800000):
                shift = ((op >> 21) & 3) * 16
                imm = ((op >> 5) & 65535) << shift
                self.x[d] = imm if op >> 24 == 0x52 else (self.x[d] & ~(65535 << shift)) | imm
            elif op & 0xFFC00000 in (0xD3400000, 0x53000000):
                width = 64 if op >> 31 else 32
                r, s = (op >> 16) & 63, (op >> 10) & 63
                sh = width - r
                if s != r - 1:
                    raise ValueError("unsupported non-LSL bitfield")
                src = self.x[n]
                self.x[d] = (
                    (src << sh) & ((1 << width) - 1)
                    if isinstance(src, int)
                    else ("bits32", self.t.make("lsl", src[1], sh))
                )
            elif op & 0xFFE00000 == 0x2A000000:  # ORR Wd,Wn,Wm,LSL #imm
                self.x[d] = (
                    "bits32",
                    self.t.make(
                        "or",
                        self.x[n][1],
                        self.t.make("lsl", self.x[m][1], (op >> 10) & 31),
                    ),
                )
            elif op & 0xFF000010 == 0x54000000:
                if self.z is None or self.c is None:
                    raise ValueError("branch uses uninitialized comparison flags")
                cond = {0: self.z, 1: not self.z, 2: self.c}[op & 15]
                if cond:
                    self.pc = pc + 4 * signed((op >> 5) & 0x7FFFF, 19)
            elif op & 0xFF000000 == 0xB4000000:
                if self.x[d] == 0:
                    self.pc = pc + 4 * signed((op >> 5) & 0x7FFFF, 19)
            elif op >> 26 in (5, 37):
                target = pc + 4 * signed(op & 0x3FFFFFF, 26)
                if op >> 26 == 5:
                    self.pc = target
                else:
                    if target != self.layout.sqrt or self.sqrt_calls:
                        raise ValueError("wrong callee")
                    self.sqrt_calls += 1
                    self.sqrt_argument = self.v[0][0]
                    self.x[:19] = [f"after_sqrt_x{i}" for i in range(19)]
                    self.x[30] = self.pc
                    self.v = [[None] * 4 for _ in range(32)]
                    self.scalar(0, self.t.make("sqrt_bits", self.sqrt_argument))
                    self.z = self.c = None
            elif op & 0xFFFFFC1F == 0xD65F0000:
                self.pc = self.x[n]
            else:
                raise ValueError(f"unsupported linked instruction {op:08x} at {pc:#x}")
        return steps
