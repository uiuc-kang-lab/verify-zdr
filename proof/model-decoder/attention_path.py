"""AArch64 attention control, score and counted value-loop transitions."""

import struct
from collections import Counter
from dataclasses import dataclass

from norm_body import Terms, logical_immediate
from transition import bv, signed

ENTRY = 0xB3ADE0
HEAD = 0xB3AF14
SQRT = 0xB3B7F0
SCORES = 0xB3AF9C
DOT = 0xB3AFFC
STORE_SCORE = 0xB3B054
SOFTMAX = 0xB3B07C
VALUES = 0xB3B250
VALUE_RECORD = 0xB3B2B0
AXPY = 0xB3B318
NEXT = 0xB3B4E0
RET = 0xB3B5E0
MASK = 2**64 - 1


@dataclass(frozen=True)
class Ptr:
    base: str
    offset: object = 0


def word(a):
    if isinstance(a, int):
        return bv(a & MASK)
    if isinstance(a, Ptr):
        raise TypeError(f"absolute address used as integer {a}")
    return a


def binary(op, a, b):
    if op == "bvadd" and isinstance(a, Ptr):
        return Ptr(a.base, binary(op, a.offset, b))
    if isinstance(a, int) and isinstance(b, int):
        vals = {
            "bvadd": lambda: a + b,
            "bvsub": lambda: a - b,
            "bvmul": lambda: a * b,
            "bvand": lambda: a & b,
            "bvor": lambda: a | b,
            "bvshl": lambda: a << b,
            "bvlshr": lambda: a >> b,
        }
        return vals[op]() & MASK
    if op == "bvadd" and b == 0:
        return a
    if op == "bvadd" and a == 0:
        return b
    if op == "bvshl" and b == 0:
        return a
    return f"({op} {word(a)} {word(b)})"


def plus(a, b):
    return binary("bvadd", a, b)


def same(a, b):
    if isinstance(a, Ptr) and isinstance(b, Ptr) and a.base == b.base:
        return same(a.offset, b.offset)
    if isinstance(a, Ptr) or isinstance(b, Ptr):
        return "false"
    return f"(= {word(a)} {word(b)})"


class Path:
    def __init__(self, code, pc, *, entry=ENTRY, frame_size=304):
        self.code, self.pc = code, pc
        self.entry, self.frame_size = entry, frame_size
        self.x = [f"x{i}" for i in range(31)]
        self.sp = Ptr("stack", frame_size)
        self.t = Terms()
        self.q = [[self.t.make("initial_simd", i, j) for j in range(4)] for i in range(32)]
        self.cells = {}
        self.fp = {}
        self.writes = Counter()
        self.reads = Counter()
        self.stores = []
        self.guard = []
        self.nz = {}
        self.visits = Counter()
        self.link = []

    def scalar(self, d, x):
        self.q[d] = [x] + [self.t.make("bits", 0)] * 3

    def mem(self, a, size, r, load):
        if (
            not isinstance(a, Ptr)
            or a.base not in ("meta", "stack")
            or not isinstance(a.offset, int)
        ):
            raise ValueError(f"invalid scalar access {a}/{size}")
        key = (a.base, a.offset, size)
        if load:
            return self.cells[key]
        if a.base != "stack" or a.offset < 0 or a.offset + size > self.frame_size:
            raise ValueError(f"out-of-frame spill {key}")
        if any(
            region == a.base
            and (offset, n) != (a.offset, size)
            and offset < a.offset + size
            and a.offset < offset + n
            for region, offset, n in self.cells
        ):
            raise ValueError("overlapping typed frame cells")
        self.cells[key] = r
        self.stores.append(key)

    def vector(self, a, reg, lanes, load):
        if not isinstance(a, Ptr) or not isinstance(a.offset, int):
            raise TypeError(f"bad vector pointer {a}")
        data = []
        for i in range(lanes):
            k = a.offset + 4 * i
            if k % 4 or not 0 <= k < 512:
                raise ValueError("128-lane memory bound")
            key = (a.base, k)
            if load:
                if a.base not in ("qrow", "krow", "vrow", "outrow"):
                    raise ValueError("unexpected vector source")
                self.reads[key] += 1
                data.append(self.fp.get(key, self.t.make(a.base, k // 4)))
            else:
                if a.base != "outrow":
                    raise ValueError("unexpected vector destination")
                self.fp[key] = self.q[reg][i]
                self.writes[key] += 1
        if load:
            self.q[reg] = data + [self.t.make("bits", 0)] * (4 - lanes)

    def cmp(self, a, b, subtract=True):
        equal = same(a, b)
        carry = (
            f"(bvuge {word(a)} {word(b)})" if subtract else f"(bvult {word(plus(a, b))} {word(a)})"
        )
        self.nz = {
            0: equal,
            1: f"(not {equal})",
            2: carry,
            3: f"(not {carry})",
            8: f"(and {carry} (not {equal}))",
            9: f"(or (not {carry}) {equal})",
        }
        if not subtract:
            z = same(plus(a, b), 0)
            self.nz = {0: z, 1: f"(not {z})", 2: carry, 3: f"(not {carry})"}

    def extra(self, op, d, n, m, base):
        return False

    def step(self, stops, decisions=()):
        choices = iter(decisions)
        for _ in range(500):
            pc = self.pc
            if self.visits and pc in stops:
                break
            if not self.entry <= pc < self.entry + len(self.code):
                raise ValueError(f"unexpected PC {pc}")
            self.visits[pc] += 1
            (op,) = struct.unpack_from("<I", self.code, pc - self.entry)
            d, n, m = op & 31, (op >> 5) & 31, (op >> 16) & 31
            a = 0 if n == 31 else self.x[n]
            b = 0 if m == 31 else self.x[m]
            base = self.sp if n == 31 else a
            self.pc += 4
            if self.extra(op, d, n, m, base):
                continue
            if op & 0xFF800000 in (0x52800000, 0x72800000):
                shift = 16 * ((op >> 21) & 1)
                imm = ((op >> 5) & 65535) << shift
                self.x[d] = (
                    imm if op >> 24 == 0x52 else (self.x[d] & ~(65535 << shift) | imm) & 0xFFFFFFFF
                )
            elif op & 0xFFE0FFE0 == 0xAA0003E0:
                self.x[d] = b
            elif op & 0xFFE0FFE0 == 0x2A0003E0:
                self.x[d] = (
                    b & 0xFFFFFFFF
                    if isinstance(b, int)
                    else f"((_ zero_extend 32) ((_ extract 31 0) {word(b)}))"
                )
            elif op & 0xFFE0FC00 in (0x9B007C00, 0x9BC07C00):
                self.x[d] = (
                    binary("bvmul", a, b)
                    if op & 0xFFE0FC00 == 0x9B007C00
                    else f"((_ extract 127 64) (bvmul ((_ zero_extend 64) {word(a)}) ((_ zero_extend 64) {word(b)})))"
                )
            elif op & 0xFF200000 in (0x8B000000, 0xAB000000, 0xCB000000, 0xEB000000):
                arg = binary("bvshl", b, (op >> 10) & 63)
                sub = bool(op & (1 << 30))
                if op & (1 << 29):
                    self.cmp(a, arg, sub)
                if d != 31:
                    self.x[d] = binary("bvsub" if sub else "bvadd", a, arg)
            elif op & 0x9F000000 == 0x91000000:
                imm = ((op >> 10) & 4095) << (12 if op & (1 << 22) else 0)
                sub = bool(op & (1 << 30))
                if op & (1 << 29):
                    self.cmp(base, imm, sub)
                if d != 31 or not op & (1 << 29):
                    val = plus(base, -imm if sub else imm)
                    if d == 31:
                        self.sp = val
                    else:
                        self.x[d] = val
            elif op & 0xFF800000 in (0x92000000, 0xB2000000):
                self.x[d] = binary(
                    "bvand" if op >> 24 == 0x92 else "bvor", a, logical_immediate(op)
                )
            elif op & 0xFFC00000 == 0xD3400000:
                r, end = (op >> 16) & 63, (op >> 10) & 63
                if end == 63:
                    self.x[d] = binary("bvlshr", a, r)
                elif r == end + 1:
                    self.x[d] = binary("bvshl", a, 64 - r)
                else:
                    raise ValueError("unsupported bitfield shift")
            elif op & 0xFFE00C00 == 0x1A800400:  # CSINC W, includes CSET
                cond = self.nz[(op >> 12) & 15]
                self.x[d] = (
                    f"((_ zero_extend 32) (ite {cond} ((_ extract 31 0) {word(a)}) (bvadd ((_ extract 31 0) {word(b)}) #x00000001)))"
                )
            elif op & 0xFFC00000 in (0xF9400000, 0xF9000000, 0x39400000) or op & 0xFFE00C00 in (
                0xF8400000,
                0xF8000000,
            ):
                size = 1 if op >> 24 == 0x39 else 8
                delta = (
                    signed((op >> 12) & 511, 9) if op >> 24 == 0xF8 else size * ((op >> 10) & 4095)
                )
                p = plus(base, delta)
                if op & (1 << 22):
                    self.x[d] = self.mem(p, size, d, True)
                else:
                    self.mem(p, size, self.x[d], False)
            elif op & 0xFF800000 in (0xA9000000, 0xAD000000, 0x6D000000, 0x29000000):
                typ = op >> 24
                size = {0xA9: 8, 0xAD: 16, 0x6D: 8, 0x29: 4}[typ]
                p = plus(base, signed((op >> 15) & 127, 7) * size)
                read = bool(op & (1 << 22))
                for j, r in enumerate((d, (op >> 10) & 31)):
                    where = plus(p, size * j)
                    if typ == 0xAD:
                        self.vector(where, r, 4, read)
                    elif typ == 0x6D:
                        if read:
                            self.q[r] = (
                                list(self.mem(where, 8, r, True)) + [self.t.make("bits", 0)] * 2
                            )
                        else:
                            self.mem(where, 8, tuple(self.q[r][:2]), False)
                    elif read:
                        self.x[r] = self.mem(where, size, r, True)
                    else:
                        self.mem(where, size, self.x[r], False)
            elif op & 0xFFFFFC00 == 0x1E270000:
                self.scalar(d, self.t.make("bits", a))
            elif op & ~31 in (0x2F00E400, 0x6F00E400, 0x0F026460):
                # Exact immediate encodings seen at the true scale and zero starts.
                imm = 0x43000000 if op & ~31 == 0x0F026460 else 0
                self.q[d] = [self.t.make("bits", imm)] * (2 if imm else 4) + (
                    [self.t.make("bits", 0)] * 2 if imm else []
                )
            elif op & ~0x1803FF == 0x5E040400:
                self.scalar(d, self.q[n][(op >> 19) & 3])
            elif op & 0xFFE0FC00 in (0x6E20DC00, 0x4E20D400, 0x1E202800, 0x1E201800, 0x4F809000):
                tag = {
                    0x6E20DC00: "mul",
                    0x4E20D400: "add",
                    0x1E202800: "add",
                    0x1E201800: "div",
                    0x4F809000: "mul",
                }[op & 0xFFE0FC00]
                count = 1 if op >> 24 == 0x1E else 4
                v = [
                    self.t.make(
                        tag, self.q[n][i], self.q[m][0 if op & 0xFFE0FC00 == 0x4F809000 else i]
                    )
                    for i in range(count)
                ]
                if count == 1:
                    self.scalar(d, v[0])
                else:
                    self.q[d] = v
            elif op & 0xFFE0FC00 in (0xBC207800, 0xBC607800):
                p = plus(base, binary("bvshl", b, 2))
                if op & (1 << 22):
                    self.last_work = p
                    self.scalar(d, self.t.make("weight"))
                else:
                    self.stores.append((p, 4, self.q[d][0]))
            elif op & 0xFF000010 == 0x54000000 or op & 0x7E000000 == 0x36000000:
                if op & 0x7E000000 == 0x36000000:
                    bit = ((op >> 31) << 5) | ((op >> 19) & 31)
                    test = f"(= ((_ extract {bit} {bit}) {word(self.x[d])}) #b1)"
                    cond = test if op & (1 << 24) else f"(not {test})"
                    shift = 14
                else:
                    cond = self.nz[op & 15]
                    shift = 19
                take = next(choices)
                self.guard.append(cond if take else f"(not {cond})")
                if take:
                    self.pc = pc + 4 * signed((op >> 5) & ((1 << shift) - 1), shift)
            elif op >> 26 in (5, 37):
                self.pc = pc + 4 * signed(op & 0x3FFFFFF, 26)
                if op >> 26 == 37:
                    self.x[30] = pc + 4
                    self.link.append((pc, self.pc))
            elif op & 0xFFFFFC1F == 0xD65F0000:
                self.pc = self.x[n]
            else:
                raise ValueError(f"unsupported A64 word {op:#010x} at {pc:#x}")
        else:
            raise ValueError("unproved loop or control transfer")
        if next(choices, None) is not None:
            raise ValueError("unused branch choices")
        return self

    def segment(self, pc, stops, choices=()):
        self.pc = pc
        self.visits = Counter()
        self.guard = []
        self.stores = []
        return self.step(stops, choices)
