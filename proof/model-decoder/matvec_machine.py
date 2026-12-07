"""A64 transitions for the BF16 branch of the linked decoder matvec."""

import struct

from transition import bv, signed

ENTRY = 0xB3F6B4
ROW = 0xB3F840
GROUP = 0xB3F854
FOLD = 0xB3F8B0
EXIT = 0xB3F8FC
PANIC = 0xB3F92C
MASK = (1 << 64) - 1


def add(a, b):
    return f"(bvadd {a} {bv(b) if isinstance(b, int) else b})"


def sub(a, b):
    return f"(bvsub {a} {bv(b) if isinstance(b, int) else b})"


def shl(a, k, width=64):
    return f"(bvshl {a} {bv(k, width)})"


def extract(a, start, size):
    return f"((_ extract {start + size - 1} {start}) {a})"


def pack(lanes):
    return "(concat " + " ".join(reversed(lanes)) + ")"


def word_at(mem, addr, size):
    return (
        pack([f"(select {mem} {add(addr, i)})" for i in range(size)])
        if size > 1
        else f"(select {mem} {addr})"
    )


def write_word(mem, addr, size, value):
    for i in range(size):
        mem = f"(store {mem} {add(addr, i)} {extract(value, 8 * i, 8)})"
    return mem


MEM = "(Array (_ BitVec 64) (_ BitVec 8))"
FNS = "(declare-fun fm ((_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))\n(declare-fun fa ((_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))\n"


class State:
    def __init__(self, code, start):
        self.code, self.pc = code, start
        self.x = [f"x{i}" for i in range(31)]
        self.q = [f"q{i}" for i in range(32)]
        self.sp = "sp"
        self.mem = "mem"
        self.zero = self.carry = None
        self.guard = []
        self.reads = []
        self.stores = []
        self.pcs = []
        self.defs = []
        self.written = set()

    def node(self, expr, width):
        name = f"n{len(self.defs)}"
        sort = width if isinstance(width, str) else f"(_ BitVec {width})"
        self.defs.append(f"(define-fun {name} () {sort} {expr})")
        return name

    def put(self, d, expr):
        if d == 31:
            raise ValueError("unexpected SP or zero-register destination")
        self.x[d] = self.node(expr, 64)
        self.written.add(d)

    def load(self, addr, size):
        self.reads.append((addr, size))
        return self.node(word_at(self.mem, addr, size), size * 8)

    def store(self, addr, size, value):
        self.stores.append((addr, size))
        self.mem = self.node(write_word(self.mem, addr, size, value), MEM)

    def compare(self, a, b):
        self.zero = f"(= {a} {b})"
        self.carry = f"(bvuge {a} {b})"

    def run(self, stops, choices=()):
        choices = iter(choices)
        while not self.pcs or self.pc not in stops:
            pc = self.pc
            if (
                len(self.pcs) > 85
                or not isinstance(pc, int)
                or not ENTRY <= pc <= ENTRY + len(self.code) - 4
                or pc % 4
            ):
                raise ValueError(f"invalid matvec cutpoint {pc}")
            self.pcs.append(pc)
            (op,) = struct.unpack_from("<I", self.code, pc - ENTRY)
            d, n, m = op & 31, (op >> 5) & 31, (op >> 16) & 31
            self.pc += 4
            if op & 0xFFC00000 in (0xA9800000, 0xA9400000, 0xA8C00000, 0xACC00000):
                mode = (op >> 23) & 3
                size = 16 if op & (1 << 26) else 8
                delta = size * signed((op >> 15) & 127, 7)
                base = self.sp if n == 31 else self.x[n]
                addr = base if mode == 1 else add(base, delta)
                for j, reg in enumerate((d, (op >> 10) & 31)):
                    where = add(addr, j * size)
                    if op & (1 << 22):
                        val = self.load(where, size)
                        if size == 16:
                            self.q[reg] = val
                        else:
                            self.put(reg, val)
                    else:
                        self.store(where, size, self.x[reg])
                if mode != 2:
                    if n == 31:
                        self.sp = self.node(add(base, delta), 64)
                    else:
                        self.put(n, add(base, delta))
            elif op & 0xFFC00000 == 0xF9400000:
                self.put(d, self.load(add(self.x[n], 8 * ((op >> 10) & 4095)), 8))
            elif op & 0xFFE0FC00 == 0xBC207800:
                self.store(add(self.x[n], shl(self.x[m], 2)), 4, extract(self.q[d], 0, 32))
            elif op & 0xFFFFFC00 == 0x0C408000:  # LD2 {Vt.8B,Vt2.8B},[Xn]
                data = self.load(self.x[n], 16)
                for vec in range(2):
                    pieces = [extract(data, 8 * (2 * i + vec), 8) for i in range(8)]
                    self.q[(d + vec) % 32] = self.node(pack(pieces + [bv(0, 64)]), 128)
            elif op & 0xBFFFFC00 in (0x2F08A400, 0x2F10A400, 0x2E613800):
                # USHLL/USHLL2 widen the selected half, SHLL/SHLL2 also shift.
                kind = op & 0xBFFFFC00
                width = 8 if kind == 0x2F08A400 else 16
                start = 64 if op & (1 << 30) else 0
                lanes = []
                for i in range(64 // width):
                    src = extract(self.q[n], start + width * i, width)
                    ext = f"((_ zero_extend {width}) {src})"
                    lanes.append(shl(ext, width, 2 * width) if kind == 0x2E613800 else ext)
                self.q[d] = self.node(pack(lanes), 128)
            elif op & 0xFFE0FC00 == 0x4F205400:  # SHL Vd.4S,Vn.4S,#imm
                shift = ((op >> 16) & 63) - 32
                self.q[d] = self.node(
                    pack([shl(extract(self.q[n], 32 * i, 32), shift, 32) for i in range(4)]), 128
                )
            elif op & 0xFFE0FC00 == 0x4EA01C00:
                self.q[d] = self.node(f"(bvor {self.q[n]} {self.q[m]})", 128)
            elif op & 0xFFE0FC00 in (0x6E20DC00, 0x4E20D400, 0x1E202800):
                kind = op & 0xFFE0FC00
                operation = "fm" if kind == 0x6E20DC00 else "fa"
                size = 1 if kind == 0x1E202800 else 4
                lanes = [
                    f"({operation} {extract(self.q[n], 32 * i, 32)} {extract(self.q[m], 32 * i, 32)})"
                    for i in range(size)
                ]
                self.q[d] = self.node(pack(lanes + ([bv(0, 96)] if size == 1 else [])), 128)
            elif op & ~0x1803FF == 0x5E040400:
                self.q[d] = self.node(
                    pack([extract(self.q[n], 32 * ((op >> 19) & 3), 32), bv(0, 96)]), 128
                )
            elif op & ~31 in (0x2F00E400, 0x6F00E400):
                self.q[d] = bv(0, 128)
            elif op & 0xFFE0FFE0 == 0xAA0003E0:
                self.put(d, bv(0) if m == 31 else self.x[m])
            elif op & 0xFFC00000 == 0x91000000:
                self.put(d, add(self.sp if n == 31 else self.x[n], (op >> 10) & 4095))
            elif op & 0xFFE0FC00 == 0x8B000000:
                self.put(d, add(self.x[n], self.x[m]))
            elif op & 0xFFC00000 == 0xF1000000 or op & 0xFFE0FC00 == 0xEB000000:
                b = bv((op >> 10) & 4095) if op >> 24 == 0xF1 else self.x[m]
                self.compare(self.x[n], b)
                if d != 31:
                    self.put(d, sub(self.x[n], b))
            elif op & 0xFFC00000 == 0xD3400000:
                r, s = (op >> 16) & 63, (op >> 10) & 63
                if s == 63:
                    self.put(d, f"(bvlshr {self.x[n]} {bv(r)})")
                elif s == r - 1:
                    self.put(d, shl(self.x[n], 64 - r))
                else:
                    raise ValueError("unrecognized matvec bitfield")
            elif op & 0xFF000010 == 0x54000000 or op & 0xFF000000 == 0xB4000000:
                if op >> 24 == 0xB4:
                    cond = f"(= {self.x[d]} {bv(0)})"
                else:
                    if self.zero is None:
                        raise ValueError("undefined flags")
                    cond = {
                        0: self.zero,
                        1: f"(not {self.zero})",
                        2: self.carry,
                        8: f"(and {self.carry} (not {self.zero}))",
                    }[op & 15]
                taken = next(choices)
                self.guard.append(cond if taken else f"(not {cond})")
                if taken:
                    self.pc = pc + 4 * signed((op >> 5) & 0x7FFFF, 19)
            elif op == 0xD503201F:  # NOP at the bounds failure
                pass
            elif op & 0x9F000000 == 0x10000000:  # ADR
                imm = (((op >> 5) & 0x7FFFF) << 2) | ((op >> 29) & 3)
                self.put(d, bv(pc + signed(imm, 21)))
            elif op >> 26 == 37:  # BL
                self.put(30, bv(self.pc))
                self.pc = pc + 4 * signed(op & 0x3FFFFFF, 26)
            elif op == 0xD65F03C0:
                self.pc = "return"
            else:
                raise ValueError(f"unsupported matvec instruction {op:08x} at {pc:#x}")
        if list(choices):
            raise ValueError("unused matvec branch decisions")
        return self
