"""Decode the linked integer sqrt helper into exact SMT bit-vector transitions."""

import struct

from norm_body import SQRT, logical_immediate
from transition import bv, signed


def low(x, n):
    return f"((_ extract {n - 1} 0) {x})"


def zext(x, n):
    return f"((_ zero_extend {n}) {x})"


class Sqrt:
    def __init__(self, code, start):
        self.code, self.pc = code, start
        self.regs = [f"x{i}" for i in range(31)]
        self.s0 = "input"
        self.defs = []
        self.guard = []
        self.visited = []
        self.compared = {}
        self.written = set()

    def node(self, sort, expr):
        v = f"t{len(self.defs)}"
        self.defs.append(f"(define-fun {v} () {sort} {expr})")
        return v

    def get(self, reg, width):
        v = self.regs[reg] if reg != 31 else bv(0)
        return v if width == 64 else low(v, width)

    def put(self, reg, width, expr):
        if reg == 31:
            raise ValueError("unexpected SP destination")
        self.written.add(reg)
        self.regs[reg] = self.node("(_ BitVec 64)", expr if width == 64 else zext(expr, 32))

    def compare(self, a, b, width):
        equal = f"(= {a} {b})"
        lo = f"(bvult {a} {b})"
        minus = f"(= ((_ extract {width - 1} {width - 1}) (bvsub {a} {b})) #b1)"
        self.compared = {
            0: equal,
            1: f"(not {equal})",
            2: f"(not {lo})",
            3: lo,
            5: f"(not {minus})",
            8: f"(bvugt {a} {b})",
            9: f"(bvule {a} {b})",
        }

    def run(self, stop, choices=()):
        choices = iter(choices)
        while self.pc != stop:
            pc = self.pc
            if len(self.visited) >= 230 or pc % 4 or not SQRT <= pc <= SQRT + len(self.code) - 4:
                raise ValueError("invalid sqrt path")
            self.visited.append(pc)
            (op,) = struct.unpack_from("<I", self.code, pc - SQRT)
            self.pc += 4
            w = 64 if op >> 31 else 32
            d, n, m = op & 31, (op >> 5) & 31, (op >> 16) & 31
            a, b = self.get(n, w), self.get(m, w)
            if op & 0xFFFFFC00 == 0x1E260000:
                self.put(d, 32, self.s0)
            elif op & 0xFFFFFC00 == 0x1E270000:
                self.s0 = self.get(n, 32)
            elif op & 0x7F800000 == 0x52800000:  # MOVZ
                self.put(d, w, bv(((op >> 5) & 65535) << (16 * ((op >> 21) & 3)), w))
            elif op & 0x1F800000 == 0x12000000:  # AND/ORR/ANDS immediate
                operation = (op >> 29) & 3
                rhs = bv(logical_immediate(op), w)
                v = f"({{}} {a} {rhs})".format({0: "bvand", 1: "bvor", 3: "bvand"}[operation])
                self.put(d, w, v)
                if operation == 3:
                    self.compare(self.get(d, w), bv(0, w), w)
            elif op & 0x7F800000 in (0x53000000, 0x33000000):  # UBFM, BFM aliases
                r, s = (op >> 16) & 63, (op >> 10) & 63
                if op & 0x7F800000 == 0x33000000 and r == 0:  # BFXIL low bits
                    mask = (1 << (s + 1)) - 1
                    v = f"(bvor (bvand {self.get(d, w)} {bv(~mask, w)}) (bvand {a} {bv(mask, w)}))"
                elif op & 0x7F800000 == 0x53000000 and s == w - 1:
                    v = f"(bvlshr {a} {bv(r, w)})"
                elif op & 0x7F800000 == 0x53000000 and s < r:
                    mask = (1 << (s + 1)) - 1
                    v = f"(bvshl (bvand {a} {bv(mask, w)}) {bv(w - r, w)})"
                else:
                    raise ValueError("unsupported sqrt bitfield mask")
                self.put(d, w, v)
            elif op & 0x7FE0FC00 == 0x1AC02000:  # LSLV
                self.put(d, w, f"(bvshl {a} (bvand {b} {bv(w - 1, w)}))")
            elif op & 0x1F000000 == 0x11000000 or op & 0x1FE0FC00 == 0x0B000000:
                if op & 0x1F000000 == 0x11000000:
                    b = bv(((op >> 10) & 4095) << (12 * ((op >> 22) & 1)), w)
                sub = bool(op & (1 << 30))
                if op & (1 << 29):
                    if not sub or d != 31:
                        raise ValueError("unexpected sqrt flag-setting operation")
                    self.compare(a, b, w)
                else:
                    self.put(d, w, f"({'bvsub' if sub else 'bvadd'} {a} {b})")
            elif op & 0x7FE00C10 == 0x7A400800:  # CCMP Wn,#imm,#nzcv,cond
                old = self.compared[(op >> 12) & 15]
                self.compare(a, bv(m, w), w)
                nzcv = op & 15
                N, Z, C = bool(nzcv & 8), bool(nzcv & 4), bool(nzcv & 2)
                fallback = {0: Z, 1: not Z, 2: C, 3: not C, 5: not N, 8: C and not Z, 9: not C or Z}
                self.compared = {
                    k: f"(ite {old} {val} {str(fallback[k]).lower()})"
                    for k, val in self.compared.items()
                }
            elif op & 0x7FE00800 == 0x1A800000:  # CSEL, CSINC (including CSET/CINC)
                cond = self.compared[(op >> 12) & 15]
                if op & (1 << 10):
                    b = f"(bvadd {b} {bv(1, w)})"
                self.put(d, w, f"(ite {cond} {a} {b})")
            elif op & 0xFFE0FC00 in (0x9B007C00, 0x9BA07C00):  # MUL, UMULL
                if op & 0x00A00000:
                    a, b = zext(self.get(n, 32), 32), zext(self.get(m, 32), 32)
                self.put(d, w, f"(bvmul {a} {b})")
            elif op & 0xFF000010 == 0x54000000:
                taken = next(choices)
                cond = self.compared[op & 15]
                self.guard.append(cond if taken else f"(not {cond})")
                if taken:
                    self.pc = pc + 4 * signed((op >> 5) & 0x7FFFF, 19)
            elif op >> 26 == 5:
                self.pc = pc + 4 * signed(op & 0x3FFFFFF, 26)
            elif op == 0xD65F03C0:
                self.pc = "return"
            else:
                raise ValueError(f"unhandled sqrt opcode {op:08x} at {pc:#x}")
        if list(choices):
            raise ValueError("unused branch choices")
        if self.written - set(range(19)):
            raise ValueError(f"sqrt clobbered callee-saved registers: {self.written}")
        return self
