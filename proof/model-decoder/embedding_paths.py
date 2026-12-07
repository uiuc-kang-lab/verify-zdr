"""Translate the selected Weights::embedding BF16 path to bit-vector transitions."""
from dataclasses import dataclass, field
import struct

from transition import bv, signed


def op(name, *args):
    return "(" + " ".join([name, *args]) + ")"


def plus(x, y):
    return op("bvadd", x, bv(y) if isinstance(y, int) else y)


def read_le(mem, addr, size):
    data = [op("select", mem, plus(addr, k)) for k in reversed(range(size))]
    result = data[0]
    for byte in data[1:]:
        result = op("concat", result, byte)
    return result


def write_le(mem, addr, data, size):
    for k in range(size):
        byte = op(f"(_ extract {8*k+7} {8*k})", data)
        mem = op("store", mem, plus(addr, k), byte)
    return mem


@dataclass
class State:
    regs: list = field(default_factory=lambda: [f"x{i}" for i in range(31)])
    sp: str = "sp"
    memory: str = "mem"
    stores: list = field(default_factory=list)
    reads: list = field(default_factory=list)
    path: list = field(default_factory=list)
    carry: str | None = None
    zero: str | None = None

    def read(self, r):
        return bv(0) if r == 31 else self.regs[r]

    def load(self, dest, address, size):
        self.reads.append((address, size))
        result = read_le(self.memory, address, size)
        self.regs[dest] = op("(_ zero_extend 56)", result) if size == 1 else result

    def store(self, base, data, size):
        self.stores.append((base, size))
        self.memory = write_le(self.memory, base, data, size)

    def cmp(self, a, b):
        self.carry, self.zero = op("bvuge", a, b), op("=", a, b)


def execute(code, state, start, stop, choices):
    """Run to a named cut, or through RET. Check the complete branch-choice trace."""
    decisions = iter(choices)
    pc = start
    for _ in range(80):
        if pc == stop:
            if next(decisions, None) is not None:
                raise ValueError("extra branch choice")
            return pc
        insn, = struct.unpack_from("<I", code, pc)
        d, n, m = insn & 31, (insn >> 5) & 31, (insn >> 16) & 31
        imm = (insn >> 10) & 4095
        nxt = pc + 4
        a, b = state.read(n), state.read(m)
        if insn & 0xffe0fc00 == 0x9b007c00:  # MUL X
            state.regs[d] = op("bvmul", a, b)
        elif insn & 0xffe0ffe0 == 0xaa0003e0:  # MOV Xd,Xm
            state.regs[d] = b
        elif insn & 0xffc00000 in (0x91000000,0xf1000000):
            if insn & 0x20000000:
                if d != 31:
                    raise ValueError("expected CMP immediate")
                state.cmp(a, bv(imm))
            else:
                state.regs[d] = plus(state.sp if n == 31 else a, imm)
        elif insn & 0xffe0fc00 in (0x8b000000,0xeb000000):
            if insn >> 24 == 0x8b:
                state.regs[d] = plus(a, b)
            else:
                state.cmp(a, b)
                if d != 31:
                    state.regs[d] = op("bvsub", a, b)
        elif insn & 0xffe00c10 == 0xfa400000:  # CCMP Xn,Xm,#nzcv,hs
            if (insn >> 12) & 15 != 2:
                raise ValueError("unsupported CCMP condition")
            enabled = state.carry
            state.cmp(a, b)
            state.carry = op("ite", enabled, state.carry, str(bool(insn & 2)).lower())
            state.zero = op("ite", enabled, state.zero, str(bool(insn & 4)).lower())
        elif insn & 0x7f800000 == 0x53000000:  # UBFM, LSL alias
            width = 64 if insn >> 31 else 32
            rot, end = m + (32 if insn & (1<<21) else 0), (insn >> 10) & 63
            if rot != end+1 or rot > width:
                raise ValueError("expected LSL")
            val = a if width == 64 else op("(_ extract 31 0)", a)
            val = op("bvshl", val, bv(width-rot,width))
            state.regs[d] = val if width == 64 else op("(_ zero_extend 32)", val)
        elif insn & 0xffe00000 == 0x2a000000:  # ORR Wd,Wn,Wm,LSL #shift
            val = op("bvor", op("(_ extract 31 0)", a),
                     op("bvshl", op("(_ extract 31 0)", b), bv((insn>>10)&31,32)))
            state.regs[d] = op("(_ zero_extend 32)", val)
        elif insn & 0xffc00000 in (0xf9400000,0x39400000):
            size = 8 if insn >> 24 == 0xf9 else 1
            state.load(d, plus(a, size*imm), size)
        elif insn & 0xffe00c00 == 0xb8000400:  # STR Wt,[Xn],#imm9
            state.store(a, state.read(d), 4)
            state.regs[n] = plus(a, signed((insn>>12)&511,9))
        elif insn & 0xffc003e0 in (0xa98003e0,0xa8c003e0):  # stack pair, pre-store/post-load
            rt2, delta = (insn >> 10) & 31, 8*signed((insn>>15)&127,7)
            if insn & 0x00400000:
                state.load(d, state.sp, 8)
                state.load(rt2, plus(state.sp, 8), 8)
                state.sp = plus(state.sp, delta)
            else:
                state.sp = plus(state.sp, delta)
                state.store(state.sp, state.read(d), 8)
                state.store(plus(state.sp, 8), state.read(rt2), 8)
        elif insn & 0xff000010 == 0x54000000 or insn & 0xff000000 == 0xb4000000:
            if insn >> 24 == 0xb4:
                condition = op("=", state.read(d), bv(0))
            else:
                condition = {1: op("not",state.zero), 2: state.carry,
                             8: op("and",state.carry,op("not",state.zero))}[insn & 15]
            take = next(decisions)
            state.path.append(condition if take else op("not", condition))
            if take:
                nxt = pc + 4*signed((insn>>5)&0x7ffff,19)
        elif insn >> 26 == 0x5:
            nxt = pc + 4*signed(insn & 0x3ffffff,26)
        elif insn == 0xd65f03c0 and stop == "ret":
            if next(decisions, None) is not None:
                raise ValueError("extra return decision")
            return state.regs[30]
        else:
            raise ValueError(f"unsupported BF16 path at +{pc}: {insn:#010x}")
        pc = nxt
    raise ValueError("embedding path did not reach its cut")
