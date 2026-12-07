"""Symbolic ARM64 execution of the selected BF16 decoder constructor."""
from dataclasses import dataclass
import struct

BASE = 0xb3dc04
MEMSET = 0xb8d3b0
LITERAL = 0x200290


def bv(n, width=64):
    return f"(_ bv{n % (1 << width)} {width})"


def signed(n, width):
    return n - (1 << width) if n >> (width - 1) else n


@dataclass(frozen=True)
class Address:
    region: str
    offset: int = 0

    def plus(self, n):
        return Address(self.region, self.offset + n)


def execute(code, literal, choices):
    """Execute one native path. Addresses denote the separated input regions."""
    regs = [f"initial_{i}" for i in range(31)]
    regs[:5] = [Address("model"), "nbytes", Address("cache"), "cells", "cap"]
    regs[8] = Address("out")
    sp = Address("stack")
    saved = {}
    stores = []
    fills = []
    conditions = []
    flags = {}
    q0 = None
    pc = BASE
    visited = set()
    def read(r):
        return bv(0) if r == 31 else regs[r]

    def store(where, width, value):
        if not isinstance(where, Address):
            raise ValueError("unknown write address")
        if where.region == "stack":
            if width != 8:
                raise ValueError("expected 64-bit stack slot")
            saved[where] = value
        else:
            stores.append((where, width, value))

    while BASE <= pc < BASE + len(code) and pc not in visited:
        visited.add(pc)
        op, = struct.unpack_from("<I", code, pc - BASE)
        d, n, m = op & 31, (op >> 5) & 31, (op >> 16) & 31
        next_pc = pc + 4
        if op & 0xff800000 in (0x52800000, 0x72800000, 0x92800000):
            # MOVZ/MOVK W, MOVN X. The only MOVK follows a constant MOVZ.
            imm = (op >> 5) & 65535
            shift = 16 * ((op >> 21) & 3)
            if op >> 24 == 0x92:
                regs[d] = bv(~(imm << shift))
            elif op >> 24 == 0x52:
                regs[d] = bv((imm << shift) & 0xffffffff)
            else:
                base = int(regs[d].split("bv")[1].split()[0])
                regs[d] = bv(((base & ~(65535 << shift)) | imm << shift) & 0xffffffff)
        elif op & 0xffe0ffe0 in (0xaa0003e0, 0x2a0003e0):  # MOV Xd,Xm or MOV Wd,WZR
            if op >> 31 == 0 and m != 31:
                raise ValueError("unsupported 32-bit register move")
            regs[d] = read(m)
        elif op & 0xffc00000 in (0x91000000, 0xd1000000, 0xb1000000):
            # ADD/SUB X immediate or CMN. CMN sets carry and zero.
            imm = (op >> 10) & 4095
            val = sp if n == 31 else read(n)
            if op >> 24 == 0xb1:
                if d != 31:
                    raise ValueError("expected CMN")
                total = f"(bvadd {val} {bv(imm)})"
                carry = f"(bvult {total} {val})"
                flags = {"cs": carry, "hi": f"(and {carry} (distinct {total} {bv(0)}))"}
            else:
                delta = -imm if op >> 24 == 0xd1 else imm
                value = val.plus(delta) if isinstance(val, Address) else f"(bvadd {val} {bv(delta)})"
                if d == 31:
                    sp = value
                else:
                    regs[d] = value
        elif op & 0xffe0fc1f == 0xeb00001f:  # CMP Xn,Xm
            flags = {"ne": f"(distinct {read(n)} {read(m)})"}
        elif op & 0xff000010 == 0x54000000:
            condition = flags[{1: "ne", 2: "cs", 8: "hi"}[op & 15]]
            take = choices[len(conditions)]
            conditions.append(condition if take else f"(not {condition})")
            if take:
                next_pc = pc + 4 * signed((op >> 5) & 0x7ffff, 19)
        elif op & 0xffc00000 == 0xd3400000:  # UBFM Xd,Xn,#r,#s (LSL alias)
            rot, end = (op >> 16) & 63, (op >> 10) & 63
            if end != rot - 1:
                raise ValueError("unsupported UBFM field")
            regs[d] = f"(bvshl {read(n)} {bv(64 - rot)})"
        elif op & 0xffe00000 == 0xcb000000:  # SUB Xd,Xn,Xm,LSL #shift
            regs[d] = f"(bvsub {read(n)} (bvshl {read(m)} {bv((op >> 10) & 63)}))"
        elif op & 0xff000000 in (0xa9000000, 0xa8000000):
            # 64-bit STP/LDP. Preserve pre/post-index writeback on SP.
            mode = (op >> 23) & 3
            delta = 8 * signed((op >> 15) & 127, 7)
            rt2 = (op >> 10) & 31
            base = sp if n == 31 else read(n)
            loc = base if mode == 1 else base.plus(delta)
            if op & (1 << 22):
                regs[d], regs[rt2] = saved[loc], saved[loc.plus(8)]
            else:
                store(loc, 8, read(d))
                store(loc.plus(8), 8, read(rt2))
            if mode != 2:
                if n != 31 or mode not in (1, 3):
                    raise ValueError("unexpected pair writeback")
                sp = base.plus(delta)
        elif op & 0xffc00000 in (0xf9000000, 0xf9400000, 0x39000000, 0x3dc00000, 0x3d800000):
            cls = op & 0xffc00000
            width = 16 if cls in (0x3dc00000, 0x3d800000) else 1 if cls == 0x39000000 else 8
            base = sp if n == 31 else read(n)
            loc = base.plus(width * ((op >> 10) & 4095))
            if cls == 0xf9400000:
                regs[d] = saved[loc]
            elif cls == 0x3dc00000:
                if d != 0 or loc != Address("image", LITERAL):
                    raise ValueError("unexpected vector load")
                q0 = literal
            elif cls == 0x3d800000:
                if d != 0 or q0 is None:
                    raise ValueError("unknown vector value")
                for j, lane in enumerate(struct.unpack("<QQ", q0)):
                    store(loc.plus(8 * j), 8, bv(lane))
            else:
                val = read(d)
                store(loc, width, f"((_ extract 7 0) {val})" if width == 1 else val)
        elif op & 0x9f000000 == 0x90000000:  # ADRP
            page_delta = signed((((op >> 5) & 0x7ffff) << 2) | ((op >> 29) & 3), 21)
            regs[d] = Address("image", (pc & ~4095) + (page_delta << 12))
        elif op >> 26 == 0x25:  # BL to the linked memset
            target = pc + 4 * signed(op & 0x3ffffff, 26)
            if target != MEMSET:
                raise ValueError("unexpected linked callee")
            dest, fill, count = regs[:3]
            fills.append((dest, fill, count))
            # Ordinary memset returns its destination, touches only its region
            # and preserves SP plus the AAPCS64 callee-saved general registers.
            regs[:19] = [f"call{len(fills)}_{r}" for r in range(19)]
            regs[0] = dest
            regs[30] = f"call{len(fills)}_30"
            flags = {}
            q0 = None
        elif op == 0xd65f03c0:  # RET X30
            return visited, conditions, stores, fills, saved, sp, regs
        else:
            raise ValueError(f"unmodeled instruction at {pc:#x}: {op:#x}")
        pc = next_pc
    raise ValueError("control flow escaped the constructor or cycled")
