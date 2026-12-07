"""Small A64 transition interpreter for Decoder::step's BF16 first norm call.

Machine words are 64-bit SMT terms. A named, separated base plus a constant
offset permits exact lookup of the aligned stack/decoder slots on this path.
"""
import struct

from transition import Address, bv, signed

STEP = 0xb3dcfc
EMBED = 0xb3a488
EMBED_RETURN = 0xb3ddf4
NORM = 0xb3a6c0
SLICE_FAIL = 0xb95330
MASK = (1 << 64) - 1


def term(value):
    if isinstance(value, int):
        return bv(value)
    if isinstance(value, Address):
        if value.region == "image":
            return bv(value.offset)
        return f"(bvadd {value.region} {bv(value.offset)})"
    return value


def plus(a, b):
    if isinstance(b, int):
        if isinstance(a, Address):
            return a.plus(signed(b & MASK, 64))
        if isinstance(a, int):
            return (a+b) & MASK
    return f"(bvadd {term(a)} {term(b)})"


def operation(name, a, b):
    if isinstance(a, int) and isinstance(b, int):
        return {"bvsub":lambda:a-b, "bvmul":lambda:a*b, "bvshl":lambda:a<<b,
                "bvlshr":lambda:a>>b, "bvand":lambda:a&b}[name]() & MASK
    if name == "bvshl" and b == 0:
        return a
    return f"({name} {term(a)} {term(b)})"


def equal(a, b):
    return f"(= {term(a)} {term(b)})"


def unsigned_le(a, b):
    return f"(bvule {term(a)} {term(b)})"


class Trace:
    def __init__(self):
        self.pc = STEP
        self.sp = Address("stack", 8576)
        self.regs = [f"x{i}" for i in range(31)]
        self.regs[:4] = [Address("obj"), "token", Address("logits"), "loglen"]
        self.slots = {Address("obj", k):v for k,v in (
            (0, 2), (8, Address("model")), (16, "total"), (40, "pos"), (96, "cap"))}
        self.carry, self.zero = "entry_cf", "entry_zf"
        self.path, self.pcs, self.stores, self.reads = [], [], [], []
        self.calls = []

    def read(self, r):
        return 0 if r == 31 else self.regs[r]

    def base(self, r):
        return self.sp if r == 31 else self.regs[r]

    def set_base(self, r, value):
        if r == 31:
            self.sp = value
        else:
            self.regs[r] = value

    def address(self, where):
        if not isinstance(where, Address) or where.region not in ("stack", "obj") or where.offset % 8:
            raise ValueError(f"unclassified or unaligned access at {self.pc:#x}: {where}")
        return where

    def load(self, r, where):
        where = self.address(where)
        self.reads.append(where)
        if r == 31:
            return
        if where not in self.slots:
            raise ValueError(f"read of an uninitialized modeled slot at {self.pc:#x}: {where}")
        self.regs[r] = self.slots[where]

    def store(self, r, where):
        where = self.address(where)
        self.stores.append(where)
        self.slots[where] = self.read(r)

    def compare(self, a, b):
        self.carry, self.zero = unsigned_le(b, a), equal(a, b)

    def condition(self, cc):
        return {0:self.zero, 1:f"(not {self.zero})", 2:self.carry, 3:f"(not {self.carry})",
                8:f"(and {self.carry} (not {self.zero}))",
                9:f"(or (not {self.carry}) {self.zero})"}[cc]

    def embedding_return(self):
        # CANDIDATE_BF16_EMBED_RETURN restores SP and LR. X19..X28, the
        # caller's slots and the packed model survive its write frame. Use
        # fresh unconstrained values for every caller-saved GPR and flags.
        if self.pc != EMBED:
            raise ValueError("not at the verified embedding entry")
        self.regs[:19] = [f"after_x{i}" for i in range(19)]
        self.carry, self.zero = "after_cf", "after_zf"
        self.pc = self.regs[30]

    def execute(self, code, decisions, stops):
        choices = iter(decisions)
        for _ in range(200):
            pc = self.pc
            if pc in stops:
                if next(choices, None) is not None:
                    raise ValueError("unused native branch choice")
                return pc
            if not isinstance(pc,int) or not STEP <= pc < STEP+len(code):
                raise ValueError(f"unexpected control transfer {pc}")
            ins, = struct.unpack_from("<I", code, pc-STEP)
            self.pcs.append(pc)
            d, n, m = ins & 31, (ins >> 5) & 31, (ins >> 16) & 31
            nxt = pc + 4
            if ins & 0xff800000 in (0x52800000, 0x72800000):  # MOVZ/MOVK W
                shift = 16*((ins >> 21) & 1)
                value = ((ins >> 5) & 65535) << shift
                if ins >> 24 == 0x72:
                    old = self.read(d)
                    if not isinstance(old, int):
                        raise ValueError("unexpected symbolic MOVK")
                    value |= old & ~(65535 << shift)
                self.regs[d] = value & 0xffffffff
            elif ins & 0xffe0ffe0 in (0xaa0003e0, 0xaa2003e0):  # MOV/MVN X
                a = self.read(m)
                self.regs[d] = f"(bvnot {term(a)})" if ins & (1<<21) else a
            elif ins & 0xff800000 in (0x91000000, 0xd1000000, 0xf1000000):
                imm = ((ins >> 10) & 4095) << (12 if ins & (1<<22) else 0)
                if ins >> 24 == 0xf1 and d == 31:
                    self.compare(self.base(n), imm)
                elif ins >> 24 in (0x91,0xd1):
                    self.set_base(d,plus(self.base(n), -imm if ins >> 24 == 0xd1 else imm))
                else:
                    raise ValueError("unexpected flag-setting immediate")
            elif ins & 0xffe00000 in (0x8b000000, 0xcb000000, 0xeb000000):
                b = operation("bvshl",self.read(m),(ins >> 10) & 63)
                a = self.read(n)
                if ins >> 24 == 0xeb:
                    self.compare(a,b)
                if d != 31:
                    self.regs[d] = plus(a,b) if ins >> 24 == 0x8b else operation("bvsub",a,b)
            elif ins & 0xffe0fc00 == 0x9b007c00:
                self.regs[d] = operation("bvmul",self.read(n),self.read(m))
            elif ins & 0xffc00000 == 0xd3400000:
                rot, end = (ins >> 16) & 63, (ins >> 10) & 63
                if end == 63:
                    name, shift = "bvlshr", rot
                elif rot == end+1:
                    name, shift = "bvshl", 64-rot
                else:
                    raise ValueError("unsupported bitfield")
                self.regs[d] = operation(name,self.read(n),shift)
            elif ins & 0xffff0000 == 0xf2400000:  # ANDS X, unrotated low bitmask
                mask = (1 << (((ins >> 10) & 63)+1))-1
                v = operation("bvand",self.read(n),mask)
                self.regs[d] = v
                self.carry, self.zero = "false", equal(v,0)
            elif ins & 0xffe0fc1f == 0x6a20001f:  # BICS WZR,Wn,Wm, no shift
                a, b = term(self.read(n)), term(self.read(m))
                bits = f"(bvand ((_ extract 31 0) {a}) (bvnot ((_ extract 31 0) {b})))"
                self.carry, self.zero = "false", f"(= {bits} #x00000000)"
            elif ins & 0xffe00c00 == 0x9a800000:  # CSEL X
                self.regs[d] = f"(ite {self.condition((ins>>12)&15)} {term(self.read(n))} {term(self.read(m))})"
            elif ins & 0x9f000000 in (0x90000000,0x10000000):  # ADRP/ADR
                imm = signed((((ins >> 5) & 0x7ffff) << 2) | ((ins >> 29)&3),21)
                addr = (pc & ~4095) + (imm << 12) if ins >> 31 else pc + imm
                self.regs[d] = Address("image",addr)
            elif ins & 0xff000000 in (0xa9000000,0xa8000000):  # STP/LDP X
                change = signed((ins >> 15)&127,7)*8
                mode = (ins >> 23)&3
                if mode not in (1,2,3):
                    raise ValueError("unsupported pair mode")
                base = self.base(n)
                addr = base if mode == 1 else plus(base,change)
                access = self.load if ins & (1<<22) else self.store
                access(d,addr)
                access((ins >> 10)&31,plus(addr,8))
                if mode != 2:
                    self.set_base(n,plus(base,change))
            elif ins & 0xffc00000 in (0xf9000000,0xf9400000):
                addr = plus(self.base(n),8*((ins>>10)&4095))
                (self.load if ins & (1<<22) else self.store)(d,addr)
            elif ins & 0xffe00c00 == 0xf8400c00:  # LDR Xt,[Xn,#imm]!
                addr = plus(self.base(n),signed((ins>>12)&511,9))
                self.set_base(n,addr)
                self.load(d,addr)
            elif ins & 0xff000010 == 0x54000000 or ins & 0xff000000 == 0xb4000000:
                cond = equal(self.read(d),0) if ins >> 24 == 0xb4 else self.condition(ins&15)
                take = next(choices)
                self.path.append(cond if take else f"(not {cond})")
                if take:
                    nxt = pc + 4*signed((ins>>5)&0x7ffff,19)
            elif ins >> 26 in (0x05,0x25):
                nxt = pc + 4*signed(ins&0x3ffffff,26)
                if ins >> 26 == 0x25:
                    self.calls.append((pc, nxt))
                    self.regs[30] = pc+4
            elif ins != 0xd503201f:  # NOP
                raise ValueError(f"unsupported instruction at {pc:#x}: {ins:#010x}")
            self.pc = nxt
        raise ValueError("did not reach declared native cut")
