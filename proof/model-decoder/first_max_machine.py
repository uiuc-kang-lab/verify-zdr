"""Integer-only AArch64 transitions for the linked first-maximum scan and call setup."""

from capstone import CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN, Cs
from capstone.arm64 import (
    ARM64_CC_EQ,
    ARM64_CC_HI,
    ARM64_CC_HS,
    ARM64_CC_LO,
    ARM64_CC_LS,
    ARM64_CC_NE,
    ARM64_OP_IMM,
    ARM64_OP_MEM,
    ARM64_SFT_LSL,
)
from transition import bv


def app(op, *args):
    return "(" + op + " " + " ".join(args) + ")"


def low(x):
    return app("(_ extract 31 0)", x)


def extend(x):
    return app("(_ zero_extend 32)", x)


def join(*items):
    return app("and", *items) if items else "true"


def eq(a, b):
    return app("=", a, b)


def indexed(base, i):
    return app("bvadd", base, app("bvshl", i, bv(2)))


def decode(code, base):
    cs = Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN)
    cs.detail = True
    out = {i.address: i for i in cs.disasm(code, base)}
    if len(out) * 4 != len(code):
        raise ValueError("incomplete linked code decoding")
    return out


class State:
    def __init__(self, program, pc):
        self.program, self.pc = program, pc
        self.x = [f"x{i}" for i in range(31)]
        self.sp = "sp"
        self.mem = "mem"
        self.zero, self.carry = "initial_z", "initial_c"
        self.conditions = []
        self.reads = []
        self.writes = []
        self.visited = []
        self.ret = None

    def reg(self, name):
        if name in ("xzr", "wzr"):
            return bv(0, 32 if name == "wzr" else 64)
        if name == "sp":
            return self.sp
        if name == "fp":
            name = "x29"
        if name == "lr":
            name = "x30"
        v = self.x[int(name[1:])]
        return low(v) if name[0] == "w" else v

    def set(self, name, value):
        if name in ("xzr", "wzr"):
            return
        self.x[int(name[1:])] = extend(value) if name[0] == "w" else value

    def cond(self, cc):
        hi = join(self.carry, app("not", self.zero))
        return {
            ARM64_CC_EQ: self.zero,
            ARM64_CC_NE: app("not", self.zero),
            ARM64_CC_HI: hi,
            ARM64_CC_LS: app("not", hi),
            ARM64_CC_HS: self.carry,
            ARM64_CC_LO: app("not", self.carry),
        }[cc]

    def run(self, stops, choices=()):
        choices = iter(choices)
        while not self.visited or self.pc not in stops:
            i = self.program[self.pc]
            if self.pc in self.visited:
                raise ValueError("unexpected cycle inside cut")
            self.visited.append(self.pc)
            self.pc += 4
            name, ops = i.mnemonic, i.operands
            r = lambda o, i=i: i.reg_name(o.reg)
            arg = lambda o, width, r=r: (
                bv(o.imm % (1 << width), width)
                if o.type == ARM64_OP_IMM
                else self.reg(r(o))
            )
            if name in ("ret", "bl", "b"):
                if name == "ret":
                    self.ret = self.reg(r(ops[0])) if ops else self.x[30]
                    self.pc = None
                else:
                    if name == "bl":
                        self.x[30] = bv(self.pc)
                    self.pc = ops[0].imm
            elif name in ("cbz", "tbnz") or name.startswith("b."):
                if name == "cbz":
                    condition = eq(self.reg(r(ops[0])), bv(0))
                elif name == "tbnz":
                    bit = ops[1].imm
                    condition = eq(
                        app(f"(_ extract {bit} {bit})", self.reg(r(ops[0]))), "#b1"
                    )
                else:
                    condition = self.cond(i.cc)
                take = next(choices)
                self.conditions.append(condition if take else app("not", condition))
                if take:
                    self.pc = ops[-1].imm
            elif name in ("ldr", "str"):
                o = ops[1]
                width = 32 if r(ops[0]).startswith("w") else 64
                if o.type != ARM64_OP_MEM or i.writeback:
                    raise ValueError("unhandled memory operand")
                a = self.reg(i.reg_name(o.mem.base))
                if o.mem.disp:
                    a = app("bvadd", a, bv(o.mem.disp))
                if o.mem.index:
                    if o.shift.type != ARM64_SFT_LSL:
                        raise ValueError("unexpected address extension")
                    a = app(
                        "bvadd",
                        a,
                        app(
                            "bvshl",
                            self.reg(i.reg_name(o.mem.index)),
                            bv(o.shift.value),
                        ),
                    )
                if name == "ldr":
                    self.reads.append((a, width))
                    v = app("select", self.mem, a)
                    if width == 64:
                        v = app(
                            "concat", app("select", self.mem, app("bvadd", a, bv(4))), v
                        )
                    self.set(r(ops[0]), v)
                else:
                    if width != 32:
                        raise ValueError("unexpected store width")
                    v = self.reg(r(ops[0]))
                    self.writes.append((a, v))
                    self.mem = app("store", self.mem, a, v)
            else:
                dest = r(ops[0])
                width = 32 if dest.startswith("w") else 64
                val = lambda j, arg=arg, ops=ops, width=width: arg(ops[j], width)
                if name == "mov":
                    v = val(1)
                elif name == "movk":
                    sh = ops[1].shift.value
                    v = app(
                        "bvor",
                        app(
                            "bvand",
                            val(0),
                            bv(((1 << width) - 1) ^ (65535 << sh), width),
                        ),
                        bv(ops[1].imm << sh, width),
                    )
                elif name == "mvn":
                    v = app("bvnot", val(1))
                elif name in ("add", "and", "orr"):
                    right = val(2)
                    if ops[2].shift.value:
                        if ops[2].shift.type != ARM64_SFT_LSL:
                            raise ValueError("unsupported register shift")
                        right = app("bvshl", right, bv(ops[2].shift.value, width))
                    v = app(
                        {"add": "bvadd", "orr": "bvor", "and": "bvand"}[name],
                        val(1),
                        right,
                    )
                elif name == "lsr":
                    v = app("bvlshr", val(1), val(2))
                elif name == "cmp":
                    self.zero, self.carry = (
                        eq(val(0), val(1)),
                        app("bvuge", val(0), val(1)),
                    )
                    continue
                elif name in ("bics", "tst"):
                    if name == "bics":
                        v = app("bvand", val(1), app("bvnot", val(2)))
                        self.set(dest, v)
                    else:
                        v = app("bvand", val(0), val(1))
                    self.carry, self.zero = "false", eq(v, bv(0, width))
                    continue
                elif name in ("csel", "csinv"):
                    v = app(
                        "ite",
                        self.cond(i.cc),
                        val(1),
                        app("bvnot", val(2)) if name == "csinv" else val(2),
                    )
                else:
                    raise ValueError(f"unsupported {i.address:#x} {name}")
                self.set(dest, v)
        if next(choices, None) is not None:
            raise ValueError("unused branch choice")
        return self
