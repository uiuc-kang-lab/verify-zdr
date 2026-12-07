"""Integer, SIMD-word transfer and stack semantics for the linked BPE and pair search."""

from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM, ARM64_SFT_LSL, ARM64_SFT_LSR
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import register, require
from prefill_machine import Stack, Trace, bits, minus, narrow, plus
from text_machine import store_list

BPE = 0xB3BBC4
PAIR = 0xB3BFC4
INITIAL = 0x9400A0
MERGES = 0x6F0AF0
RECORDS = 151387
SIZE = 16 * RECORDS


def add(a, b):
    return app("bvadd", bits(a), bits(b))


def shr(a, n):
    return app("bvlshr", bits(a), bv(n))


def shl(a, n):
    return app("bvshl", bits(a), bv(n))


def scaled(p, i, n=2):
    return add(p, shl(i, n))


def ult(a, b):
    return app("bvult", a, b)


def le(a, b):
    return app("bvule", a, b)


def different(a, b):
    return app("distinct", a, b)


def regs(t, pairs):
    return join(*(eq(bits(t.x[k]), bits(v)) for k, v in pairs.items()))


def bank(t, start=19):
    return regs(t, {i: f"r{i}" for i in range(start, 31)})


class Native(Trace):
    def __init__(self, program, pc):
        super().__init__(program, pc)
        self.vec = {f"q{i}": f"v{i}" for i in range(32)}
        self.events = []
        self.frame_size = 176 if pc == BPE else 16
        self.instructions = []

    def at(self, pc):
        t = super().at(pc)
        t.events = []
        t.instructions = []
        return t

    def read(self, p, n):
        if not isinstance(p, Stack):
            self.events.append("R")
        return super().read(p, n)

    def store(self, p, n, v):
        if not isinstance(p, Stack):
            self.events.append("W")
        return super().store(p, n, v)

    def get(self, r):
        if r.startswith("q"):
            return self.vec[r]
        return super().get(r)

    def put(self, r, v):
        if r.startswith("q"):
            self.vec[r] = v
        else:
            super().put(r, v)

    def walk(self, stop, taken=()):
        seen = set()
        choices = set(taken)
        branches = set()
        while not seen or self.pc not in stop:
            pc = self.pc
            require(pc not in seen, f"unclosed BPE cut {pc:#x}")
            seen.add(pc)
            self.instructions.append(pc)
            ins = self.program[pc]
            op, ops = ins.mnemonic, ins.operands

            def reg(j, ins=ins, ops=ops):
                return register(ins, ops[j])

            def w(r):
                return 32 if r.startswith("w") else 128 if r.startswith("q") else 64

            def arg(i, n, reg=reg, ops=ops):
                o = ops[i]
                v = bv(o.imm, n) if o.type == ARM64_OP_IMM else self.get(reg(i))
                if o.shift.value:
                    require(
                        o.shift.type in (ARM64_SFT_LSL, ARM64_SFT_LSR),
                        "unsupported operand shift",
                    )
                    v = app(
                        "bvshl" if o.shift.type == ARM64_SFT_LSL else "bvlshr",
                        bits(v),
                        bv(o.shift.value, n),
                    )
                return v

            def flags(a, b):
                self.flags = {
                    k: app(f, a, b)
                    for k, f in [
                        ("eq", "="),
                        ("ne", "distinct"),
                        ("lo", "bvult"),
                        ("ls", "bvule"),
                        ("hs", "bvuge"),
                        ("hi", "bvugt"),
                        ("lt", "bvslt"),
                    ]
                }

            self.pc += 4
            if op in ("b", "bl"):
                if op == "bl":
                    self.x[30] = bv(pc + 4)
                self.pc = ops[0].imm
            elif op == "ret":
                self.ret = self.x[30]
                self.pc = None
            elif op.startswith("b.") or op in ("cbz", "tbz", "tbnz"):
                if op.startswith("b."):
                    test = self.flags[op[2:]]
                elif op == "cbz":
                    test = eq(bits(self.get(reg(0))), bv(0, w(reg(0))))
                else:
                    b = ops[1].imm
                    test = eq(
                        app(f"(_ extract {b} {b})", self.get(reg(0))),
                        "#b0" if op == "tbz" else "#b1",
                    )
                branches.add(pc)
                self.conditions.append(test if pc in choices else app("not", test))
                if pc in choices:
                    self.pc = ops[-1].imm
            elif op in (
                "ldrb",
                "ldurb",
                "ldur",
                "ldr",
                "ldp",
                "strb",
                "stur",
                "str",
                "stp",
            ):
                pair = op in ("ldp", "stp")
                k = 2 if pair else 1
                m = ops[k]
                require(
                    m.type == ARM64_OP_MEM
                    and not m.ext
                    and m.shift.type in (0, ARM64_SFT_LSL),
                    "unsupported BPE addressing",
                )
                base = ins.reg_name(m.mem.base)
                base = {"fp": "x29", "lr": "x30"}.get(base, base)
                p = plus(self.get(base), m.mem.disp)
                if m.mem.index:
                    index = self.get(ins.reg_name(m.mem.index))
                    p = scaled(p, index, m.shift.value)
                for j in range(k):
                    r = reg(j)
                    n = 8 if op in ("ldrb", "ldurb", "strb") else w(r)
                    ptr = plus(p, j * n // 8)
                    if isinstance(ptr, Stack):
                        require(
                            0 <= ptr.offset <= self.frame_size - n // 8,
                            "BPE private stack access outside allocated frame",
                        )
                    if op.startswith("ld"):
                        v = self.read(ptr, n)
                        self.put(r, app("(_ zero_extend 24)", v) if n == 8 else v)
                    else:
                        v = self.get(r)
                        self.store(ptr, n, narrow(v, n) if n < w(r) else v)
                if ins.writeback:
                    self.put(base, plus(p, ops[k + 1].imm) if len(ops) > k + 1 else p)
            elif op in ("mov", "movk", "adrp", "mvn"):
                n = w(reg(0))
                if op == "movk":
                    part = 0xFFFF << ops[1].shift.value
                    v = app(
                        "bvor", app("bvand", self.get(reg(0)), bv(~part, n)), arg(1, n)
                    )
                elif op == "mvn":
                    v = app("bvnot", arg(1, n))
                else:
                    v = arg(1, n)
                self.put(reg(0), v)
            elif op in (
                "cmp",
                "cmn",
                "subs",
                "ands",
                "csel",
                "add",
                "sub",
                "orr",
                "and",
                "lsl",
                "mul",
                "udiv",
            ):
                n = w(reg(0))
                k = int(op not in ("cmp", "cmn"))
                a = arg(k, n)
                b = arg(k + 1, n)
                if op == "csel":
                    v = app(
                        "ite",
                        self.flags[ins.op_str.rsplit(", ", 1)[1]],
                        bits(a),
                        bits(b),
                    )
                elif op in ("cmp", "cmn", "subs"):
                    if op == "cmn":
                        require(
                            ops[1].type == ARM64_OP_IMM and ops[1].imm == 1,
                            "unexpected CMN",
                        )
                        flags(bits(a), bv(-1, n))
                    else:
                        flags(bits(a), bits(b))
                    if op in ("cmp", "cmn"):
                        continue
                    v = plus(a, -ops[2].imm) if isinstance(a, Stack) else minus(a, b)
                elif op == "add" and isinstance(a, Stack):
                    v = plus(a, ops[2].imm)
                else:
                    fn = {
                        "add": "bvadd",
                        "sub": "bvsub",
                        "and": "bvand",
                        "ands": "bvand",
                        "orr": "bvor",
                        "lsl": "bvshl",
                        "mul": "bvmul",
                        "udiv": "bvudiv",
                    }[op]
                    v = app(fn, bits(a), bits(b))
                    if op == "ands":
                        flags(v, bv(0, n))
                        self.flags.update(lo="true", hs="false", ls="true", hi="false")
                    if op == "sub" and isinstance(a, Stack):
                        v = plus(a, -ops[2].imm)
                self.put(reg(0), v)
            else:
                raise ValueError(f"unsupported BPE instruction {pc:#x} {op}")
        require(choices <= branches, f"unreached branch choice {choices - branches}")
        return self


def put_cut(g, name, t, domain="true", guard="true", **checks):
    require(name not in g, "duplicate BPE proof cut")
    g[name] = (t, domain, guard, checks)


def saved(t, start):
    return join(eq(bits(t.sp), bits(Stack(start))), eq(bits(t.ret), "r30"), bank(t))


def unchanged(t):
    return store_list(t, [])
