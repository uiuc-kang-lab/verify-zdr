"""A64 integer, stack and call transitions used by the normally entered prefill loop."""

from copy import deepcopy
from dataclasses import dataclass

from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM, ARM64_SFT_LSL
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import register, require

RESET, ZERO, POLL, STEP = 0xB3F660, 0xB8D3B0, 0xB89F0C, 0xB3DCFC
CANCEL, MAXIMUM = 0xB0D48C, 0xB3B708
VOCAB = 151936


@dataclass(frozen=True)
class Stack:
    # Offset relative to the generate frame after its 160-byte allocation.
    offset: int


def bits(v):
    if isinstance(v, Stack):
        return app("bvadd", "frame", bv(v.offset))
    return v


def narrow(v, n):
    return app(f"(_ extract {n - 1} 0)", bits(v)) if n < 64 else bits(v)


def widen(v, n):
    return app(f"(_ zero_extend {64 - n})", v) if n < 64 else v


def plus(v, k):
    if isinstance(v, Stack):
        return Stack(v.offset + k)
    return app("bvadd", v, bv(k)) if k else v


def minus(v, w):
    return app("bvsub", v, w)


def rd(v, n):
    return app(f"read{n}", bits(v))


def uf_declarations():
    s = "(set-logic QF_UFBV)\n"
    for w in (8, 16, 32, 64):
        s += f"(declare-fun read{w} ((_ BitVec 64)) (_ BitVec {w}))\n"
    return s


def declarations(names):
    return "".join(f"(declare-const {v} (_ BitVec 64))\n" for v in sorted(names))


class Trace:
    def __init__(self, program, pc):
        self.program, self.pc = program, pc
        self.x = [f"r{i}" for i in range(31)]
        self.sp = Stack(160)
        self.stack = {}
        self.loads, self.stores, self.calls, self.conditions = [], [], [], []
        self.fresh = set()
        self.flags = {}
        self.ret = None

    def at(self, newpc):
        # Reuse the actual incoming live registers and stack but start a new cut.
        t = deepcopy(self, {id(self.program): self.program})
        t.pc = newpc
        t.loads, t.stores, t.calls, t.conditions = [], [], [], []
        t.flags = {}
        return t

    def read(self, p, n):
        if not isinstance(p, Stack):
            self.loads.append((p, n))
            return rd(p, n)
        # Stack slots sometimes narrow the high half of a 32-bit pollfd field.
        for (off, w), value in self.stack.items():
            a = p.offset - off
            if 0 <= a and a * 8 + n <= w:
                if a == 0 and n == w:
                    return value
                return app(f"(_ extract {a * 8 + n - 1} {a * 8})", bits(value))
        raise ValueError(f"read of unknown stack slot {p}/{n}")

    def store(self, p, n, value):
        self.stores.append((p, n, value))
        if isinstance(p, Stack):
            for off, w in tuple(self.stack):
                if p.offset < off + w // 8 and off < p.offset + n // 8:
                    # Keep unaffected byte ranges for partially overlapping writes.
                    old = self.stack.pop((off, w))
                    for k in range(off, off + w // 8):
                        if k < p.offset or k >= p.offset + n // 8:
                            a = 8 * (k - off)
                            self.stack[k, 8] = app(
                                f"(_ extract {a + 7} {a})", bits(old)
                            )
            self.stack[p.offset, n] = value

    def get(self, reg):
        if reg == "sp":
            return self.sp
        n = 32 if reg.startswith("w") else 64
        if reg in ("xzr", "wzr"):
            return bv(0, n)
        v = self.x[int(reg[1:])]
        return narrow(v, 32) if n == 32 else v

    def put(self, reg, v):
        if reg == "sp":
            self.sp = v
        elif reg not in ("xzr", "wzr"):
            self.x[int(reg[1:])] = widen(v, 32) if reg.startswith("w") else v

    def call(self, target, site):
        a = tuple(self.x[:4])
        if target == POLL:
            descriptor = a[0]
            require(isinstance(descriptor, Stack), "unidentified pollfd")
            fields = tuple(
                self.read(plus(descriptor, k), n)
                for k, n in ((0, 32), (4, 16), (6, 16))
            )
        else:
            require(target in (RESET, ZERO, STEP, CANCEL), "unbound call target")
            fields = ()
        self.calls.append((target, a, fields))
        for i in (*range(19), 30):
            name = f"call_{site:x}_{i}"
            self.fresh.add(name)
            self.x[i] = name
        self.flags = {}
        if target == POLL:
            self.x[0] = "status"
            self.store(plus(descriptor, 6), 16, narrow("events", 16))
        elif target == CANCEL:
            self.x[0] = app("ite", cancel_law(), bv(1), bv(0))

    def run(self, stops, choices=()):
        decisions = iter(choices)
        visited = set()
        while not visited or self.pc not in stops:
            require(self.pc not in visited, "unexpected cycle inside prefill cut")
            visited.add(self.pc)
            i = self.program[self.pc]
            self.pc += 4
            op, operands = i.mnemonic, i.operands
            reg = lambda k, i=i, operands=operands: register(i, operands[k])
            width = lambda r: 32 if r.startswith("w") else 64
            arg = lambda k, n, operands=operands, reg=reg: (
                bv(operands[k].imm, n)
                if operands[k].type == ARM64_OP_IMM
                else self.get(reg(k))
            )
            if op == "b":
                self.pc = operands[0].imm
            elif op == "bl":
                dest = operands[0].imm
                if dest in stops:
                    self.x[30] = bv(self.pc)
                    self.pc = dest
                else:
                    self.call(dest, i.address)
            elif op == "ret":
                self.ret = self.x[30] if not operands else self.get(reg(0))
                self.pc = None
            elif op.startswith("b.") or op in ("tbz", "tbnz", "cbz", "cbnz"):
                if op.startswith("b."):
                    cond = self.flags[op[2:]]
                elif op in ("cbz", "cbnz"):
                    cond = eq(bits(self.get(reg(0))), bv(0, width(reg(0))))
                    if op == "cbnz":
                        cond = app("not", cond)
                else:
                    k = operands[1].imm
                    cond = eq(
                        app(f"(_ extract {k} {k})", self.get(reg(0))),
                        "#b0" if op == "tbz" else "#b1",
                    )
                take = next(decisions)
                self.conditions.append(cond if take else app("not", cond))
                if take:
                    self.pc = operands[-1].imm
            elif op.startswith(("ld", "st")):
                pair = op in ("stp", "ldp")
                k = 2 if pair else 1
                m = operands[k]
                require(
                    m.type == ARM64_OP_MEM and m.ext == 0, "unsupported memory operand"
                )
                base = i.reg_name(m.mem.base)
                base = {"fp": "x29", "lr": "x30"}.get(base, base)
                p = plus(self.get(base), m.mem.disp)
                if m.mem.index:
                    require(m.shift.type in (0, ARM64_SFT_LSL), "unhandled index shift")
                    p = app(
                        "bvadd",
                        bits(p),
                        app(
                            "bvshl",
                            self.get(i.reg_name(m.mem.index)),
                            bv(m.shift.value),
                        ),
                    )
                for j in range(k):
                    w = (
                        8
                        if op == "strb"
                        else 16
                        if op in ("ldurh", "ldrh")
                        else width(reg(j))
                    )
                    loc = plus(p, j * w // 8)
                    if op.startswith("ld"):
                        v = self.read(loc, w)
                        self.put(
                            reg(j), app(f"(_ zero_extend {32 - w})", v) if w < 32 else v
                        )
                    else:
                        v = self.get(reg(j))
                        if w < width(reg(j)):
                            v = app(f"(_ extract {w - 1} 0)", v)
                        self.store(loc, w, v)
                if i.writeback:
                    self.put(
                        base,
                        plus(p, operands[k + 1].imm) if len(operands) > k + 1 else p,
                    )
            elif op in ("cmp", "subs"):
                w = width(reg(0))
                offset = 0 if op == "cmp" else 1
                a, b = bits(arg(offset, w)), bits(arg(offset + 1, w))
                z, c = eq(a, b), app("bvuge", a, b)
                self.flags = {
                    "eq": z,
                    "ne": app("not", z),
                    "hs": c,
                    "hi": join(c, app("not", z)),
                }
                if op == "subs":
                    self.put(reg(0), minus(a, b))
            elif op in ("tst", "ccmp", "cset"):
                if op == "tst":
                    self.flags = {
                        "eq": eq(app("bvand", arg(0, 32), arg(1, 32)), bv(0, 32))
                    }
                elif op == "ccmp":
                    require(
                        i.op_str.endswith(", eq"), "unsupported conditional compare"
                    )
                    neg = (
                        app("bvslt", arg(0, 32), arg(1, 32))
                        if operands[1].imm == 0
                        else None
                    )
                    require(
                        neg is not None and operands[1].type == ARM64_OP_IMM,
                        "unsupported CCMP subtraction",
                    )
                    self.flags = {
                        "mi": app(
                            "ite",
                            self.flags["eq"],
                            neg,
                            "true" if operands[2].imm & 8 else "false",
                        )
                    }
                else:
                    require(i.op_str.endswith(", mi"), "unexpected CSET condition")
                    self.put(reg(0), app("ite", self.flags["mi"], bv(1, 32), bv(0, 32)))
            else:
                dst = reg(0)
                w = width(dst)
                if op == "mov":
                    v = arg(1, w)
                elif op == "movk":
                    shift = operands[1].shift.value
                    v = app(
                        "bvor",
                        app("bvand", arg(0, w), bv(~(65535 << shift), w)),
                        bv(operands[1].imm << shift, w),
                    )
                elif op == "mvn":
                    v = app("bvnot", arg(1, w))
                elif op in ("add", "sub", "lsl", "lsr", "and"):
                    a, b = arg(1, w), arg(2, w)
                    if isinstance(a, Stack):
                        require(
                            op in ("add", "sub") and operands[2].type == ARM64_OP_IMM,
                            "nonconstant stack arithmetic",
                        )
                        v = plus(
                            a, operands[2].imm if op == "add" else -operands[2].imm
                        )
                    else:
                        v = app(
                            {
                                "add": "bvadd",
                                "sub": "bvsub",
                                "lsl": "bvshl",
                                "lsr": "bvlshr",
                                "and": "bvand",
                            }[op],
                            bits(a),
                            bits(b),
                        )
                else:
                    raise ValueError(
                        f"unhandled A64 instruction {i.address:#x} {op} {i.op_str}"
                    )
                self.put(dst, v)
        require(next(decisions, None) is None, "unused prefill branch decision")
        return self


def cancel_law():
    return app(
        "or",
        app("bvslt", narrow("status", 32), bv(0, 32)),
        app("distinct", app("bvand", narrow("events", 16), bv(0x2038, 16)), bv(0, 16)),
    )
