"""Enumerate the acyclic paths between actual pretokenizer loop headers."""

from copy import deepcopy
from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_REG
from chat_format_cuts import le, lt, same
from encode_machine import EncodeTrace
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import register, require
from prefill_machine import bits, narrow, plus, rd, widen

PIECE, AT, SEARCH = 0xB3CFD8, 0xB3CEE4, 0xB3C28C
CATEGORIES = (
    ("letter", 0x9404D4, 5416),
    ("number", 0x941A4C, 1152),
    ("space", 0x9419FC, 80),
)


def disj(*v):
    return app("or", *v) if v else "false"


def choice(p, a, b):
    return app("ite", p, a, b)


def zero(v, n=64):
    return eq(v, bv(0, n))


def fits(c, lo, hi):
    return join(app("bvuge", c, bv(lo, 32)), app("bvule", c, bv(hi, 32)))


def category(name, c):
    return app(name, c)


def scalar(ptr):
    bs = [rd(plus(ptr, i), 8) for i in range(4)]

    def bits8(i, m):
        return app("bvand", widen(bs[i], 8), bv(m))

    def combine(parts):
        v = bv(0)
        for part, shift in parts:
            v = app("bvor", v, app("bvshl", part, bv(shift)))
        return v

    cp = [widen(bs[0], 8)]
    for width in (2, 3, 4):
        parts = [(bits8(0, (1 << (7 - width)) - 1), 6 * (width - 1))] + [
            (bits8(i, 63), 6 * (width - 1 - i)) for i in range(1, width)
        ]
        cp.append(combine(parts))
    width = choice(
        lt(bs[0], bv(128, 8)),
        bv(1),
        choice(
            lt(bs[0], bv(224, 8)), bv(2), choice(lt(bs[0], bv(240, 8)), bv(3), bv(4))
        ),
    )
    c = choice(
        eq(width, bv(1)),
        cp[0],
        choice(eq(width, bv(2)), cp[1], choice(eq(width, bv(3)), cp[2], cp[3])),
    )
    ranges = [(0, 0x7F), (0x80, 0x7FF), (0x800, 0xFFFF), (0x10000, 0x10FFFF)]
    valid = disj(
        *(
            join(
                eq(width, bv(w)),
                fits(narrow(cp[w - 1], 32), low, hi),
                app("not", fits(narrow(cp[w - 1], 32), 0xD800, 0xDFFF)),
                *[
                    eq(app("bvand", bs[i], bv(0xC0, 8)), bv(0x80, 8))
                    for i in range(1, w)
                ],
                app("bvule", bs[0], bv(0xF7, 8)),
                app("bvuge", bs[0], bv(0xC0, 8)) if w > 1 else "true",
            )
            for w, (low, hi) in enumerate(ranges, 1)
        )
    )
    return c, width, valid


def newline(c):
    return disj(eq(c, bv(10)), eq(c, bv(13)))


class PieceTrace(EncodeTrace):
    def __init__(self, program, pc):
        super().__init__(program, pc)
        self.trusted_calls = []
        self.visited = []

    def at(self, pc):
        t = super().at(pc)
        t.trusted_calls = []
        t.visited = []
        return t

    def op(self, decision=False):
        pc = self.pc
        ins = self.program[pc]
        op, ops = ins.mnemonic, ins.operands
        self.visited.append(pc)

        def reg(k):
            return register(ins, ops[k])

        w = (
            32
            if ops
            and ops[0].type == ARM64_OP_REG
            and (ins.reg_name(ops[0].reg) or "").startswith("w")
            else 64
        )

        def arg(k):
            return (
                bv(ops[k].imm << ops[k].shift.value, w)
                if ops[k].type == ARM64_OP_IMM
                else bits(self.get(reg(k)))
            )

        if op in ("cmp", "ccmp", "cmn"):
            a0 = arg(0)
            a1 = arg(1)
            if op == "cmn":
                a1 = app("bvneg", a1)
            flags = {
                "eq": eq(a0, a1),
                "ne": app("distinct", a0, a1),
                "hs": le(a1, a0),
                "lo": lt(a0, a1),
                "hi": lt(a1, a0),
                "ls": le(a0, a1),
            }
            if op == "ccmp":
                guard = self.flags[ins.op_str.rsplit(", ", 1)[-1]]
                z = bool(ops[2].imm & 4)
                c = bool(ops[2].imm & 2)
                seed = {
                    "eq": z,
                    "ne": not z,
                    "hs": c,
                    "lo": not c,
                    "hi": c and not z,
                    "ls": (not c) or z,
                }
                flags = {
                    k: choice(guard, v, str(seed[k]).lower()) for k, v in flags.items()
                }
            self.flags = flags
        elif op in ("cinc", "cset", "csel"):
            flag = self.flags[ins.op_str.rsplit(", ", 1)[-1]]
            if op == "cinc":
                v = choice(flag, app("bvadd", arg(1), bv(1, w)), arg(1))
            elif op == "cset":
                v = choice(flag, bv(1, w), bv(0, w))
            else:
                v = choice(flag, arg(1), arg(2))
            self.put(reg(0), v)
        elif op == "bfi":
            require(w == 32 and len(ops) == 4, "BFI form")
            sh, sw = ops[2].imm, ops[3].imm
            mask = (1 << sw) - 1
            v = app(
                "bvor",
                app("bvand", arg(0), bv(~(mask << sh), w)),
                app("bvshl", app("bvand", arg(1), bv(mask, w)), bv(sh, w)),
            )
            self.put(reg(0), v)
        elif op == "orr" and ops[2].type == ARM64_OP_IMM:
            self.put(reg(0), app("bvor", arg(1), arg(2)))
        elif op == "lsr" and ops[2].type != ARM64_OP_IMM:
            self.put(reg(0), app("bvlshr", arg(1), app("bvand", arg(2), bv(w - 1, w))))
        elif op == "bl":
            target = ops[0].imm
            args = self.x[:3]
            if target == SEARCH:
                ptr, n, cp = args
                self.trusted_calls.append(
                    disj(
                        *(
                            join(eq(bits(ptr), bv(p)), eq(bits(n), bv(size)))
                            for _, p, size in CATEGORIES
                        )
                    )
                )
                answer = disj(
                    *(
                        join(eq(bits(ptr), bv(p)), category(name, narrow(cp, 32)))
                        for name, p, _ in CATEGORIES
                    )
                )
                v = choice(answer, bv(1), bv(0))
            elif target == AT:
                self.trusted_calls.append(same((args[0], "base"), (args[1], "len")))
                v = "third"
            else:
                raise ValueError(f"unknown piece subroutine {target:#x}")
            for i in (*range(19), 30):
                self.x[i] = f"ext_{pc:x}_{i}"
            self.x[0] = v
            self.flags = {}
        else:
            conditional = branch(ins)
            # Reuse one decoded instruction at a time. The chosen successor
            # and its predicate are those of the originating branch.
            dest = (
                ops[-1].imm
                if decision or op == "b"
                else None
                if op == "ret"
                else pc + 4
            )
            super().execute(dest, [pc] if conditional and decision else [])
            return
        self.pc += 4


def branch(ins):
    return ins.mnemonic.startswith("b.") or ins.mnemonic in (
        "tbz",
        "tbnz",
        "cbz",
        "cbnz",
    )


def leaves(initial, stops):
    queue = [initial]
    out = []
    while queue:
        t = queue.pop()
        while not t.visited or t.pc not in stops:
            require(t.pc not in t.visited, "unclosed piece cycle")
            ins = t.program[t.pc]
            if branch(ins):
                b = deepcopy(t, {id(t.program): t.program})
                b.op(True)
                queue.append(b)
            t.op(False)
        out.append(t)
    return out
