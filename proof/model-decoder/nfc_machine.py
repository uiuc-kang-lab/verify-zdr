"""AArch64 integer cut execution for the service's inlined NFC stages."""

from bpe_machine import Native
from capstone.arm64 import ARM64_OP_IMM
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import register, require
from prefill_machine import Stack, bits, plus, widen

NORM = 0xB3FAB0
RESULT, OUT, SCRATCH, INPUT = "result", "out", "scratch", "input"
SC, OC = "sc", "oc"


def either(*xs):
    return app("or", *xs) if xs else "false"


def same(xs):
    return join(*(eq(bits(a), bits(b)) for a, b in xs))


def negate(v):
    return app("not", v)


def loads(t, want):
    if len(t.loads) != len(want):
        return "false"
    return join(
        *(eq(a, b) if m == n else "false" for (a, m), (b, n) in zip(t.loads, want))
    )


def isbranch(ins):
    return ins.mnemonic.startswith("b.") or ins.mnemonic in (
        "cbz",
        "cbnz",
        "tbz",
        "tbnz",
    )


class NFC(Native):
    def __init__(self, p, pc):
        super().__init__(p, pc)
        self.frame_size = 144
        self.current_instruction = None

    def store(self, p, n, v):
        if isinstance(p, Stack):
            # The normal prologue alone creates the argument/save bank. In all
            # subsequent phases only the two local component words and the
            # live input pointer or written-count slot may change.
            initializing = self.current_instruction in {
                *range(0xB3FAB4, 0xB3FACC, 4),
                0xB3FAF4,
                0xB3FAF8,
            }
            require(
                initializing or 32 <= p.offset and p.offset + n // 8 <= 48,
                "persistent NFC frame clobbered",
            )
        return super().store(p, n, v)

    def step(self, taken=False):
        pc = self.pc
        self.current_instruction = pc
        ins = self.program[pc]
        op, o = ins.mnemonic, ins.operands
        reg = lambda k: register(ins, o[k])
        n = 32 if o and o[0].type != ARM64_OP_IMM and reg(0).startswith("w") else 64

        def arg(k):
            return bv(o[k].imm, n) if o[k].type == ARM64_OP_IMM else self.get(reg(k))

        if op in (
            "nop",
            "adr",
            "bfi",
            "bfxil",
            "ubfx",
            "lsr",
            "ror",
            "msub",
            "madd",
            "umull",
            "cset",
            "ccmp",
            "tst",
            "cbnz",
            "ldrsb",
        ):
            self.instructions.append(pc)
            self.pc = pc + 4
            if op == "nop":
                return
            if op == "cbnz":
                c = app("distinct", arg(0), bv(0, n))
                self.conditions.append(c if taken else negate(c))
                if taken:
                    self.pc = o[-1].imm
                return
            if op == "adr":
                self.put(reg(0), bv(o[1].imm))
                return
            if op == "ldrsb":
                m = o[1]
                require(
                    len(o) == 3
                    and ins.writeback
                    and not m.mem.index
                    and not m.mem.disp
                    and o[2].imm == 1,
                    "LDRSB post",
                )
                base = ins.reg_name(m.mem.base)
                p = self.get(base)
                self.put(reg(0), app("(_ sign_extend 24)", self.read(p, 8)))
                self.put(base, plus(p, 1))
                return
            if op == "tst":
                z = eq(app("bvand", arg(0), arg(1)), bv(0, n))
                self.flags = {
                    "eq": z,
                    "ne": negate(z),
                    "lo": "true",
                    "hs": "false",
                    "hi": "false",
                    "ls": "true",
                }
                return
            if op == "ccmp":
                old = self.flags[ins.op_str.rsplit(", ", 1)[1]]
                nzcv = o[2].imm
                z, c = bool(nzcv & 4), bool(nzcv & 2)
                cmp = {
                    "eq": ("=", z),
                    "ne": ("distinct", not z),
                    "lo": ("bvult", not c),
                    "ls": ("bvule", not c or z),
                    "hs": ("bvuge", c),
                    "hi": ("bvugt", c and not z),
                }
                self.flags = {
                    k: app("ite", old, app(f, arg(0), arg(1)), str(v).lower())
                    for k, (f, v) in cmp.items()
                }
                return
            if op == "cset":
                v = app(
                    "ite", self.flags[ins.op_str.rsplit(", ", 1)[1]], bv(1, n), bv(0, n)
                )
            elif op in ("bfi", "bfxil", "ubfx"):
                lo, count = o[2].imm, o[3].imm
                field = (1 << count) - 1
                source = arg(1)
                if op in ("ubfx", "bfxil"):
                    x = app("bvand", app("bvlshr", source, bv(lo, n)), bv(field, n))
                    at = 0
                else:
                    x = app("bvshl", app("bvand", source, bv(field, n)), bv(lo, n))
                    at = lo
                v = (
                    x
                    if op == "ubfx"
                    else app("bvor", app("bvand", arg(0), bv(~(field << at), n)), x)
                )
            elif op in ("lsr", "ror"):
                v = (
                    app("bvlshr", arg(1), arg(2))
                    if op == "lsr"
                    else app(f"(_ rotate_right {o[2].imm})", arg(1))
                )
            elif op == "umull":
                v = app("bvmul", widen(arg(1), 32), widen(arg(2), 32))
            else:
                prod = app("bvmul", arg(1), arg(2))
                v = app("bvadd" if op == "madd" else "bvsub", arg(3), prod)
            self.put(reg(0), v)
        else:
            stops = {pc + 4}
            if isbranch(ins) or op in ("b", "bl"):
                stops.add(o[-1].imm)
            if op == "ret":
                stops.add(None)
            super().walk(stops, [pc] if taken else [])

    def path(self, stop, taken=()):
        choose = set(taken)
        seen = set()
        while not seen or self.pc not in stop:
            pc = self.pc
            require(pc not in seen, f"NFC cycle {pc:#x}")
            seen.add(pc)
            self.step(pc in choose)
            choose.discard(pc)
        require(not choose, "unused path choices")
        return self

    def clone(self):
        # Trace.at resets the event lists when starting a new proof cut. In a
        # fork of the same cut both children retain the common prefix.
        from copy import deepcopy

        return deepcopy(self, {id(self.program): self.program})


def paths(t, stops, panic=()):
    """Enumerate both successors of every decoded conditional branch in a cut."""
    stops = set(stops)
    panic = set(panic)
    todo = [(t, frozenset())]
    while todo:
        q, seen = todo.pop()
        if seen and (q.pc in stops or q.pc in panic):
            yield q
            continue
        pc = q.pc
        require(pc not in seen, f"unclosed NFC loop at {pc:#x}")
        nxt = seen | {pc}
        if isbranch(q.program[pc]):
            b = q.clone()
            b.step(True)
            todo.append((b, nxt))
        q.step(False)
        todo.append((q, nxt))


def frame(p):
    t = NFC(p, NORM)
    t.sp = Stack(144)
    t.x[:6] = [INPUT, "n", SCRATCH, SC, OUT, OC]
    t.x[8] = RESULT
    return t.path({0xB3FB20})


def preserved(t):
    return same(
        [
            (t.sp, Stack(144)),
            (t.ret, "r30"),
            *((t.x[i], f"r{i}") for i in range(19, 31)),
        ]
    )
