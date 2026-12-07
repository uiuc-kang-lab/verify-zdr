"""Symbolic execution of the decoded AArch64 lifecycle controller at its call boundaries."""

import copy
from dataclasses import dataclass

from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_REG
from cvc5.pythonic import (
    And,
    BitVec,
    BitVecVal,
    Bool,
    BoolVal,
    Extract,
    If,
    LShR,
    Not,
    Or,
    SolverFor,
    ZeroExt,
    sat,
    simplify,
    unsat,
)


class Failure(ValueError):
    pass


def require(ok, message):
    if not ok:
        raise Failure(message)


def const(n, bits=64):
    return BitVecVal(n, bits)


def bits(value, n):
    if value.size() == n:
        return value
    return (
        ZeroExt(n - value.size(), value)
        if value.size() < n
        else Extract(n - 1, 0, value)
    )


def possible(condition):
    solver = SolverFor("QF_BV")
    solver.add(condition)
    result = solver.check()
    require(result in (sat, unsat), "solver returned unknown")
    return result == sat


@dataclass(frozen=True)
class Address:
    # Symbolic owners with disjoint, nonwrapping storage.
    region: str
    offset: int = 0

    def add(self, n):
        return Address(self.region, self.offset + n)


def scalar(value):
    if isinstance(value, Address):
        require(value.region == "image", "scalar operation on private address")
        return const(value.offset)
    return value


def same(a, b):
    if isinstance(a, Address) or isinstance(b, Address):
        return BoolVal(isinstance(a, Address) and isinstance(b, Address) and a == b)
    return bits(a, 64) == bits(b, 64)


class Inputs:
    def __init__(self):
        self.harden, self.probe, self.session = (
            Bool(s) for s in ("harden", "probe", "session")
        )
        (
            self.fd,
            self.parent,
            self.child,
            self.protect,
            self.ppid,
            self.wait,
            self.errno,
        ) = (
            BitVec(s, 32)
            for s in ("fd", "parent", "child", "protect", "ppid", "wait", "errno")
        )
        self.hook = BitVec("hook", 64)
        self.ok = lambda condition: If(condition, const(1), const(0))


CALLS = {
    0xB0C890: "harden",
    0xB13728: "probe",
    0xB13D20: "drop",
    0xB8FD40: "pid",
    0xB89C50: "fork",
    0xB89ED8: "wait",
    0xB86804: "errno",
    0xB97EE4: "sethook",
    0xB89FDC: "kill",
    0xB86CEC: "reboot",
    0xB6A86C: "park",
    0xB86CAC: "protect",
    0xB8FD4C: "ppid",
    0xB0CA58: "session",
}
FRAME = Address("stack", -64)
PLATFORM = Address("platform")
WAIT = 0xB0BF2C
PARK = (0xB0BF90, 0xB0BFF8)
REBOOT = (0xB0BF84, 0xB0BFEC)
HOOK = 0xBABEF8
HOOK_SLOT = Address("image", 0xBC1718)
GOT = Address("image", 0xBB0A28)


class State:
    def __init__(self, inputs, cut):
        self.u = inputs
        self.cut = cut
        self.reg = {f"x{i}": BitVec(f"in_x{i}", 64) for i in range(31)}
        self.reg["sp"] = Address("stack")
        self.initial = self.reg.copy()
        self.memory = {}
        self.path = BoolVal(True)
        self.checks = []
        self.trace = ()
        self.flags = None
        if cut == "entry":
            self.reg["x0"] = PLATFORM
            self.store(PLATFORM.add(8), 1, const(2, 8))
        else:
            self.reg["sp"] = FRAME
            if cut == "wait":
                self.reg.update(
                    x20=bits(inputs.child, 64),
                    x21=HOOK_SLOT,
                    x19=Address("image", HOOK),
                )
                self.path = inputs.child > 0

    def fork(self):
        other = copy.copy(self)
        other.reg = self.reg.copy()
        other.memory = self.memory.copy()
        other.checks = self.checks.copy()
        return other

    def check(self, condition, desc):
        self.checks.append((condition, desc))

    def get(self, r):
        r = {"fp": "x29", "lr": "x30"}.get(r, r)
        if r in ("wzr", "xzr"):
            return const(0, 32 if r == "wzr" else 64)
        if r.startswith("w"):
            return bits(scalar(self.reg["x" + r[1:]]), 32)
        return self.reg[r]

    def put(self, r, v):
        r = {"fp": "x29", "lr": "x30"}.get(r, r)
        if r.startswith("w"):
            self.reg["x" + r[1:]] = bits(bits(scalar(v), 32), 64)
        else:
            self.reg[r] = v

    def store(self, address, size, value):
        require(isinstance(address, Address), "unframed store")
        key = (address, size)
        for other, n in self.memory:
            if address.region == other.region and key != (other, n):
                require(
                    address.offset + size <= other.offset
                    or other.offset + n <= address.offset,
                    "unmodeled partial-overlap store",
                )
        self.memory[key] = (
            value if isinstance(value, Address) else bits(value, size * 8)
        )

    def load(self, address, size):
        if (address, size) == (GOT, 8):
            return HOOK_SLOT
        if (address, size) == (HOOK_SLOT, 8):
            return self.u.hook
        if (address, size) == (Address("errno"), 4):
            return self.u.errno
        require((address, size) in self.memory, f"undefined load {address}/{size}")
        return self.memory[address, size]

    def call(self, pc, target):
        require(target in CALLS, "unknown lifecycle call")
        op, u = CALLS[target], self.u
        if self.cut == "park":
            require(op == "park" and not self.trace, f"park permits another {op}")
        self.trace += (op,)
        arg = self.get

        def expect(reg, value):
            if isinstance(value, int):
                value = const(value)
            self.check(same(arg(reg), value), f"{op} argument {reg}")

        if op in ("harden", "session"):
            expect("x0", PLATFORM)
        if op in ("fork", "session", "ppid"):
            self.check(same(self.load(PLATFORM, 4), u.parent), f"{op} original parent")
        if op == "session":
            self.check(same(self.load(PLATFORM.add(4), 4), u.fd), "worker inherited fd")
            self.check(
                same(self.load(PLATFORM.add(8), 1), const(0)), "worker inherited NSM"
            )
        if op == "drop":
            # Main initialized None. Only the nonworker's post-fork drop is feasible.
            if isinstance(arg("x0"), Address) and arg("x0") == FRAME.add(8):
                self.check(
                    same(self.load(FRAME.add(8), 4), u.fd),
                    "parent dropped inherited fd",
                )
                self.check(
                    same(self.load(FRAME.add(12), 1), const(0)), "dropped NSM present"
                )
                self.check(
                    same(self.load(PLATFORM.add(8), 1), const(2)),
                    "supervisor NSM taken",
                )
            else:
                self.check(BoolVal(False), "unexpected drop before fork")
        if op == "protect":
            for i, value in enumerate((1, 9, 0, 0, 0)):
                expect(f"x{i}", value)
        if op in ("wait", "kill"):
            expect("w0", u.child)
            expect("x1", 0 if op == "wait" else 9)
            if op == "wait":
                expect("x2", 0)
        if op == "reboot":
            expect("w0", 0x4321FEDC)
        if op == "sethook":
            expect("x0", Address("image", HOOK))

        # All caller-saved GPRs and flags become arbitrary. Private slots and
        # callee-saved registers survive a normal return according to the ABI.
        for i in range(19):
            self.reg[f"x{i}"] = BitVec(f"call_{pc:x}_x{i}", 64)
        self.reg["x30"] = const(pc + 4)
        self.flags = None
        returns = {
            "harden": u.ok(u.harden),
            "probe": If(u.probe, bits(u.fd, 64), const(0x200000013)),
            "pid": bits(u.parent, 64),
            "fork": bits(u.child, 64),
            "wait": bits(u.wait, 64),
            "errno": Address("errno"),
            "protect": bits(u.protect, 64),
            "ppid": bits(u.ppid, 64),
            "session": u.ok(u.session),
        }
        if op in returns:
            self.reg["x0"] = returns[op]


def step(state, ins):
    op, args, pc = ins.mnemonic, ins.operands, ins.address
    reg = lambda i: ins.reg_name(args[i].reg)

    def value(i):
        if args[i].type == ARM64_OP_REG:
            return state.get(reg(i))
        require(args[i].type == ARM64_OP_IMM, "unmodeled operand")
        return const(args[i].imm << args[i].shift.value)

    def address(i):
        m = args[i].mem
        require(not m.index and not ins.writeback, "unmodeled indexed address")
        return state.get(ins.reg_name(m.base)).add(m.disp)

    if op == "bl":
        state.call(pc, args[0].imm)
    elif op == "b":
        return [(args[0].imm, state)]
    elif op == "ret":
        for r in ("sp", *(f"x{i}" for i in range(19, 31))):
            state.check(same(state.get(r), state.initial[r]), f"return restores {r}")
        return [("ret", state)]
    elif op == "mov":
        state.put(reg(0), value(1))
    elif op in ("add", "sub"):
        n = args[2].imm * (1 if op == "add" else -1)
        state.put(reg(0), state.get(reg(1)).add(n))
    elif op in ("adr", "adrp"):
        state.put(reg(0), Address("image", args[1].imm))
    elif op == "movk":
        shift = args[1].shift.value
        old = state.get(reg(0))
        result = (old & const(~(0xFFFF << shift), old.size())) | const(
            args[1].imm << shift, old.size()
        )
        state.put(reg(0), result)
    elif op in ("ldrb", "ldr", "strb", "str", "stp", "ldp"):
        pair = op in ("stp", "ldp")
        address0 = address(2 if pair else 1)
        size = 1 if op.endswith("b") else 4 if reg(0).startswith("w") else 8
        for i in range(2 if pair else 1):
            loc = address0.add(i * size)
            if op.startswith("st"):
                state.store(loc, size, state.get(reg(i)))
            else:
                state.put(reg(i), state.load(loc, size))
    elif op in ("lsr", "ubfx"):
        old = state.get(reg(1))
        start = args[2].imm
        res = (
            LShR(old, start)
            if op == "lsr"
            else bits(Extract(start + args[3].imm - 1, start, old), 64)
        )
        state.put(reg(0), res)
    elif op == "eor":
        left = value(1)
        state.put(reg(0), left ^ bits(value(2), left.size()))
    elif op == "cmp":
        left = scalar(value(0))
        right = bits(scalar(value(1)), left.size())
        state.flags = (left == right, left < right)
    elif op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz"):
        if op.startswith("b."):
            require(state.flags is not None, "branch after clobbered flags")
            eq, lt = state.flags
            cond = {"b.eq": eq, "b.ne": Not(eq), "b.lt": lt}[op]
        elif op in ("cbz", "cbnz"):
            cond = value(0) == 0 if op == "cbz" else value(0) != 0
        else:
            bit = Extract(args[1].imm, args[1].imm, value(0))
            cond = bit == (0 if op == "tbz" else 1)
        out = []
        for address1, pred in ((args[-1].imm, cond), (pc + 4, Not(cond))):
            child = state.fork()
            child.path = simplify(And(state.path, pred))
            if possible(child.path):
                out.append((address1, child))
        return out
    elif op != "nop":
        raise Failure(f"unsupported controller instruction {op} at {pc:#x}")
    return [(pc + 4, state)]


def verify(ins):
    u = Inputs()
    before = ("harden", "probe", "pid", "fork")
    parent = before + ("drop",)
    child = before + ("protect",)
    valid_child = And(u.harden, u.probe, u.child == 0)
    ready = And(valid_child, u.protect == 0, u.ppid == u.parent)
    entry = {
        (("harden",), "ret"): (Not(u.harden), const(1)),
        (before[:2], "ret"): (And(u.harden, Not(u.probe)), const(1)),
        (parent, REBOOT[1]): (And(u.harden, u.probe, u.child < 0), None),
        (parent, WAIT): (And(u.harden, u.probe, u.child > 0), None),
        (child, "ret"): (And(valid_child, u.protect != 0), const(1)),
        (child + ("ppid",), "ret"): (
            And(valid_child, u.protect == 0, u.ppid != u.parent),
            const(1),
        ),
        (child + ("ppid", "session"), "ret"): (ready, u.ok(Not(u.session))),
    }
    matched = u.wait == u.child
    interrupted = And(u.wait < 0, u.errno == 4)
    wait = {
        (("wait",), REBOOT[0]): (matched, None),
        (("wait",), WAIT): (interrupted, None),
        (("wait", "kill"), REBOOT[0]): (And(Not(matched), Not(interrupted)), None),
    }
    cuts = [("entry", min(ins), entry), ("wait", WAIT, wait)]
    for reboot, park in zip(REBOOT, PARK):
        cuts.extend(
            [
                ("reboot", reboot, {(("reboot",), park): (BoolVal(True), None)}),
                ("park", park, {(("park",), park): (BoolVal(True), None)}),
            ]
        )
    boundaries = {*REBOOT, *PARK, WAIT, "ret"}
    receipt = []
    for name, start, expected in cuts:
        initial = State(u, name)
        pending = [(start, initial, frozenset())]
        paths = {key: [] for key in expected}
        while pending:
            pc, st, seen = pending.pop()
            require(
                pc in ins and pc not in seen, "unaccounted loop or control-flow escape"
            )
            for dest, end in step(st, ins[pc]):
                if dest not in boundaries:
                    pending.append((dest, end, seen | {pc}))
                    continue
                trace = tuple(op for op in end.trace if op not in ("errno", "sethook"))
                key = (trace, dest)
                require(key in expected, f"unexpected {name} trace {key}")
                paths[key].append(end.path)
                if dest == WAIT:
                    for reg, value in (
                        ("x20", bits(u.child, 64)),
                        ("x19", Address("image", HOOK)),
                        ("x21", HOOK_SLOT),
                        ("sp", FRAME),
                    ):
                        end.check(same(end.get(reg), value), f"EINTR invariant {reg}")
                result = expected[key][1]
                if result is not None:
                    end.check(same(end.get("w0"), result), "worker/early status")
                for condition, why in end.checks:
                    require(not possible(And(end.path, Not(condition))), why)
        for key, (condition, _) in expected.items():
            require(paths[key], f"missing {name} trace {key}")
            actual = Or(*paths[key])
            require(
                not possible(And(initial.path, actual != condition)),
                f"{name} guard {key}",
            )
        receipt.append(
            {
                "cut": hex(start),
                "outcomes": len(expected),
                "feasible_paths": sum(map(len, paths.values())),
            }
        )
    return receipt
