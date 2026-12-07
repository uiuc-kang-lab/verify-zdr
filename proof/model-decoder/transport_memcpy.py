"""Prove source-byte identity and bounds through the linked musl memcpy for service-sized slices."""

from dataclasses import dataclass

from capstone.arm64 import ARM64_OP_IMM
from kv_lifetime_machine import register, require

COPY = 0xB8D220
LOOP = 0xB8D350
TAIL = 0xB8D378


def term(op, *values):
    return f"({op} {' '.join(map(str, values))})"


def land(*values):
    return term("and", *values) if values else "true"


def lor(*values):
    return term("or", *values) if values else "false"


def eq(a, b):
    return term("=", a, b)


def add(a, b):
    return term("+", a, b)


def sub(a, b):
    return term("-", a, b)


@dataclass(frozen=True)
class Pointer:
    region: str
    offset: str


@dataclass(frozen=True)
class Loaded:
    source_offset: str
    size: int


def shift(a, b, op=add):
    if isinstance(a, Pointer):
        return Pointer(a.region, op(a.offset, b))
    return op(a, b)


class Copy:
    def __init__(self, pc):
        self.pc = pc
        self.x = [f"x{i}" for i in range(31)]
        self.x[:3] = [Pointer("dst", "0"), Pointer("src", "0"), "n"]
        self.reads, self.writes, self.conditions = [], [], []
        self.flags = {}

    @staticmethod
    def index(ins, operand):
        r = register(ins, operand)
        require(r.startswith(("w", "x")) and r[1:].isdigit(), "unknown memcpy register")
        return int(r[1:])

    def argument(self, ins, operand):
        return (
            str(operand.imm)
            if operand.type == ARM64_OP_IMM
            else self.x[self.index(ins, operand)]
        )

    def run(self, program, stops, decisions=()):
        used = set()
        visited = set()
        while self.pc not in stops or not visited:
            require(self.pc not in visited, "uncut memcpy loop")
            visited.add(self.pc)
            ins = program[self.pc]
            self.pc += 4
            op, ops = ins.mnemonic, ins.operands

            if op in ("cmp", "subs"):
                i = int(op == "subs")
                a, b = self.argument(ins, ops[i]), self.argument(ins, ops[i + 1])
                self.flags = {
                    "hi": term(">", a, b),
                    "ls": term("<=", a, b),
                    "lo": term("<", a, b),
                }
                if i:
                    self.x[self.index(ins, ops[0])] = sub(a, b)
            elif op.startswith("b.") or op in ("tbz", "cbz"):
                if op == "tbz":
                    bit = ops[1].imm
                    condition = eq(
                        term("mod", term("div", self.argument(ins, ops[0]), 2**bit), 2),
                        0,
                    )
                elif op == "cbz":
                    condition = eq(self.argument(ins, ops[0]), 0)
                else:
                    condition = self.flags[op[2:]]
                if ins.address in decisions:
                    used.add(ins.address)
                    self.pc = ops[-1].imm
                    self.conditions.append(condition)
                else:
                    self.conditions.append(term("not", condition))
            elif op in ("add", "sub", "lsr", "and"):
                a, b = self.argument(ins, ops[1]), self.argument(ins, ops[2])
                if op == "and":
                    require(
                        a == Pointer("dst", "0")
                        and (int(b) & (2**64 - 1)) in (15, 2**64 - 16),
                        "unexpected align mask",
                    )
                    value = "r" if int(b) == 15 else Pointer("dst", sub(0, "r"))
                elif op == "lsr":
                    value = term("div", a, 2 ** int(b))
                else:
                    value = shift(a, b, add if op == "add" else sub)
                self.x[self.index(ins, ops[0])] = value
            elif op.startswith(("ld", "st")):
                count = 2 if op in ("ldp", "stp") else 1
                m = ops[count].mem
                base = int(ins.reg_name(m.base)[1:])
                rel = (
                    str(m.disp)
                    if not m.index
                    else add(m.disp, self.x[int(ins.reg_name(m.index)[1:])])
                )
                ptr = shift(self.x[base], rel)
                require(isinstance(ptr, Pointer), "nonpointer in memcpy")
                for j in range(count):
                    width = (
                        1
                        if op.endswith("b")
                        else 4
                        if register(ins, ops[j])[0] == "w"
                        else 8
                    )
                    o = add(ptr.offset, j * width)
                    if op.startswith("ld"):
                        require(ptr.region == "src", "read outside source")
                        self.reads.append((o, width))
                        self.x[self.index(ins, ops[j])] = Loaded(o, width)
                    else:
                        v = self.x[self.index(ins, ops[j])]
                        require(
                            ptr.region == "dst"
                            and isinstance(v, Loaded)
                            and v.size == width,
                            "invalid stored data",
                        )
                        self.writes.append((o, width, v.source_offset))
                if ins.writeback:
                    self.x[base] = ptr
            elif op == "ret":
                self.pc = self.x[30]
            else:
                raise ValueError(f"unknown memcpy instruction {ins.address:#x} {op}")
        require(used == set(decisions), "unused memcpy branch choice")
        return self


def inside(o, w):
    return land(term("<=", 0, o), term("<=", add(o, w), "n"))


def member(index, o, w):
    return land(term("<=", o, index), term("<", index, add(o, w)))


def pending(t, b):
    facts = []
    for j in range(8):
        v = t.x[6 + j]
        require(isinstance(v, Loaded) and v.size == 8, "missing pending data word")
        facts.append(eq(v.source_offset, add(b, 16 + 8 * j)))
    return land(*facts)


def checked_copy(program):
    domain = land(
        term("<=", 0, "n"),
        term("<=", "n", 65535),
        term("<=", 0, "r"),
        term("<", "r", 16),
    )
    probes = {}

    def record(label, t, context, guard, lower, upper, **facts):
        route = land(*t.conditions)
        phase = land(domain, context)
        probes[label + ".reachable"] = land(phase, route)
        probes[label + ".route"] = land(phase, term("distinct", route, guard))
        writes = [(o, w) for o, w, _ in t.writes]
        correct = land(*(eq(o, src) for o, _, src in t.writes))
        footprint = land(*(inside(o, w) for o, w in [*t.reads, *writes]))
        covered = term(
            "=>",
            land(term("<=", lower, "i"), term("<", "i", upper)),
            lor(*(member("i", o, w) for o, w in writes)),
        )
        for name, p in dict(
            contents=correct, bounds=footprint, covered=covered, **facts
        ).items():
            probes[label + "." + name] = land(phase, route, term("not", p))

    def frame(t):
        return str(
            t.x[0] == Pointer("dst", "0")
            and t.x[19:] == [f"x{i}" for i in range(19, 31)]
        ).lower()

    for lo, hi, path in [
        (0, 0, [0xB8D23C, 0xB8D254, 0xB8D270, 0xB8D288]),
        (1, 3, [0xB8D23C, 0xB8D254, 0xB8D270]),
        (4, 7, [0xB8D23C, 0xB8D254]),
        (8, 15, [0xB8D23C]),
        (16, 32, []),
        (33, 64, [0xB8D234]),
        (65, 96, [0xB8D234, 0xB8D2C4, 0xB8D2EC]),
        (97, 128, [0xB8D234, 0xB8D2C4]),
    ]:
        t = Copy(COPY).run(program, {"x30"}, path)
        record(
            "small_" + str(lo),
            t,
            "true",
            land(term("<=", lo, "n"), term("<=", "n", hi)),
            0,
            "n",
            abi=frame(t),
        )

    def registers(t, b):
        required = [
            (1, "src", add(b, 64)),
            (3, "dst", b),
            (4, "src", "n"),
            (5, "dst", "n"),
        ]
        facts = []
        for i, region, offset in required:
            p = t.x[i]
            facts.append(
                eq(p.offset, offset)
                if isinstance(p, Pointer) and p.region == region
                else "false"
            )
        return land(*facts, eq(t.x[2], sub(sub("n", 144), b)), pending(t, b), frame(t))

    for loop in (False, True):
        b = sub(0, "r")
        path = [0xB8D22C] + ([] if loop else [0xB8D34C])
        t = Copy(COPY).run(program, {LOOP, TAIL}, path)
        remaining = sub(sub("n", 144), b)
        guard = land(term(">", "n", 128), term(">" if loop else "<=", remaining, 0))
        require(t.pc == (LOOP if loop else TAIL), "wrong first copy cut")
        record(
            "start_" + ("loop" if loop else "tail"),
            t,
            "true",
            guard,
            0,
            add(b, 16),
            invariant=registers(t, b),
            tail_geometry=term("<=", add(b, 80), "n"),
        )

    def middle(pc):
        t = Copy(pc)
        t.x[1] = Pointer("src", add("b", 64))
        t.x[2] = sub(sub("n", 144), "b")
        t.x[3] = Pointer("dst", "b")
        t.x[4] = Pointer("src", "n")
        t.x[5] = Pointer("dst", "n")
        for j in range(8):
            t.x[6 + j] = Loaded(add("b", 16 + 8 * j), 8)
        return t

    active = land(term("<=", -15, "b"), term(">", "n", add("b", 144)))
    for back in (False, True):
        t = middle(LOOP).run(program, {TAIL, LOOP}, [0xB8D374] if back else [])
        nextb = add("b", 64)
        require(t.pc == (LOOP if back else TAIL), "wrong memcpy back edge")
        record(
            "step_" + ("repeat" if back else "exit"),
            t,
            active,
            term(">" if back else "<=", "n", add(nextb, 144)),
            add("b", 16),
            add(nextb, 16),
            invariant=registers(t, nextb),
            progress=land(
                term("<", t.x[2], sub(sub("n", 144), "b")),
                term("<=", add(nextb, 80), "n"),
            ),
        )
    tail = middle(TAIL).run(program, {"x30"})
    remaining = land(
        term("<=", -15, "b"),
        term("<=", add("b", 80), "n"),
        term("<=", "n", add("b", 144)),
    )
    record("tail", tail, remaining, "true", add("b", 16), "n", abi=frame(tail))
    return probes
