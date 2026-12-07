"""Execute the linked layer-zero head caller over symbolic binary32 words."""

import struct
from collections import Counter

from check_large_zero import solve
from check_norm_call import WEIGHTS, declared
from matvec_caller import ENTRY, after_return
from norm_body import MASK, Machine, Terms
from norm_call_path import EMBED, NORM, STEP, Address, Trace, equal, signed, term

BEGIN, END = 0xB3E484, 0xB3EF44
ROPE = 0x5F0AF0
QUERY, KEY, VALUE, HEAD = 8296, 16488, 20584, 128
Q_WEIGHT, K_WEIGHT = WEIGHTS + 2 * 6292480, WEIGHTS + 2 * 6292608
LINKS = [0xB3E524] * 16 + [
    0xB3E68C,
    0xB3E7B8,
    0xB3E8D8,
    0xB3E9F8,
    0xB3EB18,
    0xB3EC38,
    0xB3ED58,
    0xB3EE78,
]


def position_facts(code, solver):
    """Replace symbolic prefix quantities only after proving their values."""
    s = Trace()
    s.execute(code, [True, False, False, False, True, False], {EMBED})
    s.embedding_return()
    s.execute(code, [False, True, False], {NORM})
    for previous in (NORM, ENTRY, ENTRY):
        after_return(s, previous)
        s.execute(code, [], {ENTRY})
    after_return(s, ENTRY)
    if s.pc != BEGIN:
        raise ValueError("projection return changed")
    # A row pointer denotes the table base + pos*512. The index denotes pos*128.
    idx = "(bvshl pos (_ bv7 64))"
    row = f"(bvadd {term(ROPE)} (bvshl pos (_ bv9 64)))"
    replacements = [(s.regs, 21, idx, Address("index")), (s.regs, 28, 262144, 262144)]
    for off, expected, replacement in [
        (104, 262144, 262144),
        (176, 60, 60),
        (184, -60, MASK - 59),
        (192, 60, 60),
        (200, row, Address("rope")),
        (208, f"(bvadd {row} {term(4)})", Address("rope", 4)),
    ]:
        replacements.append((s.slots, Address("stack", off), expected, replacement))
    props = [equal(b[k], v if not isinstance(v, int) else v & MASK) for b, k, v, _ in replacements]
    # Also justify every subsequent use of the symbolic index by interval.
    props.extend(
        [
            f"(bvult {idx} {term(262144)})",
            f"(=> (bvule x0 {term(126)}) (= (bvlshr (bvadd {idx} x0) {term(18)}) {term(0)}))",
            f"(bvule (bvadd {row} {term(512)}) {term(ROPE + 2048 * 512)})",
        ]
    )
    setup = declared() + f"(assert (bvult pos {term(2048)}))(check-sat)"
    ans = solve(
        solver,
        setup + "".join(f"(push)(assert (not {p}))(check-sat)(pop)" for p in props),
    )
    names = [
        "index",
        "upper_limit",
        "saved_limit",
        "vector_lanes",
        "negative_rank",
        "scalar_start",
        "row_address",
        "cosine_address",
        "index_bound",
        "scalar_bound",
        "row_end",
    ]
    if len(ans) != len(props) + 1 or ans[0] != "sat":
        raise ValueError("infeasible or incomplete position check")
    return s, replacements, dict(zip(names, ans[1:], strict=True))


def prefix(code, solver):
    s, replacements, ans = position_facts(code, solver)
    if set(ans.values()) != {"unsat"}:
        raise ValueError(f"unproved position or prefix substitution: {ans}")
    for b, k, _, replacement in replacements:
        b[k] = replacement
    return s, ans


def add(a, b):
    if isinstance(b, int) and isinstance(a, Address):
        return a.plus(signed(b & MASK, 64))
    if isinstance(a, int) and isinstance(b, int):
        return (a + b) & MASK
    raise ValueError(f"unsupported address addition {a!r} + {b!r}")


class Canonical(Terms):
    """Congruence of canonical FP results using the discharged FP laws."""

    def make(self, op, *args):
        if op in ("add", "mul"):
            args = sorted(args)
        return super().make(op, *args)


def substitute(graph, outputs, t, xs, weight):
    result = []
    for op, *args in graph.nodes:
        if op == "input":
            v = xs[args[0]]
        elif op == "byte":
            v = t.make("model_byte", weight + args[0])
        elif op == "bits":
            v = t.make("bits", *args)
        elif op == "lsl":
            v = t.make(op, result[args[0]], args[1])
        else:
            v = t.make(op, *(result[a] for a in args))
        result.append(v)
    return [result[n] for n in outputs]


class Heads:
    def __init__(self, scalar, step, norm):
        self.code, self.pc = step, scalar.pc
        self.x, self.sp = scalar.regs, scalar.sp
        self.v = [[None] * 4 for _ in range(32)]
        self.slots = {(a, 8): v for a, v in scalar.slots.items()}
        self.words = {}
        self.t = Canonical()
        self.writes, self.calls, self.loads, self.instructions = (
            Counter(),
            [],
            Counter(),
            0,
        )
        self.c = self.z = None
        self.template = Terms()
        verified = Machine(norm, self.template, HEAD, LINKS[0])
        verified.execute()
        self.norm_outputs = [verified.output[i] for i in range(HEAD)]
        for i in range((VALUE - QUERY) // 4 + 1024):
            a = Address("obj", QUERY + 4 * i)
            self.words[a] = self.t.make("projection", a.offset)

    def load_word(self, a):
        if a.region == "rope" and 0 <= a.offset < 512 and a.offset % 4 == 0:
            self.loads[a.offset] += 1
            return self.t.make("table_word", a.offset // 4)
        if a not in self.words:
            raise ValueError(f"uninitialized float read {a} at {self.pc:#x}")
        return self.words[a]

    def store_word(self, a, v):
        if (
            a.offset % 4
            or not (
                a.region == "obj"
                and QUERY <= a.offset < VALUE
                or a.region == "stack"
                and 272 <= a.offset < 784
            )
            or v is None
        ):
            raise ValueError(f"bad FP store {a} at {self.pc:#x}")
        self.words[a] = v
        if a.region == "obj":
            self.writes[a.offset] += 1

    def access_gpr(self, a, size, reg, load):
        if a.region != "stack" or a.offset % size or not 0 <= a.offset <= 272 - size:
            raise ValueError(f"outside live GPR frame {a}/{size}")
        if load:
            self.x[reg] = self.slots[a, size]
        else:
            # Clear any overlapping stale slot, including a previously saved X
            # word partially overwritten by a W store.
            for n in (4, 8):
                for k in range((a.offset // n) * n, a.offset + size, n):
                    self.slots.pop((Address("stack", k), n), None)
            v = 0 if reg == 31 else self.x[reg]
            self.slots[a, size] = v if size == 8 else v & 0xFFFFFFFF

    def vector_access(self, addr, reg, lanes, load):
        if load:
            self.v[reg] = [self.load_word(addr.plus(4 * i)) for i in range(lanes)] + [None] * (
                4 - lanes
            )
        else:
            for i in range(lanes):
                self.store_word(addr.plus(4 * i), self.v[reg][i])

    def norm_call(self, pc):
        index = len(self.calls)
        if index >= len(LINKS):
            raise ValueError("too many head norms")
        base = QUERY + 512 * index
        weight = Q_WEIGHT if index < 16 else K_WEIGHT
        desc = Address("stack", 248)
        if (
            self.x[:5] != [Address("obj", base), HEAD, desc, Address("stack", 272), HEAD]
            or self.x[30] != LINKS[index]
        ):
            raise ValueError(f"head {index} norm ABI")
        if [self.slots[desc.plus(j), 8] for j in (0, 8, 16)] != [
            2,
            Address("model", weight),
            256,
        ]:
            raise ValueError(f"head {index} norm weights")
        xs = [self.load_word(self.x[0].plus(4 * i)) for i in range(HEAD)]
        if xs != [self.t.make("projection", base + 4 * i) for i in range(HEAD)]:
            raise ValueError(f"head {index} input overwritten")
        ys = substitute(self.template, self.norm_outputs, self.t, xs, weight)
        for i, y in enumerate(ys):
            self.store_word(self.x[3].plus(4 * i), y)
        # Checked stack frame [SP-64,SP) is disjoint from every live caller
        # slot. The real norm restores X19..X30 and SP. Other state is fresh.
        self.calls.append(pc)
        self.x[:19] = [None] * 19
        self.v = [[None] * 4 for _ in range(32)]
        self.c = self.z = None

    def flags(self, a, b, subtract):
        if isinstance(a, Address) or isinstance(b, Address):
            pair = (a, b)
            if not subtract or pair not in (
                (Address("index"), 262144),
                (262144, Address("index")),
            ):
                raise ValueError(f"unsupported symbolic comparison {pair}")
            self.z, self.c = False, a == 262144
        else:
            result = a - b if subtract else a + b
            self.z = result & MASK == 0
            self.c = a >= b if subtract else result > MASK

    def run(self):
        while self.pc != END:
            pc = self.pc
            if not BEGIN <= pc < END or self.instructions > 20000:
                raise ValueError(f"invalid caller PC {pc:#x}")
            (op,) = struct.unpack_from("<I", self.code, pc - STEP)
            d, n, m = op & 31, (op >> 5) & 31, (op >> 16) & 31
            base = self.sp if n == 31 else self.x[n]
            nxt = pc + 4
            self.instructions += 1
            if op & 0xFF800000 in (0x52800000, 0x72800000):
                shift = 16 * ((op >> 21) & 1)
                imm = ((op >> 5) & 65535) << shift
                self.x[d] = (
                    imm if op >> 24 == 0x52 else (self.x[d] & ~(65535 << shift) | imm) & 0xFFFFFFFF
                )
            elif op & 0xFFE0FFE0 == 0xAA0003E0:
                self.x[d] = 0 if m == 31 else self.x[m]
            elif op & 0xFF200000 in (0x8B000000, 0xEB000000):
                shift = (op >> 10) & 63
                b = self.x[m] if shift == 0 else (self.x[m] << shift) & MASK
                if op >> 24 == 0xEB:
                    if d != 31:
                        raise ValueError("unexpected SUBS register")
                    self.flags(self.x[n], b, True)
                else:
                    self.x[d] = add(self.x[n], b)
            elif op & 0x9F000000 == 0x91000000:
                imm = ((op >> 10) & 4095) << (12 if op & (1 << 22) else 0)
                subtract = bool(op & (1 << 30))
                if op & (1 << 29):
                    self.flags(base, imm, subtract)
                if d != 31:
                    self.x[d] = add(base, -imm if subtract else imm)
            elif op & 0xFFC00000 == 0xD3400000:
                r, end = (op >> 16) & 63, (op >> 10) & 63
                if (
                    end == 63
                    and isinstance(base, Address)
                    and base.region == "index"
                    and 0 <= base.offset <= 126
                    and r == 18
                ):
                    self.x[d] = 0  # prefix() proves this for every such offset
                elif r == end + 1:
                    self.x[d] = (base << (64 - r)) & MASK
                else:
                    raise ValueError("unsupported shift")
            elif op & 0xFFC00000 in (0xF9400000, 0xF9000000, 0xB9000000):
                size = 4 if op >> 24 == 0xB9 else 8
                self.access_gpr(
                    add(base, size * ((op >> 10) & 4095)), size, d, bool(op & (1 << 22))
                )
            elif op & 0xFF800000 in (0xA9000000, 0xAD000000, 0x2D000000):
                size = {0xA9: 8, 0xAD: 16, 0x2D: 4}[op >> 24]
                addr = add(base, size * signed((op >> 15) & 127, 7))
                for j, reg in enumerate((d, (op >> 10) & 31)):
                    if size == 8:
                        self.access_gpr(addr.plus(j * size), size, reg, bool(op & (1 << 22)))
                    else:
                        self.vector_access(
                            addr.plus(j * size), reg, size // 4, bool(op & (1 << 22))
                        )
            elif op & ~31 == 0x6F00E400:
                self.v[d] = [self.t.make("bits", 0)] * 4
            elif op & 0xFFFFFC00 == 0x4CDF8800:  # LD2 .4S, post-index #32
                values = [self.load_word(base.plus(4 * i)) for i in range(8)]
                self.v[d], self.v[(d + 1) % 32] = values[::2], values[1::2]
                self.x[n] = add(base, 32)
            elif op & 0xFFA00C00 in (0x3C800000, 0x3C800400, 0xBC000000, 0xBC000400):
                delta = signed((op >> 12) & 511, 9)
                post = bool(op & 0x400)
                self.vector_access(
                    base if post else add(base, delta),
                    d,
                    4 if op >> 24 == 0x3C else 1,
                    bool(op & (1 << 22)),
                )
                if post:
                    self.x[n] = add(base, delta)
            elif op & 0xFFC00000 == 0xBD000000:
                self.vector_access(add(base, 4 * ((op >> 10) & 4095)), d, 1, False)
            elif op & 0xFFE0FC00 in (
                0x6E20DC00,
                0x4EA0D400,
                0x4E20D400,
                0x1E200800,
                0x1E203800,
                0x1E202800,
            ):
                kind = {
                    0x6E20DC00: "mul",
                    0x4EA0D400: "sub",
                    0x4E20D400: "add",
                    0x1E200800: "mul",
                    0x1E203800: "sub",
                    0x1E202800: "add",
                }[op & 0xFFE0FC00]
                lanes = 1 if op >> 24 == 0x1E else 4
                values = [(self.v[n][i], self.v[m][i]) for i in range(lanes)]
                if any(None in v for v in values):
                    raise ValueError("undefined operand")
                self.v[d] = [self.t.make(kind, *v) for v in values] + [None] * (4 - lanes)
            elif op & 0xFF000010 == 0x54000000:
                if self.z is None or self.c is None:
                    raise ValueError("uninitialized flags")
                if {1: not self.z, 3: not self.c}[op & 15]:
                    nxt = pc + 4 * signed((op >> 5) & 0x7FFFF, 19)
            elif op & 0xFF000000 == 0xB5000000:
                if not isinstance(self.x[d], int):
                    raise ValueError("unresolved bounds branch")
                if self.x[d] != 0:
                    nxt = pc + 4 * signed((op >> 5) & 0x7FFFF, 19)
            elif op >> 26 in (5, 37):
                target = pc + 4 * signed(op & 0x3FFFFFF, 26)
                if op >> 26 == 37 and target == NORM:
                    self.x[30] = nxt
                    self.norm_call(pc)
                else:
                    nxt = target
            else:
                raise ValueError(f"unrecognized {op:08x} at {pc:#x}")
            self.pc = nxt
        return self
