"""Execute the cleared candidate's BF16 caller from public entry to the original LR."""

from collections import Counter
from dataclasses import dataclass

# This import installs the paths for the pinned decoder proof modules.
from check_writes import expect, local, require

# isort: split
from check_weight_binding import physical_fields
from kv_lifetime_machine import MASK, VOCAB, WEIGHTS, Machine, Opaque, register
from transition import Address as A

LAYERS, RECORD = 28, 2048
PER_TOKEN = LAYERS * RECORD
MODEL_HEADER, LAYER_BYTES = 311164928, 31461888


@dataclass(frozen=True)
class Linear:
    """An integer affine in position, capacity and token on the legal entry domain."""

    bias: int = 0
    pos: int = 0
    cap: int = 0
    token: int = 0

    def __add__(self, other):
        if isinstance(other, int):
            other = Linear(other)
        return Linear(
            self.bias + other.bias,
            self.pos + other.pos,
            self.cap + other.cap,
            self.token + other.token,
        )

    __radd__ = __add__

    def __mul__(self, k):
        return Linear(self.bias * k, self.pos * k, self.cap * k, self.token * k)

    def __and__(self, mask):
        require(
            mask in (MASK, 0xFFFFFFFF) and included(self, 0, mask),
            "affine value truncated or wrapped",
        )
        return self


def extrema(v):
    if isinstance(v, int):
        return v, v
    # The integer (position,capacity) domain 0 <= p < c <= 2048 has
    # exactly this triangle as its convex hull. Token is independent.
    vals = [
        v.bias + p * v.pos + c * v.cap + t * v.token
        for p, c in ((0, 1), (0, 2048), (2047, 2048))
        for t in (0, VOCAB - 1)
    ]
    return min(vals), max(vals)


def included(v, lower, upper):
    a, b = extrema(v)
    return lower <= a <= b <= upper


POS, CAP, TOKEN = Linear(pos=1), Linear(cap=1), Linear(token=1)


class Caller(Machine):
    def value(self, name):
        return super().value({"fp": "x29", "lr": "x30"}.get(name, name))

    def put(self, name, value):
        if name.startswith("w") and isinstance(value, Linear):
            require(included(value, 0, 0xFFFFFFFF), "narrowed affine register")
        super().put(name, value)

    def write(self, p, size, value):
        require(
            p.region == "stack"
            or (p.region == "decoder" and size == 8 and p.offset in (40, 48, 80)),
            "unexpected non-frame write outside checked SIMD windows",
        )
        super().write(p, size, value)

    def condition(self, cond):
        a, b = self.flags
        if isinstance(a, int) and isinstance(b, int):
            return super().condition(cond)
        require(included(a, 0, MASK) and included(b, 0, MASK), "wrapped comparison")
        lo, hi = extrema(a + b * (-1))
        pairs = {
            "eq": (lo == hi == 0, hi < 0 or lo > 0),
            "ne": (hi < 0 or lo > 0, lo == hi == 0),
            "ls": (hi <= 0, lo > 0),
            "hs": (lo >= 0, hi < 0),
            "hi": (lo > 0, hi <= 0),
            "lo": (hi < 0, lo >= 0),
        }
        yes, no = pairs[cond]
        require(yes != no, f"input-dependent branch {self.flags} {cond}")
        return yes

    def instruction(self, i):
        if i.mnemonic == "mul":
            a, b = [self.operand(i, x) for x in i.operands[1:]]
            require(
                isinstance(a, int) and isinstance(b, int), "nonconstant layer offset"
            )
            self.put(register(i, i.operands[0]), (a * b) & MASK)
            self.visits[i.address] += 1
            return i.address + 4
        return super().instruction(i)


def lane_windows(current, previous, pc, oldpc):
    """Transfer normal arithmetic by exact code and a single load-base rename."""
    native = local(current, pc)
    hist = local(previous, oldpc)
    for old, new, src in [(0x133C, 0x5A4, "x23"), (0x1518, 0x778, "x20")]:
        expect(hist, old, "ldp q1, q3, [x20], #0x20")
        expect(native, new, f"ldp q1, q3, [{src}], #0x20")
        require(
            current[new + 4 : new + 40] == previous[old + 4 : old + 40],
            "residual arithmetic/rank/store/backedge changed",
        )
        expect(native, new + 36, f"b.ne #{hex(pc + new)}")
    require(
        current[0x968:0xA5C] == previous[0x170C:0x1800],
        "canonicalization group has different lane or branch instructions",
    )
    from logit_return import ADVANCE, GROUP, INF, NAN, STEP, group

    require(0x968 - 0x95C == GROUP - ADVANCE, "canonical loop return target")
    blob = bytes(GROUP - STEP) + current[0x968:0xA5C]
    covered = set()
    for mask in range(256):
        covered.update(group(blob, mask, INF, NAN))
    require(covered == set(range(GROUP, GROUP + 244, 4)), "untested logit lane path")
    return {
        "all_lane_class_masks": 256,
        "canonical_group_words": len(covered),
        "native_residual_groups_per_loop": 128,
        "residual_lanes_per_group": 8,
    }


def replay(raw, entries, article):
    spans = physical_fields(article)
    pc = int(entries["model_step"]["pc"], 16)
    ins = local(raw, pc)
    s = Caller(
        {
            "stack": (0, 224),
            "decoder": (0, 69736),
            "weights": (0, WEIGHTS),
            "output": (0, 4 * VOCAB),
        }
    )
    obj = A("decoder")
    stk = A("stack")
    model = A("weights")
    out = A("output")
    cache = A("cache")

    def owner(byte):
        return obj.plus(byte)

    def read(addr, n=8):
        return s.read(addr, n)

    def args(*xs):
        require(
            all(s.value(f"x{i}") == v for i, v in enumerate(xs)),
            f"call argument mismatch at {off:#x}, layer {layer}",
        )

    def packed(p, start, n):
        require(
            read(p) == 2
            and read(p.plus(8)) == model.plus(start)
            and read(p.plus(16)) == n
            and 0 <= start < start + n <= WEIGHTS,
            f"incorrect BF16 descriptor at {off:#x}, layer {layer}",
        )

    def field(name, reg):
        start, end = spans[name]
        packed(s.value(reg), MODEL_HEADER + layer * LAYER_BYTES + start, end - start)
        return (layer, name)

    s.x.update(
        x0=obj, x1=TOKEN, x2=out, x3=VOCAB, sp=stk.plus(224), x30=Opaque("return")
    )
    preserved = {k: s.x[k] for k in [*(f"x{i}" for i in range(19, 31)), "sp"]}
    for k, v in {
        0: 2,
        8: model,
        16: WEIGHTS,
        24: 28,
        32: CAP,
        40: POS,
        48: 0,
        56: RECORD,
        64: cache,
        72: CAP * PER_TOKEN,
        80: POS * PER_TOKEN,
        96: CAP,
    }.items():
        s.cells[owner(k), 8] = v
    s.cells[owner(88), 1] = 1
    # Values denote canonical interpretations of the buffers. The raw cache
    # append is tracked separately, using the actual current key/value buffer
    # versions. Interning avoids expanding the shared layer tree exponentially.
    nodes = {}

    def term(*key):
        if key not in nodes:
            nodes[key] = len(nodes)
        return nodes[key]

    buffers = {}

    def get(offset):
        return buffers[owner(offset)]

    H, N, Q, K, V, C, D, G, U, T = (
        104,
        4200,
        8296,
        16488,
        20584,
        24680,
        32872,
        36968,
        49256,
        61544,
    )
    hist = term("prior raw cache", POS)
    source_hidden = term("embedding", TOKEN)
    observed_records = {}
    source_history = hist
    expected_logits = None
    calls = Counter()
    offsets = set()
    layer = 0
    completed = 0
    off = 0
    fuel = 20000
    while True:
        fuel -= 1
        require(fuel > 0, "caller failed to terminate on the valid domain")
        require(
            isinstance(off, int) and off in ins and sum(calls.values()) < 500,
            f"caller left the established route {off}",
        )
        i = ins[off]
        offsets.add(off)
        if off == 0x104:
            require(
                s.value("x22") == layer
                and read(owner(40)) == POS
                and read(owner(48)) == layer
                and read(owner(80)) == POS * PER_TOKEN + layer * RECORD
                and get(H) == source_hidden
                and hist == source_history,
                "disconnected layer header",
            )
        if off in (0x5A4, 0x778):
            # Eight raw words per group, 128 disjoint consecutive groups. The
            # checked two loop bodies change only these three GPRs and flags.
            r = "x23" if off == 0x5A4 else "x20"
            require(
                s.value(r) == owner(D)
                and s.value("x8") == obj
                and s.value("x10") == 1024,
                "incorrect residual extent or disjoint base",
            )
            buffers[owner(H)] = term("add", get(H), get(D))
            s.put(r, owner(D + 4096))
            s.put("x8", owner(4096))
            s.put("x10", 0)
            s.flags = (8, 8)
            off += 40
            continue
        if off == 0x968:
            require(
                s.value("x8") == out.plus(16)
                and s.value("x12") == VOCAB
                and s.value("x9") == 0x7F800000
                and s.value("x10") == 0x7FC00000,
                "incorrect public logit setup",
            )
            # Body proof covers all 256 independent NaN/non-NaN patterns. The
            # true advance is executed once per group to check its rank/exit.
            for j in range(VOCAB // 8):
                require(s.value("x8") == out.plus(16 + 32 * j), "incorrect group base")
                for at in (0x95C, 0x960, 0x964):
                    nxt = s.instruction(ins[at]) - pc
                    want = (
                        at + 4
                        if at != 0x964
                        else (0x840 if j == VOCAB // 8 - 1 else 0x968)
                    )
                    require(nxt == want, "incorrect public canonicalization branch")
            require(buffers[out] == expected_logits, "different public logits")
            off = 0x840
            continue
        if i.mnemonic == "ret":
            require(
                off == 0x85C
                and s.value("x0") == 255
                and all(s.value(k) == v for k, v in preserved.items())
                and s.instruction(i) == preserved["x30"],
                "incorrect public ABI return",
            )
            break
        if i.mnemonic != "bl":
            require(
                i.mnemonic
                in {
                    "mov",
                    "movk",
                    "sub",
                    "add",
                    "mul",
                    "lsl",
                    "lsr",
                    "and",
                    "cmp",
                    "bics",
                    "cbz",
                    "cbnz",
                    "tbnz",
                    "b",
                    "b.ls",
                    "b.ne",
                    "b.hs",
                    "b.lo",
                    "b.hi",
                    "b.eq",
                    "stp",
                    "stur",
                    "str",
                    "ldp",
                    "ldr",
                    "ldur",
                },
                "unexpected caller data operation",
            )
            require(
                not any(
                    i.reg_name(n).startswith(("v", "q", "s", "d"))
                    and i.reg_name(n) != "sp"
                    for n in i.regs_access()[1]
                ),
                "unaccounted vector write",
            )
            successor = s.instruction(i) - pc
            if off == 0x7B0:
                require(
                    s.value("x22") == layer + 1
                    and read(owner(48)) == (0 if layer == 27 else layer + 1)
                    and read(owner(40)) == (POS + 1 if layer == 27 else POS)
                    and get(H) == source_hidden
                    and hist == source_history,
                    "bad layer exit",
                )
                layer += 1
                require(
                    successor == (0x7B4 if layer == LAYERS else 0x104),
                    "wrong counted backedge",
                )
            off = successor
            continue
        result = None
        if off == 0xD8:
            call = "embedding"
            args(s.value("x0"), TOKEN, owner(H), 1024)
            packed(s.value("x0"), 0, MODEL_HEADER)
            buffers[owner(H)] = term("embedding", s.value("x1"))
        elif off in (0x3A8, 0x6B0, 0x8C8):
            call = "norm"
            args(owner(H), 1024, s.value("x2"), owner(N), 1024)
            if off == 0x8C8:
                packed(s.value("x2"), WEIGHTS - 2048, 2048)
                f = "final scale"
            else:
                f = field("pre" if off == 0x3A8 else "post", "x2")
            buffers[s.value("x3")] = term("norm", get(H), f)
        elif off in (0x3D4, 0x404, 0x430, 0x598, 0x704, 0x72C, 0x768, 0x93C):
            call = "matvec"
            spec = {
                0x3D4: ("query", N, Q, 1024, 2048),
                0x404: ("key", N, K, 1024, 1024),
                0x430: ("value", N, V, 1024, 1024),
                0x598: ("output", C, D, 2048, 1024),
                0x704: ("gate", N, G, 1024, 3072),
                0x72C: ("up", N, U, 1024, 3072),
                0x768: ("down", G, D, 3072, 1024),
                0x93C: ("vocab", N, None, 1024, VOCAB),
            }
            name, src, dst, width, rows = spec[off]
            args(s.value("x0"), owner(src), width, owner(dst) if dst else out, rows)
            if dst is None:
                packed(s.value("x0"), 0, MODEL_HEADER)
                f = "tied embedding"
                expected_logits = term(
                    "matrix", f, term("norm", source_hidden, "final scale")
                )
            else:
                f = field(name, "x0")
            buffers[s.value("x3")] = term("matrix", f, buffers[s.value("x1")])
        elif off in (0x47C, 0x4BC):
            call = "head"
            buf, width, f = (
                (Q, 2048, "query_norm") if off == 0x47C else (K, 1024, "key_norm")
            )
            args(owner(buf), width, s.value("x2"), POS)
            buffers[s.value("x0")] = term(
                "head", get(buf), field(f, "x2"), s.value("x3")
            )
            completed += width // 128
        elif off == 0x4FC:
            call = "publish"
            p = s.value("x1")
            args(owner(64), p)
            require(
                [read(p.plus(n)) for n in (0, 8, 16, 24)]
                == [owner(K), 1024, owner(V), 1024]
                and read(owner(88), 1) == 1
                and read(owner(64)) == cache
                and read(owner(72)) == CAP * PER_TOKEN
                and read(owner(80)) == POS * PER_TOKEN + layer * RECORD
                and included(
                    read(owner(80)) + RECORD + CAP * (-PER_TOKEN), -(2**63), 0
                ),
                "wrong raw append sources or capacity",
            )
            # The transferred publisher copies raw binary32 words, including
            # their original NaN payloads. Only the two *interpretations* of
            # these same observed words enter the source numerical relation.
            observed = (
                term("raw key at publication", layer, get(K)),
                term("raw value at publication", layer, get(V)),
            )
            observed_records[layer] = (observed, get(K), get(V))
            hist = term("append raw", hist, *observed)
            s.write(owner(80), 8, read(owner(80)) + RECORD)
            result = 255
        elif off == 0x570:
            call = "attention"
            args(owner(24), layer, POS, owner(Q), 2048, owner(T), 2048, owner(C))
            require(
                read(stk) == 2048
                and read(owner(24)) == 28
                and read(owner(56)) == RECORD
                and read(owner(32)) == CAP
                and read(owner(88), 1) == 1
                and read(owner(80)) == POS * PER_TOKEN + (layer + 1) * RECORD
                and read(owner(40)) == (POS + 1 if layer == 27 else POS)
                and read(owner(48)) == (0 if layer == 27 else layer + 1),
                "incomplete attention history",
            )
            buffers[owner(C)] = term("attention", get(Q), hist, layer, POS)
            result = 255
        elif off == 0x740:
            call = "silu"
            args(owner(G), 3072, owner(U), 3072)
            buffers[owner(G)] = term("silu", get(G), get(U))

            # Independent construction of the production prefix and suffix
            # recurrence from the previous header, without native addresses.
            def f(k, layer=layer):
                return layer, k

            normalized = term("norm", source_hidden, f("pre"))
            q = term(
                "head", term("matrix", f("query"), normalized), f("query_norm"), POS
            )
            key = term("head", term("matrix", f("key"), normalized), f("key_norm"), POS)
            value = term("matrix", f("value"), normalized)
            observed, actual_key, actual_value = observed_records[layer]
            require(
                (actual_key, actual_value) == (key, value),
                "incorrect canonical K/V at raw append",
            )
            source_history = term("append raw", source_history, *observed)
            a = term("attention", q, source_history, layer, POS)
            residual = term("add", source_hidden, term("matrix", f("output"), a))
            n = term("norm", residual, f("post"))
            activated = term(
                "silu", term("matrix", f("gate"), n), term("matrix", f("up"), n)
            )
            source_hidden = term("add", residual, term("matrix", f("down"), activated))
        else:
            raise ValueError(f"unexpected callee {off:#x}")
        require(
            i.operands[0].imm == int(entries[call]["pc"], 16),
            f"incorrect linked {call}",
        )
        calls[call] += 1
        s.abi_return(i.address)
        if result is not None:
            s.put("x0", result)
        off += 4
    require(
        layer == 28
        and completed == 672
        and read(owner(80)) == (POS + 1) * PER_TOKEN
        and buffers[out] == expected_logits
        and expected_logits is not None,
        "incomplete decoder",
    )
    return {
        "layers": layer,
        "completed_head_wipes": completed,
        "calls": dict(calls),
        "outer_instruction_sites": len(offsets),
        "raw_words_appended": PER_TOKEN,
        "public_logit_words": VOCAB,
        "original_callee_saves_restored": len(preserved) - 1,
        "normal_return_offset": "0x85c",
    }
