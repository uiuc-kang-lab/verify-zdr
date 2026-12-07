"""Symbolic execution of the acyclic, inlined TextDecoder::step in linked push."""

from collections import defaultdict
from graphlib import TopologicalSorter

from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import register, require

HEADER, APPEND, FULL, LATCH, PANIC = 0xB3D964, 0xB3DB20, 0xB3DBC4, 0xB3D954, 0xB3DBF4
EXITS = (APPEND, FULL, LATCH, PANIC)


def lo(v, width):
    return app(f"(_ extract {width - 1} 0)", v)


def zext(v, n):
    return app(f"(_ zero_extend {n})", v)


def plus(a, b):
    return app("bvadd", a, b)


class Formula:
    def __init__(self):
        self.lines = ["(set-logic QF_BV)"]
        self.sorts = {}
        self.counter = 0

    def var(self, name, width):
        self.sorts[name] = width
        sort = f"(_ BitVec {width})" if width else "Bool"
        self.lines.append(f"(declare-const {name} {sort})")
        return name

    def define(self, value, width):
        name = self.var(f"v{self.counter}", width)
        self.counter += 1
        self.lines.append(f"(assert (= {name} {value}))")
        return name


def regwidth(name):
    return 32 if name[0] == "w" else 64


def initial(f):
    state = {f"x{i}": f.var(f"in{i}", 64) for i in range(31)}
    state["sp"] = f.var("sp", 64)
    for name in ("state", "table", "index", "span", "cap", "used", "count"):
        f.var(name, 64)
    f.var("byte", 8)
    for i in range(4):
        state[f"p{i}"] = f.var(f"p{i}", 8)
    for i in range(6):
        state[f"e{i}"] = f.var(f"e{i}", 8)
    state.update(
        x0="count",
        x9="span",
        x10="used",
        x11="index",
        x13="table",
        x14=plus("state", bv(8)),
        x15=app("bvneg", "cap"),
        x19="in19",
        x20="state",
        x21="cap",
        length="count",
    )
    # These constants are established by the token lookup before the first
    # byte; the loop preserves them. X12 uses OR because SP is 16-aligned.
    state.update(x12=app("bvor", plus("sp", bv(8)), bv(3)), x16=plus("sp", bv(8)))
    for i, n in {
        1: 0xBDBF,
        2: 16,
        3: 2,
        4: 4,
        5: 0xBFEF,
        6: 0xBD,
        17: 1,
        18: 0xEF,
    }.items():
        state[f"x{i}"] = bv(n)
    state["safe"] = "true"
    for n in ("eq", "lo", "hs", "hi", "ls", "gt", "ge", "ne"):
        state[n] = f.var("incoming_" + n, 0)
    return state


def width(key):
    if key in ("go", "safe", "eq", "lo", "hs", "hi", "ls", "gt", "ge", "ne"):
        return 0
    return 8 if key[0] in ("e", "p") and key[1:].isdigit() else 64


def graph(program):
    edges, parents = {}, defaultdict(set)
    todo = [HEADER]
    while todo:
        pc = todo.pop()
        if pc in edges or pc in EXITS:
            continue
        i = program[pc]
        if i.mnemonic == "b":
            dest = [i.operands[-1].imm]
        elif i.mnemonic.startswith("b.") or i.mnemonic in ("tbz", "tbnz", "cbz"):
            dest = [pc + 4, i.operands[-1].imm]
        else:
            dest = [pc + 4]
        edges[pc] = dest
        for d in dest:
            parents[d].add(pc)
        todo.extend(dest)
    parents[HEADER] = set()
    return edges, list(TopologicalSorter(parents).static_order())


def merge(f, incoming):
    if len(incoming) == 1:
        return incoming[0]
    result = {}
    for k in incoming[0]:
        if k == "go":
            value = app("or", *(s["go"] for s in incoming))
        else:
            value = incoming[-1][k]
            if all(t[k] == value for t in incoming):
                result[k] = value
                continue
            for t in reversed(incoming[:-1]):
                if t[k] != value:
                    value = app("ite", t["go"], t[k], value)
        result[k] = f.define(value, width(k))
    return result


def step(f, state, ins):
    op, ops = ins.mnemonic, ins.operands

    def r(k):
        return register(ins, ops[k])

    def get(reg):
        if reg in ("xzr", "wzr"):
            return bv(0, regwidth(reg))
        if reg.startswith("w"):
            return lo(state["x" + reg[1:]], 32)
        return state[reg]

    def put(reg, v):
        key = "x" + reg[1:]
        state[key] = f.define(zext(v, 32) if reg.startswith("w") else v, 64)

    def arg(j, n):
        if ops[j].type == ARM64_OP_IMM:
            require(not ops[j].shift.value, "unhandled shifted immediate")
            return bv(ops[j].imm, n)
        require(not ops[j].shift.value and not ops[j].ext, "unhandled operand modifier")
        return get(r(j))

    def safe(test):
        state["safe"] = f.define(join(state["safe"], test), 0)

    if op in (
        "b",
        "b.eq",
        "b.ne",
        "b.lo",
        "b.hs",
        "b.ls",
        "b.hi",
        "b.gt",
        "b.ge",
        "tbz",
        "tbnz",
        "cbz",
    ):
        if op == "b":
            return None
        if op == "cbz":
            return eq(get(r(0)), bv(0, regwidth(r(0))))
        if op in ("tbnz", "tbz"):
            bit = ops[1].imm
            return eq(
                app(f"(_ extract {bit} {bit})", get(r(0))),
                "#b1" if op == "tbnz" else "#b0",
            )
        return state[op[2:]]
    if op in ("cmp", "cmn"):
        a = get(r(0))
        b = arg(1, regwidth(r(0)))
        if op == "cmn":
            # Only b.ge consumes this CMN. Signed a+b >= 0 after the
            # architecture's overflow correction equals signed a >= -b for
            # this strictly positive immediate, including INT32_MAX.
            require(
                ops[1].type == ARM64_OP_IMM and 0 < ops[1].imm < (1 << 31),
                "unsupported CMN",
            )
            b = app("bvneg", b)
        for name, smt in (
            ("eq", "="),
            ("ne", "distinct"),
            ("lo", "bvult"),
            ("hs", "bvuge"),
            ("hi", "bvugt"),
            ("ls", "bvule"),
            ("gt", "bvsgt"),
            ("ge", "bvsge"),
        ):
            state[name] = f.define(app(smt, a, b), 0)
        return None
    if op == "ldr":
        # The setup's single load is the decoder length with post-index #8.
        mem = ops[1]
        require(
            len(ops) == 3
            and mem.type == ARM64_OP_MEM
            and not mem.mem.index
            and not mem.mem.disp
            and ins.writeback
            and ops[2].type == ARM64_OP_IMM
            and regwidth(r(0)) == 64,
            "unhandled setup load",
        )
        base = ins.reg_name(mem.mem.base)
        addr = get(base)
        safe(eq(addr, "state"))
        put(r(0), state["length"])
        put(base, plus(addr, bv(ops[2].imm)))
        return None
    if op in ("adrp", "neg", "mov", "add", "sub", "and", "orr", "sxtb", "csel"):
        n = regwidth(r(0))
        if op in ("mov", "adrp"):
            val = arg(1, n)
        elif op == "neg":
            val = app("bvneg", arg(1, n))
        elif op == "sxtb":
            val = app(f"(_ sign_extend {n - 8})", lo(get(r(1)), 8))
        elif op == "csel":
            val = app("ite", state[ins.op_str.rsplit(", ", 1)[1]], get(r(1)), get(r(2)))
        else:
            val = app(
                {"add": "bvadd", "sub": "bvsub", "and": "bvand", "orr": "bvor"}[op],
                get(r(1)),
                arg(2, n),
            )
        put(r(0), val)
        return None
    require(
        op in ("ldrb", "str", "strb", "strh", "sturh"), f"unhandled instruction {ins}"
    )
    mem = ops[1]
    require(
        mem.type == ARM64_OP_MEM
        and not ins.writeback
        and not mem.shift.value
        and not mem.ext,
        "unhandled memory addressing",
    )
    reg = ins.reg_name(mem.mem.base)
    addr = plus(get(reg), bv(mem.mem.disp))
    if mem.mem.index:
        addr = plus(addr, get(ins.reg_name(mem.mem.index)))
    if reg == "x13":
        require(op == "ldrb", "unexpected table store")
        safe(eq(addr, plus("table", "index")))
        put(r(0), zext("byte", 24))
        return None
    if reg == "x20" and op == "str" and regwidth(r(0)) == 64:
        safe(eq(addr, "state"))
        state["length"] = get(r(0))
        return None
    # Each remaining memory access is proven confined to the selected byte
    # region at its actual computed address. No other memory is changed.
    pending = reg in ("x14", "x20")
    bank, limit = ("p", 4) if pending else ("e", 6)
    base = plus("state" if pending else "sp", bv(8))
    n = {"str": regwidth(r(0)) // 8, "strb": 1, "ldrb": 1, "strh": 2, "sturh": 2}[op]
    off = f.define(app("bvsub", addr, base), 64)
    safe(app("bvule", off, bv(limit - n)))
    if op == "ldrb":
        val = state[bank + "0"]
        for k in range(1, limit):
            val = app("ite", eq(off, bv(k)), state[bank + str(k)], val)
        put(r(0), zext(val, 24))
    else:
        value = get(r(0))
        for k in range(limit):
            old = state[bank + str(k)]
            for j in range(n):
                if 0 <= k - j <= limit - n:
                    old = app(
                        "ite",
                        eq(off, bv(k - j)),
                        app(f"(_ extract {8 * j + 7} {8 * j})", value),
                        old,
                    )
            state[bank + str(k)] = f.define(old, 8)
    return None


def lift(f, program, entry):
    edges, order = graph(program)
    arrivals = defaultdict(list)
    arrivals[HEADER].append(dict(entry, go="true"))
    exits = {}
    for pc in order:
        s = merge(f, arrivals[pc])
        if pc in EXITS:
            exits[pc] = s
            continue
        cond = step(f, s, program[pc])
        for j, d in enumerate(edges[pc]):
            t = s.copy()
            if cond is not None:
                t["go"] = f.define(join(s["go"], cond if j else app("not", cond)), 0)
            arrivals[d].append(t)
    require(set(exits) == set(EXITS), "incorrect cut successors")
    return exits, len(edges)


def first_byte_setup(f, program, entry):
    """Run ordinary_token_bytes' nonempty-span setup with arbitrary old scratch."""
    state = entry.copy()
    for i in range(31):
        state[f"x{i}"] = f"in{i}"
    offset = f.var("token_offset", 64)
    state.update(x8=offset, x9="span", x20="state", x21="cap")
    pc = 0xB3D8FC
    while pc < 0xB3D948:
        ins = program[pc]
        require(
            ins.mnemonic in ("mov", "add", "adrp", "neg", "orr", "ldr"),
            "unexpected token setup instruction",
        )
        step(f, state, ins)
        pc += 4
    branch = program[pc]
    require(
        branch.mnemonic == "b" and branch.operands[0].imm == HEADER,
        "setup does not reach byte header",
    )
    expected = entry.copy()
    expected.update(x10=bv(0), x11=bv(0), x13=plus(bv(0x9D60A4), offset))
    return join(
        state["safe"],
        *(
            eq(state[k], expected[k])
            for k in [
                "sp",
                *(f"x{i}" for i in (0, *range(1, 7), *range(9, 23), *range(24, 31))),
            ]
        ),
    )
