"""Lift the scalar and two-word scan instructions in the linked Rust UTF-8 validator."""

from collections import defaultdict
from graphlib import TopologicalSorter

from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import register, require
from utf8_byte_machine import Formula as ByteFormula
from utf8_byte_machine import lo, plus, regwidth, zext

CORE, NEXT, HEADER = 0xB950C0, 0xB950EC, 0xB950F4
FAST, TAIL, SCAN, CLASS = 0xB95114, 0xB95130, 0xB95138, 0xB95150
TABLE, SUCCESS = 0xADAAFF, 0xB952CC
RET = -1


class Formula(ByteFormula):
    # SSA definitions name actual computations. Eliminating them during
    # simplification keeps address cancellation out of bit-blasted SAT.
    def define(self, value, width):
        name = f"v{self.counter}"
        self.counter += 1
        sort = f"(_ BitVec {width})" if width else "Bool"
        self.lines.append(f"(define-fun {name} () {sort} {value})")
        return name


def mem(i):
    return app("octet", i)


def addi(x, n):
    return plus(x, bv(n))


def neg(p):
    return app("not", p)


def width(k):
    return (
        0
        if k
        in {"go", "safe", "eq", "ne", "lt", "le", "gt", "ge", "lo", "hi", "hs", "ls"}
        else 64
    )


def combine(f, paths):
    s = paths[-1].copy()
    for k in s:
        if k == "go":
            s[k] = f.define(app("or", *(p[k] for p in paths)), 0)
            continue
        v = s[k]
        for p in reversed(paths[:-1]):
            if p[k] != v:
                v = f.define(app("ite", p["go"], p[k], v), width(k))
        s[k] = v
    return s


def successors(i):
    op = i.mnemonic
    if op == "ret":
        return [RET]
    if op == "b":
        return [i.operands[-1].imm]
    if op.startswith("b.") or op in ("cbz", "tbnz"):
        return [i.address + 4, i.operands[-1].imm]
    return [i.address + 4]


def execute(f, s, ins):
    op, ops = ins.mnemonic, ins.operands

    def reg(k):
        return register(ins, ops[k])

    def get(r):
        if r in ("xzr", "wzr"):
            return bv(0, regwidth(r))
        v = s["x" + r[1:]]
        return lo(v, 32) if r[0] == "w" else v

    def put(r, value):
        s["x" + r[1:]] = f.define(zext(value, 32) if r[0] == "w" else value, 64)

    def arg(k, w):
        require(not ops[k].shift.value and not ops[k].ext, "modified register operand")
        return bv(ops[k].imm, w) if ops[k].type == ARM64_OP_IMM else get(reg(k))

    def safe(check):
        s["safe"] = f.define(join(s["safe"], check), 0)

    def read(addr, size):
        off = app("bvsub", addr, "ptr")
        safe(
            join(
                app("bvuge", "len", bv(size)),
                app("bvule", off, app("bvsub", "len", bv(size))),
            )
        )
        terms = [mem(addi(off, j)) for j in reversed(range(size))]
        v = terms[0]
        for b in terms[1:]:
            v = app("concat", v, b)
        return v

    def store(addr, offset, n, v):
        safe(eq(addr, addi("result", offset)))
        require(
            0 <= offset <= 24 - n and offset // 8 == (offset + n - 1) // 8,
            "unsupported result store",
        )
        k = "o" + str(offset // 8)
        if n == 8:
            s[k] = f.define(v, 64)
        else:
            shift = 8 * (offset % 8)
            mask = ((1 << (8 * n)) - 1) << shift
            s[k] = f.define(
                app(
                    "bvor",
                    app("bvand", s[k], bv(~mask)),
                    app("bvshl", zext(lo(v, n * 8), 64 - n * 8), bv(shift)),
                ),
                64,
            )

    def flags(a, b):
        for name, relation in (
            ("eq", "="),
            ("ne", "distinct"),
            ("lt", "bvslt"),
            ("le", "bvsle"),
            ("gt", "bvsgt"),
            ("ge", "bvsge"),
            ("lo", "bvult"),
            ("hs", "bvuge"),
            ("hi", "bvugt"),
            ("ls", "bvule"),
        ):
            s[name] = f.define(app(relation, a, b), 0)

    if op in ("nop", "b", "ret"):
        if op == "ret":
            require(not ops, "unknown return register")
        return None
    if op.startswith("b."):
        return s[op[2:]]
    if op == "cbz":
        return eq(get(reg(0)), bv(0, regwidth(reg(0))))
    if op == "tbnz":
        b = ops[1].imm
        return eq(app(f"(_ extract {b} {b})", get(reg(0))), "#b1")
    if op in ("cmp", "cmn", "tst", "subs"):
        i = int(op == "subs")
        w = regwidth(reg(i))
        a, b = get(reg(i)), arg(i + 1, w)
        if op == "tst":
            flags(app("bvand", a, b), bv(0, w))
            # ANDS to ZR clears C and V. N/Z are the signed/zero bits above.
            s.update(hs="false", lo="true", hi="false", ls="true")
        else:
            if op == "cmn":
                require(
                    ops[1].type == ARM64_OP_IMM and 0 < ops[1].imm < 1 << (w - 1),
                    "nonpositive CMN immediate",
                )
                b = app("bvneg", b)
            flags(a, b)
        if op == "subs":
            put(reg(0), app("bvsub", a, b))
        return None
    if op in ("adr", "mov", "add", "sub", "and", "orr", "sxtb", "csel"):
        w = regwidth(reg(0))
        if op in ("mov", "adr"):
            v = arg(1, w)
        elif op == "csel":
            v = app("ite", s[ins.op_str.rsplit(", ", 1)[1]], arg(1, w), arg(2, w))
        elif op == "sxtb":
            v = app(f"(_ sign_extend {w - 8})", lo(get(reg(1)), 8))
        else:
            v = app(
                {"add": "bvadd", "sub": "bvsub", "and": "bvand", "orr": "bvor"}[op],
                get(reg(1)),
                arg(2, w),
            )
        put(reg(0), v)
        return None
    require(
        op in ("ldrb", "ldrsb", "ldp", "str", "strb", "stp"),
        "unsupported validator instruction " + op,
    )
    m = ops[-1]
    require(
        m.type == ARM64_OP_MEM
        and not ins.writeback
        and not m.shift.value
        and not m.ext,
        "modified memory operand",
    )
    addr = addi(get(ins.reg_name(m.mem.base)), m.mem.disp)
    if m.mem.index:
        addr = plus(addr, get(ins.reg_name(m.mem.index)))
    if op in ("ldrb", "ldrsb"):
        if ins.address == 0xB95158:
            off = app("bvsub", addr, bv(TABLE))
            safe(app("bvult", off, bv(256)))
            byte = app("classification", lo(off, 8))
        else:
            byte = read(addr, 1)
        put(reg(0), zext(byte, 24) if op == "ldrb" else app("(_ sign_extend 24)", byte))
    elif op == "ldp":
        require(regwidth(reg(0)) == regwidth(reg(1)) == 64, "wrong paired load width")
        put(reg(0), read(addr, 8))
        put(reg(1), read(addi(addr, 8), 8))
    else:
        n = 1 if op == "strb" else regwidth(reg(0)) // 8
        store(addr, m.mem.disp, n, get(reg(0)))
        if op == "stp":
            store(addi(addr, n), m.mem.disp + n, n, get(reg(1)))
    return None


def lift(f, program, state, begin, exits):
    # Duplicate the entry node when its own backedge is a terminal cut.
    entry = -2
    parents = defaultdict(set)
    parents[entry] = set()
    todo = [entry]
    edges = {}
    while todo:
        node = todo.pop()
        if node in edges or node in exits:
            continue
        pc = begin if node == entry else node
        edges[node] = successors(program[pc])
        for v in edges[node]:
            parents[v].add(node)
            todo.append(v)
    todo = defaultdict(list)
    todo[entry] = [state]
    finals = {}
    for node in TopologicalSorter(parents).static_order():
        s = combine(f, todo[node])
        if node in exits:
            finals[node] = s
            continue
        pc = begin if node == entry else node
        guard = execute(f, s, program[pc])
        for j, v in enumerate(edges[node]):
            t = s.copy()
            if guard is not None:
                t["go"] = f.define(join(s["go"], guard if j else neg(guard)), 0)
            todo[v].append(t)
    require(set(finals) == set(exits), "different UTF-8 cut successors")
    return finals, {begin if i == entry else i for i in edges}


def initial(classes):
    f = Formula()
    f.lines[0] = "(set-logic QF_UFBV)"
    f.lines.append("(declare-fun octet ((_ BitVec 64)) (_ BitVec 8))")
    val = bv(classes[-1], 8)
    for i in reversed(range(255)):
        if classes[i] != classes[i + 1]:
            val = app("ite", app("bvule", "b", bv(i, 8)), bv(classes[i], 8), val)
    f.lines.append(f"(define-fun classification ((b (_ BitVec 8))) (_ BitVec 8) {val})")
    s = {f"x{i}": f.var(f"in{i}", 64) for i in range(31)}
    for r in ["ptr", "len", "result", "idx"]:
        f.var(r, 64)
    s.update(x0="ptr", x1="len", x8="result", go="true", safe="true")
    for i in range(3):
        s[f"o{i}"] = f.var(f"old{i}", 64)
    # Live Rust slices are limited to isize::MAX and do not wrap; the
    # indirect result is a separate 24-byte writable object.
    f.lines.append(
        f"(assert {join(app('bvule', 'len', bv(2**63 - 1)), app('bvule', 'ptr', plus('ptr', 'len')), app('bvule', 'result', addi('result', 24)), app('or', eq('len', bv(0)), app('bvule', plus('ptr', 'len'), 'result'), app('bvule', addi('result', 24), 'ptr')))})"
    )
    return f, s
