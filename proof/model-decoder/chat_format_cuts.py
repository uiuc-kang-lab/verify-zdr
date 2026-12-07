"""Compositional AArch64 formatter proof, with arbitrary-index induction on each copy loop."""

from first_max_machine import app, bv, eq, join
from prefill_machine import Stack, ZERO, bits, plus, rd
from format_machine import FormatTrace

FMT = 0xB3C980
ERROR = 0xB3CE7C
SYS_VECTOR = 0xB3CD44
SYS_SCALAR = 0xB3CD5C
USER_VECTOR = 0xB3CBF8
USER_SCALAR = 0xB3CC18
PADDING = 0xB3CC44
LITERAL = 0x9404A0


def a(x, y):
    return app("bvadd", x, y)


def sub(x, y):
    return app("bvsub", x, y)


def le(x, y):
    return app("bvule", x, y)


def lt(x, y):
    return app("bvult", x, y)


def same(*pairs):
    return join(*(eq(bits(x), bits(y)) for x, y in pairs))


def bank(t, entries):
    return same(*[(t.x[k], v) for k, v in entries.items()])


def stores(t, wanted):
    actual = [(p, n, v) for p, n, v in t.stores if not isinstance(p, Stack)]
    if len(actual) != len(wanted) or any(i[1] != j[1] for i, j in zip(actual, wanted)):
        return "false"
    return same(
        *[
            (x, y)
            for (p, _, v), (q, _, w) in zip(actual, wanted)
            for x, y in [(p, q), (v, w)]
        ]
    )


def bytes_at(ptr, data):
    return [(plus(ptr, i), 8, bv(v, 8)) for i, v in enumerate(data)]


def vector_count(n):
    # All nonempty copies save their final 1..16 bytes for the scalar loop.
    return app("bvand", sub(n, bv(1)), bv(-16))


def vec(w):
    return bv(int.from_bytes(w, "little"), 8 * len(w))


def format_cuts(program, literals):
    sys_head, sys_end, user_head, tail = literals
    cases = {}

    def put(name, t, pre, guard="true", **effects):
        cases[name] = (pre, join(*t.conditions), guard, effects)

    t = FormatTrace(program, FMT)
    t.sp = Stack(80)
    t.x[:6] = ["sys", "slen", "user", "ulen", "dst", "cap"]
    t.x[8] = "res"

    def reta(z):
        return same(
            (z.ret, "r30"),
            (z.sp, Stack(80)),
            *[(z.x[k], f"r{k}") for k in range(19, 31)],
        )

    def call(t):
        if len(t.calls) != 1 or t.calls[0][0] != ZERO:
            return "false"
        return same(*zip(t.calls[0][1][:3], ["dst", bv(0), "cap"]))

    cap0 = eq("cap", bv(0))
    small = t.at(FMT).walk({None}, [0xB3C99C])
    put(
        "zero_capacity_return",
        small,
        "true",
        cap0,
        record=stores(small, [("res", 16, bv(0x201, 16))]),
        abi=reta(small),
    )
    base = t.at(FMT).walk({0xB3C9C8})
    fixed = {19: "cap", 20: "res", 21: "dst", 22: "ulen", 24: "slen", 25: "sys"}
    put(
        "normal_clear",
        base,
        "true",
        app("not", cap0),
        zero=call(base),
        frame=bank(base, fixed | {23: "user"}),
        stores=stores(base, []),
    )

    def start(pc, regs=None):
        q = base.at(pc)
        for k, v in (regs or {}).items():
            q.x[k] = v
        return q

    def check(
        name, pc, end, takes, pre, guard="true", initial=None, writes=(), regs=None
    ):
        q = start(pc, initial).walk({end}, takes)
        preserved = bank(q, fixed)
        put(
            name,
            q,
            pre,
            guard,
            stores=stores(q, writes),
            live=preserved,
            next=bank(q, regs or {}),
            stack="true" if q.stack == base.stack and q.sp == base.sp else "false",
        )
        return q

    s, u, c = "slen", "ulen", "cap"
    has = app("distinct", "sys", bv(0))
    no = eq("sys", bv(0))
    check(
        "no_system_header",
        0xB3C9C8,
        0xB3CA4C,
        [0xB3C9C8],
        "true",
        join(no, le(bv(17), c)),
        regs={0: bv(0)},
    )
    check(
        "no_system_header_short",
        0xB3C9C8,
        ERROR,
        [0xB3C9C8, 0xB3CA48],
        "true",
        join(no, lt(c, bv(17))),
    )
    w = [
        (plus("dst", 16), 16, vec(sys_head[16:18])),
        (plus("dst", 18), 8, vec(sys_head[18:])),
        ("dst", 128, vec(sys_head[:16])),
    ]
    check(
        "system_header_short",
        0xB3C9C8,
        ERROR,
        [0xB3C9D0],
        "true",
        join(has, lt(c, bv(19))),
    )
    room = sub(c, bv(19))
    pre = join(has, le(bv(19), c))
    check("system_data_short", 0xB3C9C8, ERROR, [0xB3C9F4], pre, lt(room, s), writes=w)
    pre = join(pre, le(s, room))
    check("empty_system", 0xB3C9C8, 0xB3CD80, [0xB3C9F8], pre, eq(s, bv(0)), writes=w)
    vs = vector_count(s)
    check(
        "system_scalar_setup",
        0xB3C9C8,
        SYS_SCALAR,
        [],
        pre,
        join(lt(bv(0), s), le(s, bv(16))),
        writes=w,
        regs={0: bv(19), 8: app("bvneg", s)},
    )
    check(
        "system_vector_setup",
        0xB3C9C8,
        SYS_VECTOR,
        [0xB3CA10],
        pre,
        lt(bv(16), s),
        writes=w,
        regs={8: vs, 9: plus("dst", 19), 10: "sys", 11: vs},
    )
    i = "i"
    vector_i = join(lt(i, vs), eq(app("bvand", i, bv(15)), bv(0)), lt(bv(16), s))
    sv = {8: vs, 9: a(plus("dst", 19), i), 10: a("sys", i), 11: sub(vs, i)}
    d = plus(i, 16)
    for again in (False, True):
        regs = {8: vs, 9: a(plus("dst", 19), d), 10: a("sys", d), 11: sub(vs, d)}
        if not again:
            regs.update({0: plus(vs, 19), 8: app("bvneg", s)})
        check(
            "system_vector_" + str(int(again)),
            SYS_VECTOR,
            SYS_VECTOR if again else SYS_SCALAR,
            [0xB3CD50] if again else [],
            join(pre, vector_i),
            lt(d, vs) if again else eq(d, vs),
            sv,
            [(a(plus("dst", 19), i), 128, rd(a("sys", i), 128))],
            regs,
        )
    ss = {0: plus(i, 19), 8: app("bvneg", s)}
    for again in (False, True):
        next_i = plus(i, 1)
        check(
            "system_scalar_" + str(int(again)),
            SYS_SCALAR,
            SYS_SCALAR if again else 0xB3CD80,
            [0xB3CD7C] if again else [],
            join(pre, le(vs, i), lt(i, s)),
            lt(next_i, s) if again else eq(next_i, s),
            ss,
            [(a(plus("dst", 19), i), 8, rd(a("sys", i), 8))],
            {0: plus(next_i, 19), 8: app("bvneg", s)},
        )
    e = plus(s, 19)
    check("system_end_short", 0xB3CD80, ERROR, [0xB3CD8C], pre, lt(sub(c, e), bv(11)))
    end_writes = bytes_at(a("dst", e), sys_end)
    pre = join(pre, le(bv(11), sub(c, e)))
    x = plus(s, 30)
    check(
        "system_then_user_header",
        0xB3CD80,
        0xB3CA4C,
        [0xB3CE78],
        pre,
        le(bv(17), sub(c, x)),
        writes=end_writes,
        regs={0: x},
    )
    check(
        "system_then_user_header_short",
        0xB3CD80,
        ERROR,
        [],
        pre,
        lt(sub(c, x), bv(17)),
        writes=end_writes,
    )
    x = "start"
    q = plus(x, 17)
    pre = join(le(x, c), le(bv(17), sub(c, x)))
    uw = bytes_at(a("dst", x), user_head)
    check(
        "user_data_short",
        0xB3CA4C,
        ERROR,
        [0xB3CBAC],
        pre,
        lt(sub(c, q), u),
        {0: x},
        uw,
    )
    pre = join(pre, le(u, sub(c, q)))
    check(
        "empty_user",
        0xB3CA4C,
        PADDING,
        [0xB3CBB0],
        pre,
        eq(u, bv(0)),
        {0: x},
        uw,
        {8: q},
    )
    vu = vector_count(u)

    # The scalar loop counts down against a fixed vector prefix and advances
    # its two pointers by one. Its initial vector length is zero for n<=16.
    def user_scalar(i):
        consumed = sub(i, vu)
        return {
            0: x,
            8: q,
            9: sub(sub(c, q), consumed),
            10: vu,
            11: sub(app("bvneg", q), consumed),
            12: a(a("dst", q), consumed),
            13: sub(u, consumed),
            23: a("user", consumed),
        }

    check(
        "user_scalar_setup",
        0xB3CA4C,
        USER_SCALAR,
        [0xB3CBD0],
        pre,
        join(lt(bv(0), u), le(u, bv(16))),
        {0: x},
        uw,
        user_scalar(bv(0)),
    )

    def user_vector(i):
        return {
            0: x,
            8: q,
            9: sub(c, q),
            10: vu,
            11: a(a("dst", q), i),
            12: sub(i, vu),
            13: a("user", i),
            23: "user",
        }

    check(
        "user_vector_setup",
        0xB3CA4C,
        USER_VECTOR,
        [],
        pre,
        lt(bv(16), u),
        {0: x},
        uw,
        user_vector(bv(0)),
    )
    vector_i = join(lt(i, vu), eq(app("bvand", i, bv(15)), bv(0)), lt(bv(16), u))
    d = plus(i, 16)
    for again in (False, True):
        check(
            "user_vector_" + str(int(again)),
            USER_VECTOR,
            USER_VECTOR if again else USER_SCALAR,
            [0xB3CC04] if again else [],
            join(pre, vector_i),
            lt(d, vu) if again else eq(d, vu),
            user_vector(i),
            [(a(a("dst", q), i), 128, rd(a("user", i), 128))],
            user_vector(d) if again else user_scalar(d),
        )
    d = plus(i, 1)
    for again in (False, True):
        check(
            "user_scalar_" + str(int(again)),
            USER_SCALAR,
            USER_SCALAR if again else PADDING,
            [0xB3CC40] if again else [],
            join(pre, le(vu, i), lt(i, u)),
            lt(d, u) if again else eq(d, u),
            user_scalar(i),
            [(a(a("dst", q), i), 8, rd(a("user", i), 8))],
            user_scalar(d) if again else {0: x, 8: q},
        )
    ready = a(q, u)
    check(
        "assistant_suffix_short",
        PADDING,
        ERROR,
        [0xB3CC50],
        pre,
        lt(sub(c, ready), bv(52)),
        {0: x, 8: q},
    )
    valid = join(pre, le(bv(52), sub(c, ready)))
    z = start(PADDING, {0: x, 8: q}).walk({0xB3CC9C})
    for again in (True, True, False):
        z.walk({0xB3CC9C if again else 0xB3CCD8}, [0xB3CCA8] if again else [])
    for again in (True, True, True, False):
        z.walk({0xB3CCD8 if again else None}, [0xB3CD00] if again else [])
    suffix_w = [
        (plus(a("dst", ready), k), 128, vec(tail[k : k + 16])) for k in (0, 16, 32)
    ] + bytes_at(plus(a("dst", ready), 48), tail[48:])
    put(
        "assistant_suffix_and_return",
        z,
        valid,
        "true",
        writes=stores(
            z, suffix_w + [("res", 8, bv(0, 8)), (plus("res", 8), 64, plus(ready, 52))]
        ),
        abi=reta(z),
    )
    z = start(ERROR).walk({ZERO})
    put(
        "error_clears_partial_template",
        z,
        lt(bv(0), c),
        "true",
        record=stores(z, [("res", 16, bv(0x201, 16))]),
        clear_args=bank(z, {0: "dst", 1: bv(0), 2: c, 30: "r30"}),
        restored=same((z.sp, Stack(80)), *[(z.x[k], f"r{k}") for k in range(19, 30)]),
    )
    return cases
