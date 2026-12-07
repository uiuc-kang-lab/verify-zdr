"""Entry, complete four-way byte lookup, scalar tail and reduction-frame initialization."""

from bpe_machine import (
    BPE,
    INITIAL,
    MERGES,
    Native,
    add,
    le,
    put_cut,
    regs,
    saved,
    scaled,
    ult,
    unchanged,
)
from first_max_machine import app, bv, eq, join
from prefill_machine import Stack, bits, minus, plus, rd, widen
from text_machine import store_list

N, SC, OC, S, O, B, R = "n", "sc", "oc", "scratch", "out", "input", "result"
DOMAIN = join(le(N, bv(2**63 - 1)), le(SC, bv(2**61 - 1)), le(OC, bv(2**61 - 1)))
VALID = join(DOMAIN, le(N, SC))
L = "len"
LOOP = 0xB3BCF0
FIRST = 0xB3BC8C
PUB = 0xB3BC98
WALK = 0xB3BD30
COMMON = {2: S, 4: O, 5: OC, 8: R, 20: SC, 24: N}
SLOTS = {0: OC, 8: O, 16: R, 24: plus(S, 20), 32: plus(S, 4), 40: plus(N, -3), 48: S}


def header(t, start=0):
    return join(
        eq(bits(t.sp), bits(Stack(0))),
        eq(bits(t.x[29]), bits(Stack(80))),
        *(
            eq(bits(t.read(Stack(80 + 8 * j), 64)), f"r{k}")
            for j, k in enumerate([29, 30, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19])
        ),
    )


def persistent(t):
    return join(
        header(t),
        *(eq(bits(t.read(Stack(k), 64)), v) for k, v in SLOTS.items()),
        regs(t, {20: SC, 21: plus(SC, -1), 25: bv(MERGES)}),
    )


def outer(t, l):
    return join(persistent(t), regs(t, {2: S, 14: minus(N, l), 16: plus(l, -3), 24: l}))


def init(program):
    g = {}
    t = Native(program, BPE)
    t.sp = Stack(176)
    t.x[:6] = [B, N, S, SC, O, OC]
    t.x[8] = R
    q = t.at(BPE).walk({None}, [])
    put_cut(
        g,
        "reject_short_scratch",
        q,
        DOMAIN,
        ult(SC, N),
        abi=saved(q, 176),
        record=store_list(q, [(plus(R, 1), 8, bv(0, 8)), (R, 8, bv(1, 8))]),
    )
    q = t.at(BPE).walk({None}, [0xB3BBE8, 0xB3BBF8])
    put_cut(
        g,
        "empty_success",
        q,
        VALID,
        eq(N, bv(0)),
        abi=saved(q, 176),
        record=store_list(q, [(plus(R, 8), 64, bv(0)), (R, 8, bv(0, 8))]),
    )
    qn = app("bvand", N, bv(-4))
    scalar = 0xB3BC6C
    groups = 0xB3BC30
    for large, pc, pred in [
        (False, scalar, join(ult(bv(0), N), ult(N, bv(4)))),
        (True, groups, le(bv(4), N)),
    ]:
        q = t.at(BPE).walk({pc}, [0xB3BBE8] + ([0xB3BC0C] if large else []))
        vals = {9: qn, 10: plus(B, 1), 11: plus(S, 8), 12: qn} if large else {9: bv(0)}
        put_cut(
            g,
            "initial_group" if large else "initial_tail",
            q,
            VALID,
            pred,
            state=regs(q, COMMON | {0: B, 17: bv(INITIAL)} | vals),
            frame=header(q),
            external=unchanged(q),
        )
    group = q
    i = "i"
    group.x[9] = qn
    group.x[10] = plus(add(B, i), 1)
    group.x[11] = plus(scaled(S, i), 8)
    group.x[12] = minus(qn, i)
    pre = join(VALID, ult(i, qn), eq(app("bvand", i, bv(3)), bv(0)))

    def lookup(k):
        return rd(scaled(bv(INITIAL), widen(rd(add(B, k), 8), 8)), 32)

    for again in (True, False):
        end = groups if again else 0xB3BC64
        q = group.at(groups).walk({end}, [0xB3BC60] if again else [])
        j = plus(i, 4)
        put_cut(
            g,
            "initial_four_" + ("again" if again else "end"),
            q,
            pre,
            ult(j, qn) if again else eq(j, qn),
            state=regs(
                q,
                COMMON
                | {
                    0: B,
                    9: qn,
                    10: plus(add(B, j), 1),
                    11: plus(scaled(S, j), 8),
                    12: minus(qn, j),
                    17: bv(INITIAL),
                },
            ),
            frame=header(q),
            bounds=join(le(j, N), le(N, SC)),
            writes=store_list(
                q, [(scaled(S, plus(i, k)), 32, lookup(plus(i, k))) for k in range(4)]
            ),
        )
    for full in (True, False):
        q = group.at(0xB3BC64).walk(
            {FIRST if full else scalar}, [0xB3BC68] if full else []
        )
        put_cut(
            g,
            "initial_groups_" + ("done" if full else "tail"),
            q,
            join(VALID, le(bv(4), N)),
            eq(N, qn) if full else ult(qn, N),
            state=regs(q, COMMON | {0: B, 9: qn, 17: bv(INITIAL)}),
            frame=header(q),
            external=unchanged(q),
        )
    q.x[9] = i
    tail = q.at(scalar).walk({0xB3BC78})
    tail_pre = join(VALID, ult(i, N))
    put_cut(
        g,
        "initial_scalar_setup",
        tail,
        tail_pre,
        state=regs(
            tail,
            COMMON | {9: add(B, i), 10: scaled(S, i), 11: minus(N, i), 17: bv(INITIAL)},
        ),
        frame=header(tail),
    )
    for again in (True, False):
        q = tail.at(0xB3BC78).walk(
            {0xB3BC78 if again else FIRST}, [0xB3BC88] if again else []
        )
        j = plus(i, 1)
        put_cut(
            g,
            "initial_scalar_" + ("again" if again else "end"),
            q,
            tail_pre,
            ult(j, N) if again else eq(j, N),
            state=regs(
                q,
                COMMON
                | {9: add(B, j), 10: scaled(S, j), 11: minus(N, j), 17: bv(INITIAL)},
            ),
            frame=header(q),
            writes=store_list(q, [(scaled(S, i), 32, lookup(i))]),
            bounds=le(j, SC),
        )
    q = q.at(FIRST)
    one = q.at(FIRST).walk({PUB})
    put_cut(
        g,
        "initial_singleton",
        one,
        join(VALID, ult(bv(0), N)),
        eq(N, bv(1)),
        frame=header(one),
        state=regs(one, {2: S, 4: O, 5: OC, 8: R, 13: bv(1), 20: SC}),
    )
    t = q.at(FIRST).walk({LOOP}, [0xB3BC90])
    put_cut(
        g,
        "initial_reduce",
        t,
        join(VALID, ult(bv(0), N)),
        le(bv(2), N),
        state=outer(t, N),
        external=unchanged(t),
    )
    return g, t


def active(t):
    t = t.at(LOOP)
    t.x[2] = S
    t.x[14] = minus(N, L)
    t.x[16] = plus(L, -3)
    t.x[24] = L
    return t
