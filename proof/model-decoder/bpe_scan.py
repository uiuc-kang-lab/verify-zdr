"""Follow arbitrary adjacent pairs through lookup, strict rank selection and the reduction bound."""

from bpe_init import SC, VALID, WALK, L, N, S, active, persistent
from bpe_machine import (
    MERGES,
    PAIR,
    RECORDS,
    SIZE,
    add,
    le,
    put_cut,
    regs,
    scaled,
    shl,
    ult,
    unchanged,
)
from first_max_machine import bv, eq, join
from prefill_machine import Stack, minus, narrow, plus, rd, widen

PAIR_RET = 0xB3BD5C
COMPARE = 0xB3BD20
DONE = 0xB3BDA0
INSERT = 0xB3BDA8
NO_MERGE = 0xB3BE78
FILL = join(VALID, le(bv(2), L), le(L, N))


def round_frame(t):
    return join(
        persistent(t),
        eq(t.read(Stack(56), 64), plus(L, -3)),
        eq(t.read(Stack(64), 64), minus(N, L)),
        eq(t.read(Stack(72), 64), L),
    )


def scan(program, origin):
    g = {}
    t = active(origin)
    h = t.walk({WALK})
    fixed = {20: SC, 21: plus(SC, -1), 24: plus(L, -1), 25: bv(MERGES)}
    put_cut(
        g,
        "round_start",
        h,
        FILL,
        state=regs(
            h,
            fixed
            | {22: plus(S, 4), 23: bv(0), 26: bv(0), 27: bv(0), 28: bv(0xFFFFFFFF)},
        ),
        frame=round_frame(h),
        external=unchanged(h),
    )
    j = "j"
    at = "best_at"
    best = "best_rank"
    token = "best_token"
    rec = "record"
    h = h.at(WALK)
    h.x[22] = scaled(S, plus(j, 1))
    h.x[23] = widen(narrow(token, 32), 32)
    h.x[26] = at
    h.x[27] = j
    h.x[28] = widen(narrow(best, 32), 32)
    pre = join(FILL, ult(j, plus(L, -1)))
    q = h.walk({PAIR})
    put_cut(
        g,
        "adjacent_pair_call",
        q,
        pre,
        args=regs(
            q,
            {
                0: bv(MERGES),
                1: bv(SIZE),
                2: bv(4),
                3: widen(rd(scaled(S, j), 32), 32),
                4: widen(rd(scaled(S, plus(j, 1)), 32), 32),
                19: plus(j, 1),
                30: bv(PAIR_RET),
            },
        ),
        unchanged=regs(
            q,
            fixed
            | {22: scaled(S, plus(j, 1)), 23: h.x[23], 26: at, 27: j, 28: h.x[28]},
        ),
        frame=round_frame(q),
        external=unchanged(q),
    )
    # The real pair callee proved in bpe_pair returns through X30. Its
    # caller-saved registers may take unrelated values after a search.
    p = q.at(PAIR_RET)
    for i in range(19):
        k = f"after_pair_{i}"
        p.fresh.add(k)
        p.x[i] = k
    b_rank = narrow(best, 32)
    off = shl(rec, 4)
    ptr = add(bv(MERGES), off)
    rank = rd(plus(ptr, 8), 32)
    newtok = rd(plus(ptr, 12), 32)
    for label, taken, state, cond, new in [
        ("absent", [PAIR_RET], False, "true", False),
        ("worse", [0xB3BD80], True, ult(b_rank, rank), False),
        ("tie", [0xB3BD80], True, eq(rank, b_rank), False),
        ("improved", [0xB3BD98], True, ult(rank, b_rank), True),
    ]:
        a = p.at(PAIR_RET)
        a.x[0] = bv(int(state))
        if state:
            a.x[1] = shl(rec, 2)
        a.walk({COMPARE}, taken)
        domain = join(
            pre,
            le(rec, bv(RECORDS - 1)) if state else "true",
            cond if label in ("worse", "tie") else "true",
        )
        # A tie explicitly retains the earlier value even when the index or
        # token differs. A rank of u32::MAX cannot displace the sentinel.
        put_cut(
            g,
            "lookup_" + label,
            a,
            domain,
            cond,
            state=regs(
                a,
                fixed
                | {
                    19: plus(j, 1),
                    22: scaled(S, plus(j, 1)),
                    23: widen(newtok, 32) if new else h.x[23],
                    26: j if new else at,
                    27: j,
                    28: widen(rank, 32) if new else h.x[28],
                },
            ),
            frame=round_frame(a),
            external=unchanged(a),
        )
    a.x[23] = widen(narrow(token, 32), 32)
    a.x[26] = at
    a.x[28] = widen(b_rank, 32)
    for last in (True, False):
        q = a.at(COMPARE).walk({DONE if last else WALK}, [0xB3BD2C] if last else [])
        k = plus(j, 1)
        put_cut(
            g,
            "adjacent_" + ("last" if last else "next"),
            q,
            pre,
            eq(k, plus(L, -1)) if last else ult(k, plus(L, -1)),
            state=regs(
                q,
                fixed
                | {
                    27: k,
                    22: scaled(S, plus(k, 1)),
                    23: a.x[23],
                    26: a.x[26],
                    28: a.x[28],
                },
            ),
            frame=round_frame(q),
            rank=ult(minus(L, k), minus(L, j)),
            external=unchanged(q),
        )
    q = q.at(DONE)
    q.x[26] = at
    q.x[28] = widen(b_rank, 32)
    q.x[23] = widen(narrow(token, 32), 32)
    for nil in (True, False):
        t = q.at(DONE).walk({NO_MERGE if nil else INSERT}, [0xB3BDA4] if nil else [])
        put_cut(
            g,
            "scan_" + ("unchanged" if nil else "replace"),
            t,
            FILL,
            eq(b_rank, bv(0xFFFFFFFF, 32)) if nil else ult(b_rank, bv(0xFFFFFFFF, 32)),
            state=regs(t, fixed | {23: q.x[23], 26: at}),
            frame=round_frame(t),
            external=unchanged(t),
        )
    return g, q
