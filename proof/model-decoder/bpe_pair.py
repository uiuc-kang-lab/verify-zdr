"""Match every iteration of the real pair search and every rank comparison to the source."""

from bpe_machine import (
    MERGES,
    PAIR,
    RECORDS,
    SIZE,
    Native,
    add,
    le,
    put_cut,
    regs,
    saved,
    shl,
    shr,
    ult,
    unchanged,
)
from first_max_machine import app, bv, eq, join
from prefill_machine import Stack, bits, minus, narrow, plus, rd


def word(addr):
    v = rd(plus(addr, 3), 8)
    for j in (2, 1, 0):
        v = app("concat", v, rd(plus(addr, j), 8))
    return v


def pairs(program):
    out = {}
    t = Native(program, PAIR)
    t.sp = Stack(16)
    t.x[:5] = [bv(MERGES), bv(SIZE), bv(4), "left", "right"]
    h = t.walk({0xB3C00C}, [0xB3BFD8])
    common = {0: bv(1), 1: bv(SIZE), 2: bv(4), 3: "left", 4: "right", 9: bv(MERGES)}
    put_cut(
        out,
        "pair_entry",
        h,
        state=regs(h, common | {18: bv(0), 5: bv(RECORDS)}),
        caller_writes=unchanged(h),
        frame=join(
            eq(bits(h.x[29]), bits(Stack(0))),
            eq(h.read(Stack(0), 64), "r29"),
            eq(h.read(Stack(8), 64), "r30"),
        ),
    )
    lo, hi = "low", "high"
    h = h.at(0xB3C00C)
    h.x[18] = lo
    h.x[5] = hi
    pre = join(ult(lo, hi), le(hi, bv(RECORDS)))
    mid = add(lo, shr(minus(hi, lo), 1))
    off = shl(mid, 4)
    ptr = add(bv(MERGES), off)
    left, right = word(ptr), word(plus(ptr, 4))
    L, R = narrow("left", 32), narrow("right", 32)
    # After any trial only one half remains, or the exact matching index
    # returns. The failure payload register X1 has no Option value.
    variants = [
        ("left_low", [0xB3C098], ult(left, L), True),
        ("left_high", [0xB3C09C, 0xB3C0D8], ult(L, left), False),
        ("right_low", [0xB3C0C0], join(eq(left, L), ult(right, R)), True),
        ("right_high", [0xB3C0C8], join(eq(left, L), ult(R, right)), False),
    ]
    for name, branch, compare, below in variants:
        low, high = (plus(mid, 1), hi) if below else (lo, mid)
        for again in (False, True):
            q = h.at(0xB3C00C).walk(
                {0xB3C00C if again else None}, branch + ([] if again else [0xB3C008])
            )
            guard = join(compare, ult(low, high) if again else eq(low, high))
            goals = {
                "bounded_table": le(plus(off, 7), bv(SIZE - 1)),
                "caller_writes": unchanged(q),
            }
            if again:
                goals.update(
                    state=regs(q, common | {18: low, 5: high}),
                    rank=ult(minus(high, low), minus(hi, lo)),
                )
            else:
                goals.update(none=eq(q.x[0], bv(0)), return_abi=saved(q, 16))
            put_cut(
                out,
                "pair_" + name + ("_continue" if again else "_none"),
                q,
                pre,
                guard,
                **goals,
            )
    q = h.at(0xB3C00C).walk({None})
    put_cut(
        out,
        "pair_match",
        q,
        pre,
        join(eq(left, L), eq(right, R)),
        some=regs(q, {0: bv(1), 1: shl(mid, 2)}),
        return_abi=saved(q, 16),
        in_range=join(le(lo, mid), ult(mid, hi), le(plus(off, 15), bv(SIZE - 1))),
        caller_writes=unchanged(q),
    )
    return out
