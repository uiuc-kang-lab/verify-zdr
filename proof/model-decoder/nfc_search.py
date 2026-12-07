"""The linked stride-three binary search and its final partial table read."""

from bpe_machine import PAIR, Native, add, le, regs, saved, shr, ult
from bpe_pair import word
from first_max_machine import app, bv, eq, join
from nfc_compose import COMPS
from nfc_machine import loads
from prefill_machine import Stack, minus, narrow, plus
from text_machine import store_list


def search(p, c):
    rows = 940
    size = rows * 12
    q = Native(p, PAIR)
    q.sp = Stack(16)
    q.x[:5] = [bv(COMPS), bv(size), bv(3), "left", "right"]
    h = q.walk({0xB3C00C}, [0xB3BFD8])
    base = {0: bv(1), 1: bv(size), 2: bv(3), 3: "left", 4: "right", 9: bv(COMPS)}
    c.case(
        "pair_entry",
        h,
        "true",
        "true",
        regs(h, base | {18: bv(0), 5: bv(rows)}),
        loads(h, []),
        store_list(h, []),
    )
    h = h.at(0xB3C00C)
    h.x[18] = "lo"
    h.x[5] = "hi"
    mid = add("lo", shr(minus("hi", "lo"), 1))
    index = app("bvmul", mid, bv(3))
    off = app("bvshl", index, bv(2))
    a = add(bv(COMPS), off)
    l, r = word(a), word(plus(a, 4))
    left, right = narrow("left", 32), narrow("right", 32)
    pre = join(ult("lo", "hi"), le("hi", bv(rows)))
    for label, take, guard, below, k in [
        ("left_low", [0xB3C098], ult(l, left), True, 4),
        ("left_high", [0xB3C09C, 0xB3C0D8], ult(left, l), False, 4),
        ("right_low", [0xB3C0C0], join(eq(l, left), ult(r, right)), True, 8),
        ("right_high", [0xB3C0C8], join(eq(l, left), ult(right, r)), False, 8),
    ]:
        lo, hi = (plus(mid, 1), "hi") if below else ("lo", mid)
        for again in (False, True):
            q = h.at(0xB3C00C)
            q.walk({0xB3C00C if again else None}, take + ([] if again else [0xB3C008]))
            live = (
                join(
                    regs(q, base | {18: lo, 5: hi}),
                    ult(minus(hi, lo), minus("hi", "lo")),
                )
                if again
                else join(saved(q, 16), regs(q, {0: bv(0)}))
            )
            c.case(
                "pair_" + label + ("_again" if again else "_miss"),
                q,
                pre,
                join(guard, ult(lo, hi) if again else eq(lo, hi)),
                live,
                store_list(q, []),
                loads(q, [(plus(a, j), 8) for j in range(k)]),
            )
    q = h.at(0xB3C00C)
    q.walk({None})
    c.case(
        "pair_match",
        q,
        pre,
        join(eq(l, left), eq(r, right)),
        regs(q, {0: bv(1), 1: index}),
        saved(q, 16),
        store_list(q, []),
        loads(q, [(plus(a, j), 8) for j in range(8)]),
        le(plus(off, 11), bv(size - 1)),
    )
