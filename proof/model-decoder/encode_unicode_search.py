"""Inductive linked lookup of a code point in each pinned scalar or interval table."""

from chat_format_cuts import a, bank, le, lt, same, stores, sub
from encode_machine import EncodeTrace
from first_max_machine import app, bv, eq, join
from prefill_machine import Stack, narrow, plus, rd


def search(p, name, addr, size, stride, interval):
    cut = {}
    start, loop = (0xB3C28C, 0xB3C2B4) if interval else (0xB3C17C, 0xB3C1C4)

    def save(tag, q, pre, guard="true", **goals):
        cut[name + "_" + tag] = (
            pre,
            join(*q.conditions),
            guard,
            dict(writes=stores(q, []), **goals),
        )

    n = size // (stride * 4)
    t = EncodeTrace(p, start)
    t.sp = Stack(16)
    args = (
        [bv(addr), bv(size), "cp"]
        if interval
        else [bv(addr), bv(size), bv(stride), "cp"]
    )
    t.x[: len(args)] = args
    t.execute(loop, [] if interval else [0xB3C190])
    lr, hr = (15, 12) if interval else (14, 15)
    fixed = (
        {0: bv(addr), 1: bv(size), 2: "cp", 13: bv(5)}
        if interval
        else {0: bv(1), 1: bv(size), 2: bv(stride), 3: "cp", 8: bv(addr)}
    )
    save("entry", t, "true", state=bank(t, fixed | {lr: bv(0), hr: bv(n)}))
    lo, hi = "lo", "hi"
    t.x[lr] = lo
    t.x[hr] = hi
    pre = join(lt(lo, hi), le(hi, bv(n)))
    mid = a(lo, app("bvlshr", sub(hi, lo), bv(1)))
    off = (
        app("bvshl", mid, bv(3))
        if interval
        else app("bvshl", app("bvmul", mid, bv(stride)), bv(2))
    )

    # A row offset has its bottom 2 (scalar) or 3 (range) bits clear.
    # Keep the native bitwise address form for UF congruence, and check its
    # natural byte-index interpretation separately below.
    def location(i):
        return a(bv(addr), app("bvor", off, bv(i))) if i else a(bv(addr), off)

    def record_word(j):
        return app("concat", *(rd(location(i), 8) for i in reversed(range(j, j + 4))))

    cp = narrow("cp", 32)
    left = record_word(0)
    right = record_word(4) if interval else left
    address_law = join(
        *(
            eq(location(i), plus(a(bv(addr), off), i))
            for i in range(8 if interval else 4)
        )
    )

    def restore(q):
        return same(
            (q.sp, Stack(16)),
            (q.ret, "r30"),
            *[(q.x[i], f"r{i}") for i in range(19, 31)],
        )

    low = app("bvult", cp, left)
    high = join(app("bvuge", cp, left), app("bvugt", cp, right))
    found = join(app("bvuge", cp, left), app("bvule", cp, right))
    local = (
        ([0xB3C30C], [], 0xB3C2B0) if interval else ([0xB3C228], [0xB3C220], 0xB3C1C0)
    )
    for side, condition, branches, nextlo, nexthi in [
        ("lower", low, local[0], lo, mid),
        ("higher", high, local[1], plus(mid, 1), hi),
    ]:
        for more in (False, True):
            q = t.at(loop).execute(
                loop if more else None, branches + ([] if more else [local[2]])
            )
            guard = join(condition, lt(nextlo, nexthi) if more else eq(nextlo, nexthi))
            goals = {
                "table_read_bounds": le(plus(off, 7 if interval else 3), bv(size - 1))
            }
            if more:
                goals.update(
                    state=bank(q, fixed | {lr: nextlo, hr: nexthi}),
                    decreasing=lt(sub(nexthi, nextlo), sub(hi, lo)),
                )
            else:
                goals.update(result=bank(q, {0: bv(0)}), returned=restore(q))
            save(side + ("_continue" if more else "_absent"), q, pre, guard, **goals)
    q = t.at(loop).execute(None, [0xB3C360] if interval else [])
    save(
        "found",
        q,
        pre,
        found,
        result=bank(
            q, {0: bv(1)} if interval else {0: bv(1), 1: app("bvmul", mid, bv(stride))}
        ),
        returned=restore(q),
        table_read_bounds=le(plus(off, stride * 4 - 1), bv(size - 1)),
        address_law=address_law,
    )
    return cut
