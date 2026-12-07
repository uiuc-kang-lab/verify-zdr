"""Piece selection, remaining-slice BPE ABI, progress, publication and three clear calls."""

from chat_format_cuts import a, bank, le, lt, same, stores, sub
from encode_driver_cuts import BPE, PIECE, RESULT, OUTER, boundary, driver, nz, wordaddr
from first_max_machine import app, bv, eq, join
from prefill_machine import Stack, ZERO, narrow, plus
from text_machine import call_arguments


def all_cuts(p):
    cases, init, seg, outer_slots = driver(p)

    def save(label, q, pre="true", guard="true", writes=(), **goal):
        if label.startswith("piece_slice_"):
            goal["loop_frame"] = q.preserved([19, 21, 23, 24, 25, 26, 28, 29])
        elif label in ("bpe_slice_call", "piece_overcount_trap", "plain_backedge"):
            goal["loop_frame"] = q.preserved([19, 23, 24, 25, 28, 29])
        elif label == "complete_plain_segment":
            goal["saved_frame"] = q.preserved([19, 23, 29], [(72, 80)])
        elif label.startswith("segment_next_"):
            goal["saved_frame"] = q.preserved([21, 22, 24, 25, 26, 27, 28, 29])
        cases[label] = (
            pre,
            join(*q.conditions),
            guard,
            dict(writes=stores(q, writes), **goal),
        )

    at, used, span, i, m, k, n = "at", "used", "span", "i", "inner", "piece", "count"
    ptr = a("norm", at)
    cap = sub("cap", used)
    out = wordaddr("out", used)
    left = sub(span, i)
    cursor = a(ptr, i)
    room = sub(cap, m)
    inv = join(lt(at, "total"), le(span, sub("total", at)), nz(span), le(used, "cap"))
    inner = join(inv, lt(i, span), le(m, cap))

    def plain(pc, regs=None):
        q = seg(
            pc,
            {
                19: span,
                21: i,
                22: left,
                23: ptr,
                24: "sc",
                25: out,
                26: m,
                27: cursor,
                28: cap,
            }
            | (regs or {}),
        )
        return q

    q = seg(0xB3C71C, {19: span})
    q.execute(0xB3C738)
    save(
        "open_plain_segment",
        q,
        inv,
        regs=bank(
            q, {19: span, 21: bv(0), 23: ptr, 24: "sc", 25: out, 26: bv(0), 28: cap}
        ),
    )
    for first in (True, False):
        q = plain(0xB3C738)
        q.execute(PIECE, [0xB3C740] if first else [])
        save(
            "piece_slice_" + str(int(first)),
            q,
            inner,
            eq(i, bv(0)) if first else join(nz(i), boundary(cursor)),
            abi=bank(q, {0: cursor, 1: left, 30: bv(0xB3C764)}),
        )
    q = plain(0xB3C764, {0: k})
    q.execute(BPE)
    save(
        "bpe_slice_call",
        q,
        inner,
        le(k, left),
        args=bank(
            q,
            {
                0: cursor,
                1: k,
                2: "scratch",
                3: "sc",
                4: wordaddr("out", a(used, m)),
                5: room,
                8: RESULT,
                20: k,
                30: bv(0xB3C794),
            },
        ),
    )
    q = plain(0xB3C764, {0: k})
    q.execute(0xB3C8AC, [0xB3C774])
    save("piece_overcount_trap", q, inner, lt(left, k))

    def returned(tag):
        q = plain(0xB3C794, {20: k})
        q.store(RESULT, 8, bv(tag, 8))
        q.store(Stack(96), 64, n)
        q.store(Stack(89), 8, narrow("error", 8))
        q.stores.clear()
        return q

    admissible = join(inner, nz(k), le(k, left), le(n, room))
    q = returned(1)
    q.execute(0xB3C828, [0xB3C798])
    save(
        "bpe_error",
        q,
        inner,
        writes=[(plus("res", 1), 8, narrow("error", 8)), ("res", 8, bv(1, 8))],
        outer=bank(q, OUTER | {19: bv(1)}),
    )
    q = returned(0)
    q.execute(0xB3C738, [0xB3C7AC])
    save(
        "plain_backedge",
        q,
        admissible,
        lt(k, left),
        regs=bank(
            q, {19: span, 21: a(i, k), 23: ptr, 24: "sc", 25: out, 26: a(m, n), 28: cap}
        ),
        decreasing=lt(sub(span, a(i, k)), left),
        within_output=le(a(m, n), cap),
    )
    q = returned(0)
    q.execute(0xB3C7D0)
    save(
        "complete_plain_segment",
        q,
        admissible,
        eq(k, left),
        regs=bank(q, OUTER | {19: span, 9: span}),
        count=same((q.read(Stack(72), 64), a(used, a(m, n)))),
    )
    for final in (False, True):
        q = seg(0xB3C7D0, {9: span})
        q.execute(0xB3C894 if final else 0xB3C560, [] if final else [0xB3C7E0])
        save(
            "segment_next_" + str(int(final)),
            q,
            inv,
            eq(span, sub("total", at)) if final else lt(span, sub("total", at)),
            regs=bank(q, {0: "norm", 3: a(at, span), 19: "total"}),
            decreasing=lt(sub("total", a(at, span)), sub("total", at)),
        )
    q = seg(0xB3C894)
    q.execute(0xB3C8A4)
    save(
        "return_token_count",
        q,
        le(used, "cap"),
        writes=[(plus("res", 8), 64, used), ("res", 8, bv(0, 8))],
        ok=bank(q, {19: bv(0)}),
    )
    # Step every short-circuit choice through the physical epilogue, including
    # zero-length slices. Each call treats all ABI volatile registers as fresh.
    for error in (False, True):
        for sw in (False, True):
            for nb in (False, True):
                for ow in (False, True):
                    q = init(0xB3C82C if sw else 0xB3C83C, {19: bv(int(error))})
                    take = ([0xB3C83C] if not nb else []) + (
                        [0xB3C85C] if not error or not ow else []
                    )
                    q.execute(None, take)
                    targets = []
                    if sw:
                        targets.append(
                            (ZERO, ["scratch", bv(0), app("bvshl", "sc", bv(2))])
                        )
                    if nb:
                        targets.append((ZERO, ["norm", bv(0), "nc"]))
                    if error and ow:
                        targets.append((ZERO, ["out", bv(0), OUTER[26]]))
                    pre = join(
                        *[
                            nz(s) if has else eq(s, bv(0))
                            for s, has in [("sc", sw), ("nc", nb), ("cap", ow)]
                        ]
                    )
                    save(
                        f"cleanup_{int(error)}_{int(sw)}_{int(nb)}_{int(ow)}",
                        q,
                        pre,
                        clears=call_arguments(q, targets),
                        restore=same(
                            (q.sp, Stack(208)),
                            (q.ret, "r30"),
                            *[(q.x[z], f"r{z}") for z in range(19, 31)],
                        ),
                    )
    for site, taken in [
        (0xB3C4F8, True),
        (0xB3C534, True),
        (0xB3C828, False),
        (0xB3C8A4, True),
        (0xB3C904, True),
    ]:
        for sw in (True, False):
            q = init(site)
            q.execute(0xB3C82C if sw else 0xB3C83C, [site] if taken == sw else [])
            save(
                f"select_scratch_clear_{site:x}_{int(sw)}",
                q,
                guard=nz("sc") if sw else eq("sc", bv(0)),
            )
    return cases
