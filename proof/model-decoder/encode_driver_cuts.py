"""Loop invariants for the real normalizer, added-token and plain-piece call sites."""

from chat_format_cuts import a, bank, le, lt, same, stores, sub
from encode_machine import EncodeTrace
from first_max_machine import app, bv, eq, join
from prefill_machine import Stack, ZERO, narrow, plus, rd, widen
from text_machine import call_arguments
from text_token_table import OFFSETS, BYTES, N, SIZE

ENC, NORMAL, UTF, PIECE, BPE = 0xB3C460, 0xB3FAB0, 0xB950C0, 0xB3CFD8, 0xB3BBC4
FIRST = 151643
RESULT = Stack(88)
OUTER = {
    19: "total",
    21: "cap",
    22: "nc",
    24: "res",
    25: "out",
    26: app("bvshl", "cap", bv(2)),
    27: "norm",
    28: "sc",
    29: Stack(112),
}


def wordaddr(p, i):
    return a(p, app("bvshl", i, bv(2)))


def nz(v):
    return app("distinct", v, bv(0))


def byte(v):
    return narrow(v, 8)


def boundary(p):
    return app("not", eq(app("bvand", rd(p, 8), bv(0xC0, 8)), bv(0x80, 8)))


def driver(program):
    cases = {}
    t = EncodeTrace(program, ENC)
    t.sp = Stack(208)
    t.x[:9] = ["text", "text_n", "out", "cap", "scratch", "sc", "norm", "nc", "res"]

    def save(name, q, pre="true", guard="true", writes=(), **checks):
        if name.startswith(
            (
                "leading_",
                "lookahead_",
                "plain_probe_",
                "plain_next_",
                "plain_scan_entry_",
                "plain_before_added",
                "first_lt_sign_",
            )
        ):
            regs = [0, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29]
            if not name.startswith(("plain_scan_entry_", "plain_before_added")):
                regs.append(19)
            if name.startswith("lookahead_"):
                regs.extend([3, 8, 9])
            checks["loop_frame"] = q.preserved(regs)
        elif name == "publish_added_id":
            checks["loop_frame"] = q.preserved(
                [0, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29], [(72, 80)]
            )
        cases[name] = (
            pre,
            join(*q.conditions),
            guard,
            dict(writes=stores(q, writes), **checks),
        )

    for empty in (True, False):
        q = t.at(ENC).execute(NORMAL, [0xB3C4A0] if empty else [])
        save(
            "normalize_call_" + str(int(empty)),
            q,
            guard=eq("cap", bv(0)) if empty else nz("cap"),
            args=bank(
                q,
                {
                    0: "text",
                    1: "text_n",
                    2: "scratch",
                    3: "sc",
                    4: "norm",
                    5: "nc",
                    8: RESULT,
                    30: bv(0xB3C4DC),
                },
            ),
            original_frame=same(
                (q.sp, Stack(0)),
                (q.read(Stack(80), 64), "scratch"),
                *[
                    (q.read(Stack(112 + 8 * k), 64), f"r{r}")
                    for k, r in enumerate(
                        [29, 30, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19]
                    )
                ],
            ),
            clear=call_arguments(
                q, [] if empty else [(ZERO, ["out", bv(0), OUTER[26]])]
            ),
            retained=bank(q, {k: v for k, v in OUTER.items() if k != 19}),
        )
    # Fresh caller-saved registers on normal ABI returns; only the selected
    # branch's live discriminant/payload belongs to the returned Rust Result.
    after = q.external_return(0xB3C4DC)

    def setregs(q, regs):
        for k, v in regs.items():
            q.x[k] = v
        return q

    def init(pc, regs=None):
        q = after.at(pc)
        setregs(q, OUTER)
        return setregs(q, regs or {})

    def slot(q, off, size, v):
        q.store(Stack(off), size, v)
        q.stores.clear()

    def result(q, tag, val=None):
        slot(q, 88, 32, bv(tag, 32))
        if val is not None:
            slot(q, 96, 64, val)

    def run(q, d, taken=()):
        return q.execute(d, taken)

    def goto(pc):
        q = init(pc)
        return q

    q = goto(0xB3C4DC)
    result(q, 0, "total")
    run(q, UTF, [0xB3C4E0])
    save(
        "validate_normalized_slice",
        q,
        guard=le("total", "nc"),
        args=bank(q, {0: "norm", 1: "total", 8: RESULT, 30: bv(0xB3C518)}),
    )
    q = goto(0xB3C4DC)
    result(q, 0, "total")
    run(q, 0xB3C8DC, [0xB3C4E0, 0xB3C508])
    save("reject_normalizer_overcount", q, guard=lt("nc", "total"))

    def err(q):
        return [(plus("res", 1), 8, byte("error")), ("res", 8, bv(1, 8))]

    q = goto(0xB3C4DC)
    result(q, 1)
    slot(q, 89, 8, byte("error"))
    run(q, 0xB3C4F8)
    save("propagate_normalizer_error", q, writes=err(q), error=bank(q, {19: bv(1)}))
    q = goto(0xB3C518)
    result(q, 1)
    run(q, 0xB3C534)
    save(
        "invalid_normalized_utf8",
        q,
        writes=[(plus("res", 1), 8, bv(3, 8)), ("res", 8, bv(1, 8))],
        error=bank(q, {19: bv(1)}),
    )

    def outer_slots(q, at, used):
        for off, v in [
            (0, "norm"),
            (8, "total"),
            (16, "res"),
            (24, "norm"),
            (32, OUTER[26]),
            (40, "out"),
            (48, "nc"),
            (56, "cap"),
            (64, at),
            (72, used),
        ]:
            slot(q, off, 64, v)

    q = goto(0xB3C518)
    result(q, 0, "norm")
    slot(q, 104, 64, "total")
    zero = q.at(0xB3C518).execute(0xB3C894, [0xB3C51C, 0xB3C540])
    save(
        "empty_normalization",
        zero,
        guard=eq("total", bv(0)),
        count=same((zero.read(Stack(72), 64), bv(0))),
    )
    run(q, 0xB3C560, [0xB3C51C])
    save(
        "first_nonempty_segment",
        q,
        guard=nz("total"),
        reg=bank(q, {0: "norm", 3: bv(0), 19: "total"}),
        state=same(
            *[
                (q.read(Stack(off), 64), v)
                for off, v in [
                    (0, "norm"),
                    (8, "total"),
                    (16, "res"),
                    (24, "norm"),
                    (32, OUTER[26]),
                    (40, "out"),
                    (48, "nc"),
                    (56, "cap"),
                    (72, bv(0)),
                ]
            ]
        ),
    )
    at, used = "at", "used"
    rem = sub("total", at)
    ptr = a("norm", at)
    inv = join(lt(at, "total"), le(used, "cap"))
    for initial in (True, False):
        q = init(0xB3C560, {0: "norm", 3: at})
        outer_slots(q, at, used)
        run(q, 0xB3C5A8, [0xB3C564] if initial else [])
        save(
            "segment_header_" + str(int(initial)),
            q,
            inv,
            eq(at, bv(0)) if initial else join(nz(at), boundary(ptr)),
            reg=bank(
                q,
                {
                    23: ptr,
                    19: rem,
                    17: bv(FIRST),
                    0: bv(SIZE),
                    18: bv(OFFSETS),
                    8: widen(rd(ptr, 8), 8),
                },
            ),
            cursor=same((q.read(Stack(64), 64), at)),
        )

    def seg(pc, extra=None):
        q = init(
            pc,
            {0: bv(SIZE), 17: bv(FIRST), 18: bv(OFFSETS), 19: rem, 23: ptr}
            | (extra or {}),
        )
        outer_slots(q, at, used)
        return q

    for yes in (False, True):
        q = seg(0xB3C5A8, {8: widen(rd(ptr, 8), 8)})
        run(q, 0xB3C5CC if yes else 0xB3C654, [] if yes else [0xB3C5AC])
        prefix = eq(rd(ptr, 8), bv(60, 8))
        save(
            "first_lt_sign_" + str(int(yes)),
            q,
            inv,
            prefix if yes else app("not", prefix),
            index=bank(q, {8: bv(FIRST)}) if yes else "true",
        )

    # The compiler inlines two copies of added_search/starts_with. The second
    # probes each subsequent '<' in the prospective ordinary-text segment.
    i, j, idn = "i", "j", "idn"
    for nested in (False, True):
        prefix = "lookahead_" if nested else "leading_"

        def name(s):
            return prefix + s

        pos = a(ptr, i) if nested else ptr
        nr = sub(rem, i) if nested else rem
        dom = join(inv, lt(i, rem), nz(i)) if nested else inv
        ir = 10 if nested else 8
        other = {3: i, 8: pos, 9: nr} if nested else {}

        def scan(pc, regs=None):
            return seg(pc, other | {ir: idn} | (regs or {}))

        loaddr = wordaddr(bv(OFFSETS), idn)
        lo, hi = rd(loaddr, 32), rd(plus(loaddr, 4), 32)
        length = widen(sub(hi, lo), 32)
        token = a(bv(BYTES), widen(lo, 32))
        good = join(
            dom,
            le(bv(FIRST), idn),
            lt(idn, bv(N)),
            app("bvult", lo, hi),
            app("bvule", hi, bv(SIZE, 32)),
        )
        head, retry, loop, next_pc, match = (
            (0xB3C6A0, 0xB3C690, 0xB3C6D8, 0xB3C664, 0xB3C708)
            if nested
            else (0xB3C5CC, 0xB3C5BC, 0xB3C604, 0xB3C654, 0xB3C630)
        )
        brshort, brneq, brmore, brend, brbad = (
            (0xB3C6C0, 0xB3C6E4, 0xB3C6F0, 0xB3C6F8, 0xB3C704)
            if nested
            else (0xB3C5EC, 0xB3C610, 0xB3C618, 0xB3C620, 0xB3C62C)
        )
        q = scan(head)
        run(q, retry, [brshort])
        save(name("candidate_too_long"), q, good, lt(nr, length))
        q = scan(head)
        run(q, loop)
        regs = (
            {14: ptr, 12: token, 13: length, 11: length}
            if nested
            else {12: ptr, 10: token, 11: length, 9: length}
        )
        save(name("candidate_load"), q, good, le(length, nr), reg=bank(q, regs))
        cr, tr, count, original = (14, 12, 13, 11) if nested else (12, 10, 11, 9)
        regs = {cr: a(ptr, j), tr: a(token, j), count: sub(length, j), original: length}
        char = eq(rd(a(pos, j), 8), rd(a(token, j), 8))
        d = join(good, le(length, nr), lt(j, length))
        q = scan(loop, regs)
        run(q, retry, [brneq])
        save(name("mismatch"), q, d, app("not", char))
        q = scan(loop, regs)
        run(q, loop, [brmore])
        save(
            name("compare_next_byte"),
            q,
            d,
            join(char, lt(plus(j, 1), length)),
            reg=bank(
                q,
                {
                    cr: a(ptr, plus(j, 1)),
                    tr: a(token, plus(j, 1)),
                    count: sub(length, plus(j, 1)),
                },
            ),
        )
        for tag, end, takes, pred in [
            ("exact", match, [brend], eq(length, nr)),
            ("boundary", match, [], join(lt(length, nr), boundary(a(pos, length)))),
            (
                "continuation",
                retry,
                [brbad],
                join(lt(length, nr), app("not", boundary(a(pos, length)))),
            ),
        ]:
            q = scan(loop, regs)
            run(q, end, takes)
            save(
                name("match_" + tag),
                q,
                d,
                join(char, eq(plus(j, 1), length), pred),
                span=bank(
                    q,
                    {ir: idn, original: length}
                    if tag != "continuation" and not nested
                    else {ir: idn},
                ),
            )
        for last in (False, True):
            q = scan(retry)
            run(q, next_pc if last else head, [retry + 12] if last else [])
            save(
                name("last_candidate" if last else "next_candidate"),
                q,
                join(dom, le(bv(FIRST), idn), lt(idn, bv(N))),
                eq(plus(idn, 1), bv(N)) if last else lt(plus(idn, 1), bv(N)),
                reg=bank(q, {ir: plus(idn, 1)}),
            )
    q = seg(0xB3C630, {8: idn, 9: "span"})
    run(q, 0xB3C7D0)
    save(
        "publish_added_id",
        q,
        inv,
        lt(used, "cap"),
        writes=[(wordaddr("out", used), 32, narrow(idn, 32))],
        count=same((q.read(Stack(72), 64), plus(used, 1))),
        advance=bank(q, {9: "span"}),
    )
    q = seg(0xB3C630)
    run(q, 0xB3C904, [0xB3C638])
    save(
        "added_output_full",
        q,
        inv,
        eq(used, "cap"),
        writes=[(plus("res", 1), 8, bv(2, 8)), ("res", 8, bv(1, 8))],
        error=bank(q, {19: bv(1)}),
    )
    for singleton in (True, False):
        q = seg(0xB3C654)
        run(q, 0xB3C71C if singleton else 0xB3C670, [0xB3C658] if singleton else [])
        save(
            "plain_scan_entry_" + str(int(singleton)),
            q,
            inv,
            eq(rem, bv(1)) if singleton else lt(bv(1), rem),
            reg=bank(q, {19: bv(1)} if singleton else {3: bv(1)}),
        )
    for hit in (False, True):
        q = seg(0xB3C670, {3: i})
        run(q, 0xB3C6A0 if hit else 0xB3C664, [] if hit else [0xB3C67C])
        less = eq(rd(a(ptr, i), 8), bv(60, 8))
        save(
            "plain_probe_" + str(int(hit)),
            q,
            join(inv, lt(i, rem), nz(i)),
            less if hit else app("not", less),
            reg=bank(
                q, {8: a(ptr, i), 9: sub(rem, i), 10: bv(FIRST)} if hit else {3: i}
            ),
        )
    for end in (False, True):
        q = seg(0xB3C664, {3: i})
        run(q, 0xB3C71C if end else 0xB3C670, [0xB3C66C] if end else [])
        save(
            "plain_next_" + str(int(end)),
            q,
            join(inv, lt(i, rem), nz(i)),
            eq(plus(i, 1), rem) if end else lt(plus(i, 1), rem),
            regs=bank(q, {3: plus(i, 1), 19: rem}),
        )
    q = seg(0xB3C708, {3: i})
    run(q, 0xB3C71C)
    save("plain_before_added", q, join(inv, lt(i, rem), nz(i)), reg=bank(q, {19: i}))
    return cases, init, seg, outer_slots
