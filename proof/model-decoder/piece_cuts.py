"""Inductive scalar, byte-offset and lookahead invariants of the selected piece_len."""

from chat_format_cuts import a, bank, le, lt, same, stores, sub
from first_max_machine import app, bv, eq, join
from piece_machine import (
    AT,
    PIECE,
    PieceTrace,
    category,
    choice,
    disj,
    fits,
    leaves,
    newline,
    scalar,
    zero,
)
from prefill_machine import Stack, bits, narrow, plus

LET, NUM, SPACE = 0x9404D4, 0x941A4C, 0x9419FC
BEGIN, LHEAD, LEND = 0xB3D224, 0xB3D258, 0xB3D320
PHEAD, PEND = 0xB3D388, 0xB3D454
NHEAD, WHEAD, WEND, RET = 0xB3D47C, 0xB3D5B4, 0xB3D704, 0xB3D72C


def source_width(c):
    return choice(
        lt(c, bv(128)),
        bv(1),
        choice(lt(c, bv(2048)), bv(2), choice(lt(c, bv(65536)), bv(3), bv(4))),
    )


def lower(c):
    return choice(join(le(bv(65), c), le(c, bv(90))), plus(c, 32), c)


def byte_domain(p, c, w):
    decoded, width, valid = scalar(p)
    return join(valid, eq(c, decoded), eq(w, width))


def groups(program, helper):
    out = {}

    def group(name, t, stop, pre, post, reads=None, reg=()):
        incoming_sp = t.sp
        incoming_stack = t.stack.copy()
        all_states = leaves(t, stop)
        obligations = []
        for q in all_states:
            # Only stack bookkeeping and read-only table/helper subcalls occur
            # on this function. Imported callees obey the ordinary ARM64 ABI.
            common = [stores(q, []), *q.trusted_calls]
            if name != "public_entry" and name != "caller_return":
                common.append(same((q.sp, incoming_sp)))
                wanted = incoming_stack.copy()
                if name == "letter_scan_entry":
                    wanted[8, 64] = "len"
                common.append(
                    "false"
                    if q.stack.keys() != wanted.keys()
                    else same(*[(q.stack[k], v) for k, v in wanted.items()])
                )
            if reads is None:
                common.append("true" if not q.loads else "false")
            if reads is not None:
                ptr, size = reads
                common.extend(
                    lt(sub(bits(p), ptr), size) if w == 8 else "false"
                    for p, w in q.loads
                )
            common.extend(same((q.x[i], t.entry_x[i])) for i in reg)
            obligations.append(
                (join(*q.conditions), join(*common, post(q)), tuple(q.visited))
            )
        out[name] = (pre, obligations)

    endp = a("base", "len")
    ptr = a("base", "off")
    c, w, first = "ch", "width", "first"
    cnt, skip, off = "idx", "skip", "off"
    c32 = narrow(c, 32)
    f32 = narrow(first, 32)
    nextoff = a(off, w)
    nextcnt = plus(cnt, 1)
    last = eq(nextoff, "len")
    bounded = join(lt(bv(0), "len"), le("len", bv(131072)))
    live = join(
        bounded,
        lt(off, "len"),
        le(w, sub("len", off)),
        le(cnt, off),
        byte_domain(ptr, c, w),
    )
    fvalid = join(le(first, bv(0x10FFFF)), app("not", fits(f32, 0xD800, 0xDFFF)))

    def init(prog, pc, regs, frame=False):
        if frame:
            t = pro.at(pc)
        else:
            t = PieceTrace(prog, pc)
        for i, v in regs.items():
            t.x[i] = v
        t.entry_x = t.x.copy()
        return t

    pro = PieceTrace(program, PIECE)
    pro.sp = Stack(112)
    pro.x[:2] = ["base", "len"]
    while pro.pc != 0xB3CFF8:
        pro.op()

    # Every cut reuses the actually saved entry register bank. The existing
    # inner-stack slot at +8 contains the original slice length after BEGIN.
    def state(pc, regs, spill=True):
        t = init(program, pc, regs, True)
        if spill:
            t.store(Stack(8), 64, "len")
            t.stores.clear()
        return t

    def lookup(g, cp):
        return category(g, narrow(cp, 32))

    for a0, pc, end in [(True, AT, 0xB3CF34), (False, 0xB3CF34, 0xB3CF64)]:
        for_copy = {0: "base", 1: "len"} if a0 else {10: ptr, 8: endp}
        p = "base" if a0 else ptr
        pos = bv(0) if a0 else off
        dom = join(
            bounded, lt(pos, "len"), le(w, sub("len", pos)), byte_domain(p, c, w)
        )
        q = init(helper, pc, for_copy)
        newptr = a(p, w)
        done = eq(a(pos, w), "len")

        def goal(t, done=done, newptr=newptr, end=end, a0=a0):
            if t.pc is None:
                return join(done, bank(t, {0: bv(0xFFFFFFFF)}), same((t.ret, "r30")))
            return join(app("not", done), bank(t, {(10 if a0 else 9): newptr, 8: endp}))

        group(
            "third_skip_" + ("first" if a0 else "second"),
            q,
            {None, end},
            dom,
            goal,
            (p, w),
            range(19, 31),
        )
    q = init(helper, 0xB3CF64, {9: ptr})
    group(
        "third_value",
        q,
        {None},
        live,
        lambda t: join(bank(t, {0: c}), same((t.ret, "r30"))),
        (ptr, w),
        range(19, 31),
    )
    # Public entry's saved frame and empty-input panic from unwrap.
    q = init(program, PIECE, {0: "base", 1: "len"})
    q.sp = Stack(112)

    def entry(t):
        vals = [29, 30, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19]
        return join(
            same(
                (t.sp, Stack(0)),
                (t.x[29], Stack(16)),
                *[(t.read(Stack(16 + 8 * i), 64), f"r{j}") for i, j in enumerate(vals)],
            ),
            eq("len", bv(0)) if t.pc == 0xB3D750 else app("distinct", "len", bv(0)),
        )

    group("public_entry", q, {0xB3CFFC, 0xB3D750}, "true", entry)
    # Decode the first scalar and select newline/apostrophe/ordinary paths.
    q = state(0xB3CFFC, {0: "base", 1: "len"}, False)

    def entry_class(t):
        regs = bank(t, {20: "base", 21: c, 26: endp, 25: bv(0), 1: "len"})
        if t.pc == BEGIN:
            return join(regs, newline(c))
        apos = eq(c, bv(39))
        follow = lt(bv(1), "len")
        if t.pc == 0xB3D040:
            return join(regs, apos, follow, bank(t, {8: plus("base", 1)}))
        return join(regs, app("not", newline(c)), app("not", join(apos, follow)))

    group(
        "first_scalar",
        q,
        {BEGIN, 0xB3D040, 0xB3D1E4},
        join(bounded, byte_domain("base", c, w), le(w, "len")),
        entry_class,
        ("base", w),
    )
    p = plus("base", 1)
    q = state(0xB3D040, {8: p, 20: "base", 1: "len", 21: bv(39), 26: endp}, False)
    group(
        "second_scalar",
        q,
        {0xB3D148},
        join(byte_domain(p, c, w), lt(bv(1), "len"), le(w, sub("len", bv(1)))),
        lambda t: bank(t, {9: c}),
        (p, w),
        (1, 20, 21, 26),
    )
    folded_second = lower(c)
    q = state(0xB3D148, {9: c, 20: "base", 1: "len", 21: bv(39), 26: endp}, False)
    small = disj(*(eq(folded_second, bv(ord(x))) for x in "stmd"), eq(c, bv(0x17F)))
    group(
        "short_contraction",
        q,
        {RET, 0xB3D198},
        join(le(c, bv(0x10FFFF)), app("not", fits(c32, 0xD800, 0xDFFF))),
        lambda t: join(small, bank(t, {22: plus(source_width(c), 1)}))
        if t.pc == RET
        else join(app("not", small), bank(t, {19: folded_second})),
        reg=(1, 20, 21, 26),
    )
    q = state(
        0xB3D198, {1: "len", 19: folded_second, 20: "base", 21: bv(39), 26: endp}, False
    )
    third = lower("third")
    triple = disj(
        join(
            disj(eq(folded_second, bv(114)), eq(folded_second, bv(118))),
            eq(third, bv(101)),
        ),
        join(eq(folded_second, bv(108)), eq(third, bv(108))),
    )
    group(
        "long_contraction",
        q,
        {RET, 0xB3D1E4},
        join(
            le(c, bv(0x10FFFF)),
            disj(eq("third", bv(0xFFFFFFFF)), le("third", bv(0x10FFFF))),
        ),
        lambda t: join(triple, bank(t, {22: bv(3)}))
        if t.pc == RET
        else join(app("not", triple), bank(t, {1: "len"})),
        reg=(20, 21, 26),
    )
    q = state(0xB3D1E4, {1: "len", 20: "base", 21: first, 26: endp}, False)
    allowed = app("not", disj(lookup("letter", first), lookup("number", first)))
    group(
        "optional_letter_prefix",
        q,
        {BEGIN},
        fvalid,
        lambda t: bank(t, {1: "len", 25: choice(allowed, bv(1), bv(0))}),
        reg=(20, 21, 26),
    )
    q = state(BEGIN, {1: "len", 20: "base", 21: first, 25: skip, 26: endp}, False)
    group(
        "letter_scan_entry",
        q,
        {LHEAD},
        le(skip, bv(1)),
        lambda t: join(
            bank(t, {19: "base", 22: bv(0), 23: bv(LET), 27: bv(0), 28: bv(3)}),
            same((t.read(Stack(8), 64), "len")),
        ),
        reg=(20, 21, 25, 26),
    )
    base = {19: ptr, 20: "base", 21: first, 25: skip, 26: endp, 27: cnt}
    q = state(LHEAD, base | {22: off, 23: bv(LET), 28: bv(3)})
    accept = disj(lt(cnt, skip), lookup("letter", c))

    def letter_step(t):
        again = join(accept, app("not", last))
        return join(
            again if t.pc == LHEAD else app("not", again),
            bank(
                t,
                {
                    19: a(ptr, w),
                    22: choice(accept, nextoff, off),
                    27: choice(accept, nextcnt, cnt),
                },
            ),
        )

    group(
        "letter_scan_step",
        q,
        {LHEAD, LEND},
        join(live, le(skip, bv(1))),
        letter_step,
        (ptr, w),
        (20, 21, 23, 25, 26, 28),
    )
    q = state(LEND, base | {22: off, 23: bv(LET), 28: bv(3)})
    have = lt(skip, cnt)
    numeric = lookup("number", first)
    wfirst = source_width(first)

    def after_letters(t):
        if t.pc == RET:
            return join(disj(have, numeric), bank(t, {22: choice(have, off, wfirst)}))
        return join(
            app("not", have),
            app("not", numeric),
            bank(
                t,
                {
                    19: "base",
                    22: bv(SPACE),
                    23: bv(LET),
                    24: bv(NUM),
                    27: bv(0),
                    28: choice(eq(first, bv(32)), bv(1), bv(0)),
                },
            ),
        )

    group(
        "letter_or_number_result",
        q,
        {RET, PHEAD},
        join(fvalid, le(skip, bv(1))),
        after_letters,
        reg=(20, 21, 26),
    )
    q = state(
        PHEAD,
        {
            19: ptr,
            20: "base",
            21: first,
            22: bv(SPACE),
            23: bv(LET),
            24: bv(NUM),
            26: endp,
            27: cnt,
            28: skip,
        },
    )
    accept = disj(
        lt(cnt, skip),
        app("not", disj(*(lookup(k, c) for k in ("space", "letter", "number")))),
    )

    def punctuation_step(t):
        again = join(accept, app("not", last))
        return join(
            again if t.pc == PHEAD else app("not", again),
            bank(t, {19: a(ptr, w), 27: choice(accept, nextcnt, cnt)}),
        )

    group(
        "punctuation_scan_step",
        q,
        {PHEAD, PEND},
        join(live, le(skip, bv(1))),
        punctuation_step,
        (ptr, w),
        (20, 21, 22, 23, 24, 26, 28),
    )
    q = state(PEND, {20: "base", 21: first, 26: endp, 27: cnt, 28: skip})

    def next_scan(t):
        if t.pc == NHEAD:
            return join(
                lt(skip, cnt),
                bank(t, {8: bv(0), 9: bv(3), 20: "base", 22: bv(0), 27: cnt}),
            )
        return join(
            le(cnt, skip),
            bank(
                t,
                {8: bv(0), 20: "base", 23: bv(SPACE), 25: bv(0), 27: bv(0), 28: bv(0)},
            ),
        )

    group(
        "choose_newlines_or_spaces",
        q,
        {NHEAD, WHEAD},
        le(skip, bv(1)),
        next_scan,
        reg=(21, 26),
    )
    q = state(NHEAD, {8: cnt, 9: bv(3), 20: ptr, 22: off, 26: endp, 27: "punct"})
    accept = disj(lt(cnt, "punct"), newline(c))

    def newline_step(t):
        again = join(accept, app("not", last))
        if t.pc == NHEAD:
            return join(again, bank(t, {8: nextcnt, 20: a(ptr, w), 22: nextoff}))
        return join(app("not", again), bank(t, {22: choice(accept, nextoff, off)}))

    group(
        "append_trailing_newlines",
        q,
        {NHEAD, RET},
        live,
        newline_step,
        (ptr, w),
        (9, 26, 27),
    )
    q = state(
        WHEAD,
        {
            8: off,
            20: ptr,
            21: first,
            23: bv(SPACE),
            25: cnt,
            26: endp,
            27: "prev",
            28: "lastnl",
        },
    )
    accept = lookup("space", c)
    new_line = choice(newline(c), nextoff, "lastnl")

    def whitespace_step(t):
        again = join(accept, app("not", last))
        expect = {
            8: choice(accept, nextoff, off),
            25: choice(accept, nextcnt, cnt),
            27: choice(accept, off, "prev"),
        }
        if t.pc == WHEAD:
            return join(again, bank(t, expect | {20: a(ptr, w), 28: new_line}))
        return join(
            app("not", again),
            bank(t, expect | {22: choice(accept, new_line, "lastnl")}),
        )

    group(
        "whitespace_scan_step",
        q,
        {WHEAD, WEND},
        live,
        whitespace_step,
        (ptr, w),
        (21, 23, 26),
    )
    q = state(WEND, {8: off, 21: first, 22: "lastnl", 25: cnt, 27: "prev"})
    pick = choice(
        app("distinct", "lastnl", bv(0)),
        "lastnl",
        choice(
            zero(cnt), wfirst, choice(join(lt(off, "len"), lt(bv(1), cnt)), "prev", off)
        ),
    )
    group(
        "whitespace_result",
        q,
        {RET},
        join(bounded, le(off, "len"), fvalid),
        lambda t: bank(t, {22: pick}),
    )
    q = state(RET, {22: "answer"})
    group(
        "caller_return",
        q,
        {None},
        "true",
        lambda t: join(
            bank(t, {0: "answer"}),
            same(
                (t.sp, Stack(112)),
                (t.ret, "r30"),
                *[(t.x[k], f"r{k}") for k in range(19, 31)],
            ),
        ),
    )
    return out
