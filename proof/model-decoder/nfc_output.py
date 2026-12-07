"""All scalar words and all valid capacities in the native final UTF-8 output loop."""

from bpe_machine import add, le, regs, scaled, ult
from first_max_machine import app, bv, eq, join
from nfc_machine import (
    OC,
    OUT,
    RESULT,
    SC,
    SCRATCH,
    either,
    frame,
    loads,
    negate,
    paths,
    preserved,
)
from prefill_machine import narrow, plus, rd
from text_machine import store_list

FIRST, NEXT = 0xB404F8, 0xB40678
TO_FIRST, TO_NEXT = 0xB4064C, 0xB4066C
INVALID, SHORT, SUCCESS = 0xB407D0, 0xB40610, 0xB404DC
PANIC = {0xB407B8, 0xB40934, 0xB4091C, 0xB408DC, 0xB40918}


def between(x, a, b, w=32):
    return join(le(bv(a, w), x), le(x, bv(b, w)))


def width_cases(cp):
    return [
        between(cp, 0, 127),
        between(cp, 128, 2047),
        either(between(cp, 2048, 0xD7FF), between(cp, 0xE000, 0xFFFF)),
        between(cp, 0x10000, 0x10FFFF),
    ]


def encoded(cp, count):
    enc = []
    for i in range(count):
        shift = 6 * (count - 1 - i)
        v = app("bvlshr", cp, bv(shift, 32))
        head, mask = (
            [(0, 127), (0xC0, 31), (0xE0, 15), (0xF0, 7)][count - 1]
            if i == 0
            else (0x80, 63)
        )
        enc.append(narrow(app("bvor", app("bvand", v, bv(mask, 32)), bv(head, 32)), 8))
    return enc


def output(p, c):
    template = frame(p)
    limit = join(le("len", SC), le(SC, bv(2**61 - 1)), le(OC, bv(2**63 - 1)))
    t = template.at(FIRST)
    t.x[25] = "len"
    q = t.at(FIRST)
    q.path({SUCCESS}, [0xB40500])
    c.case(
        "empty_composed",
        q,
        limit,
        eq("len", bv(0)),
        regs(q, {8: RESULT, 0: bv(0)}),
        store_list(q, []),
        loads(q, []),
    )
    for first in (True, False):
        name = "first" if first else "next"
        if first:
            t = template.at(FIRST)
            t.x[25] = "len"
            at = bv(0)
            used = bv(0)
            dom = join(limit, ult(bv(0), "len"))
        else:
            t = template.at(NEXT)
            at = "i"
            used = "used"
            t.x[0] = used
            t.x[1] = app("bvsub", "len", at)
            t.x[9] = scaled(SCRATCH, at)
            t.x[10] = bv(0xD800)
            t.x[2] = OC
            t.x[3] = OUT
            t.x[8] = RESULT
            dom = join(limit, ult(bv(0), at), ult(at, "len"), le(used, OC))
        addr = scaled(SCRATCH, at)
        cp = rd(addr, 32)
        domain = width_cases(cp)
        counts = [bv(i) for i in range(1, 5)]
        space = app("bvsub", OC, used)
        enough = [le(k, space) for k in counts]
        stop = TO_FIRST if first else TO_NEXT
        exits = {stop, INVALID, SHORT}
        if first:
            exits.add(SUCCESS)
        for q in paths(t, exits, PANIC):
            guard = join(*q.conditions)
            end = q.pc
            if end in PANIC or end == SUCCESS:
                c.add(name + "_excluded", dom, guard, "false")
                continue
            c.add(name + "_reads", dom, guard, loads(q, [(addr, 32)]))
            c.add(
                name + "_registers",
                dom,
                guard,
                regs(q, {2: OC, 3: OUT, 8: RESULT, 22: SCRATCH, 25: "len"})
                if first
                else regs(
                    q,
                    {
                        1: app("bvsub", "len", at),
                        2: OC,
                        3: OUT,
                        8: RESULT,
                        9: plus(addr, 4),
                        10: bv(0xD800),
                    },
                ),
            )
            if end == INVALID:
                expected = negate(either(*domain))
                c.add(name + "_invalid", dom, guard, expected, store_list(q, []))
                c.reach(name + "_invalid", dom, guard)
            else:
                for k, d, fit in zip(range(1, 5), domain, enough):
                    a = join(dom, guard, d)
                    if end == SHORT:
                        c.add(
                            name + "_short_" + str(k),
                            dom,
                            join(guard, d),
                            negate(fit),
                            regs(q, {24: bv(k)}),
                            store_list(q, []),
                        )
                        c.reach(name + "_short_" + str(k), a)
                    else:
                        ws = [
                            (plus(add(OUT, used), j), 8, e)
                            for j, e in enumerate(encoded(cp, k))
                        ]
                        c.add(
                            name + "_bytes_" + str(k),
                            dom,
                            join(guard, d),
                            fit,
                            regs(q, {24: bv(k)}),
                            store_list(q, ws),
                        )
                        c.reach(name + "_bytes_" + str(k), a)
                c.add(name + "_scalar_guard", dom, guard, either(*domain))
    # At the initial exit the real code either returns the first scalar's width
    # or builds exactly the loop state used by NEXT. Subsequent iterations
    # advance the byte count and decrement the remaining number of cells.
    for first in (True, False):
        for last in (True, False):
            t = template.at(TO_FIRST if first else TO_NEXT)
            t.x[8] = RESULT
            t.x[25] = "len"
            t.x[24] = "width"
            t.x[2] = OC
            t.x[3] = OUT
            pos = bv(0) if first else "i"
            old = bv(0) if first else "used"
            rest = app("bvsub", "len", pos)
            total = add(old, "width")
            if not first:
                t.x[1] = rest
                t.x[0] = old
                t.x[9] = scaled(SCRATCH, plus(pos, 1))
                t.x[10] = bv(0xD800)
            if first:
                taken = [] if last else [0xB40650]
            else:
                taken = [0xB40674] if last else []
            t.path({SUCCESS, NEXT}, taken)
            expected = eq(plus(pos, 1), "len")
            live = {0: total, 8: RESULT}
            if not last:
                live.update(
                    {
                        1: plus(rest, -1),
                        2: OC,
                        3: OUT,
                        9: scaled(SCRATCH, plus(pos, 1)),
                        10: bv(0xD800),
                    }
                )
            dom = join(
                limit,
                ult(pos, "len"),
                le(bv(1), "width"),
                le("width", bv(4)),
                le(old, OC),
                le("width", app("bvsub", OC, old)),
            )
            c.case(
                ("initial" if first else "subsequent")
                + ("_last" if last else "_continue"),
                t,
                dom,
                expected if last else negate(expected),
                regs(t, live),
                store_list(t, []),
                loads(t, []),
            )
    for name, pc, tag, code in [
        ("success", SUCCESS, 0, None),
        ("too_small", SHORT, 1, 1),
        ("invalid", INVALID, 1, 3),
        ("scratch_short", 0xB404E8, 1, 0),
    ]:
        t = template.at(pc)
        t.x[8] = RESULT
        t.x[0] = "used"
        t.x[24] = "width"
        t.x[28] = "parts"
        t.path({None})
        ws = [
            (
                plus(RESULT, 8),
                64,
                "used" if tag == 0 else ("parts" if code == 0 else "width"),
            )
        ]
        if tag:
            ws.append((plus(RESULT, 1), 8, bv(code, 8)))
        ws.append((RESULT, 8, bv(tag, 8)))
        c.case(
            "return_" + name,
            t,
            "true",
            "true",
            preserved(t),
            store_list(t, ws),
            loads(t, []),
        )
