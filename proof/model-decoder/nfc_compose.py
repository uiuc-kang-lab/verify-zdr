"""Both compiled composition loops, including blocked marks and cached starters."""

from bpe_machine import le, regs, scaled, ult
from first_max_machine import app, bv, eq, join
from nfc_machine import SC, SCRATCH, either, frame, loads, negate, paths
from nfc_order import CC, ROWS, SINGLE
from nfc_output import between
from prefill_machine import Stack, narrow, plus, rd, widen
from text_machine import store_list

COMPS, PAIR = 0xAD0779, 0xB3BFC4
MAIN, FAST = 0xB40148, 0xB40380
APPEND, DECLINE = 0xB404B0, 0xB40494
PANIC = {0xB40844, 0xB408C0, 0xB40888, 0xB40840, 0xB407EC, 0xB40878, 0xB407B8}
IN = "i"
WR = "written"
ST = "starter"
PRE = "previous"
CHAR = "cp"
BUFL = "len"
CP = narrow(CHAR, 32)
PCC = narrow(PRE, 32)
CCVAL = narrow("class", 32)
wordptr = lambda i: scaled(SCRATCH, i)


def u32(x):
    return widen(x, 32)


def comp_guard(a, b):
    lv = join(between(a, 0x1100, 0x1112), between(b, 0x1161, 0x1175))
    lvt = join(
        between(a, 0xAC00, 0xD7A3),
        eq(app("bvurem", app("bvsub", a, bv(0xAC00, 32)), bv(28, 32)), bv(0, 32)),
        between(b, 0x11A8, 0x11C2),
    )
    lval = app(
        "bvadd",
        bv(0xAC00, 32),
        app("bvmul", app("bvsub", a, bv(0x1100, 32)), bv(588, 32)),
        app("bvmul", app("bvsub", b, bv(0x1161, 32)), bv(28, 32)),
    )
    tval = app("bvsub", app("bvadd", a, b), bv(0x11A7, 32))
    return lv, lvt, lval, tval


def composition(p, c):
    root = frame(p)
    limit = join(le(BUFL, SC), le(SC, bv(2**61 - 1)))
    active = eq("active", bv(1))
    dom = join(
        limit,
        ult(IN, BUFL),
        le(WR, IN),
        le("active", bv(1)),
        le(PRE, bv(255)),
        either(negate(active), ult(ST, WR)),
    )
    fastdom = join(dom, active)
    a = wordptr(IN)
    cp = rd(a, 32)

    def state(pc):
        t = root.at(pc)
        for r, v in {
            19: u32(cp),
            20: "active",
            21: ST,
            22: SCRATCH,
            23: SC,
            24: BUFL,
            25: WR,
            26: IN,
            27: bv(CC),
            28: PRE,
        }.items():
            t.x[r] = v
        return t

    def invariant(t):
        return regs(t, {22: SCRATCH, 23: SC, 24: BUFL})

    def save(t):
        t.stack[40, 64] = WR

    # At the decomposition/compose phase boundary the incoming X21 may be any
    # address. No active starter is claimed until an actual class-zero append.
    t = state(0xB40128)
    t.x[21] = "textptr"
    for q in paths(t, {MAIN, 0xB404D8}):
        g = join(*q.conditions)
        empty = q.pc != MAIN
        c.add(
            "compose_initialize",
            limit,
            g,
            eq(BUFL, bv(0)) if empty else ult(bv(0), BUFL),
            invariant(q),
            store_list(q, [(plus("result", 8), 64, BUFL), ("result", 8, bv(0, 8))]),
            loads(q, []),
            regs(q, {8: "result"})
            if empty
            else regs(
                q,
                {20: bv(0), 21: "textptr", 25: bv(0), 26: bv(0), 27: bv(CC), 28: bv(0)},
            ),
        )
    for mode in ("main", "fast"):
        fast = mode == "fast"
        t = state(FAST if fast else MAIN)
        if fast:
            t.x[20] = u32(narrow("cached", 32))
            t.x[25] = SC
            save(t)
        for q in paths(t, {SINGLE}, PANIC):
            g = join(*q.conditions)
            d = fastdom if fast else dom
            if q.pc in PANIC:
                c.add(mode + "_class_safe", d, g, "false")
                continue
            narrow(q.x[30], 64)
            if fast:
                valid = regs(q, {25: SC, 20: t.x[20], 30: bv(0xB403A0)})
            elif 0xB40174 in q.instructions:
                valid = join(
                    ult(ST, SC),
                    regs(q, {25: SC, 30: bv(0xB40178)}),
                    eq(q.read(Stack(40), 64), WR),
                )
            else:
                valid = join(le(SC, ST), regs(q, {25: WR, 30: bv(0xB401D0)}))
            c.add(
                mode + "_class_args",
                d,
                g,
                valid,
                invariant(q),
                regs(
                    q,
                    {
                        0: bv(CC),
                        1: bv(6480),
                        2: bv(2),
                        3: u32(cp),
                        19: u32(cp),
                        26: IN,
                        28: PRE,
                    },
                ),
                loads(q, [(a, 32)]),
                store_list(q, []),
            )
    # Selected single_record gives either None (class zero), or the exact
    # bounded table row. Callee-saved state survives this real leaf.
    for mode, back, attempt in [
        ("slow", 0xB40178, 0xB4020C),
        ("no_slot", 0xB401D0, None),
        ("fast", 0xB403A0, 0xB403D8),
    ]:
        for hit in (True, False):
            t = state(back)
            idx = app("bvmul", "row", bv(2))
            addr = plus(scaled(bv(CC), idx), 4)
            t.x[0] = bv(int(hit))
            t.x[1] = idx if hit else "r1"
            val = rd(addr, 32) if hit else bv(0, 32)
            d = join(
                fastdom if mode == "fast" else dom,
                ult("row", bv(ROWS)),
                (
                    ult(ST, SC)
                    if mode == "slow"
                    else le(SC, ST)
                    if mode == "no_slot"
                    else "true"
                ),
                le(val, bv(255, 32)),
                ult(bv(0, 32), val) if hit else "true",
            )
            if mode != "no_slot":
                save(t)
                t.x[25] = SC
            if mode == "fast":
                t.x[20] = u32(narrow("cached", 32))
            gate = join(active, either(eq(PRE, bv(0)), ult(PCC, val)))
            ends = {APPEND}
            if attempt:
                ends.add(attempt)
            for q in paths(t, ends, PANIC):
                g = join(*q.conditions)
                if q.pc in PANIC:
                    c.add(mode + "_decision_safe", d, g, "false")
                    continue
                go = q.pc == attempt
                pp = [
                    invariant(q),
                    regs(q, {19: u32(cp), 21: ST, 26: IN}),
                    loads(q, [(addr, 32)] if hit else []),
                    store_list(q, []),
                ]
                if go:
                    pp.extend(
                        [
                            gate,
                            regs(q, {27: u32(val), 28: PRE, 25: SC}),
                            eq(q.read(Stack(40), 64), WR),
                        ]
                    )
                    if mode == "fast":
                        pp.append(regs(q, {20: t.x[20]}))
                else:
                    pp.extend(
                        [
                            negate(gate),
                            regs(q, {20: "active", 25: WR, 28: u32(val), 27: bv(CC)}),
                        ]
                    )
                c.add(mode + "_blocking", d, g, *pp)
    for fast in (False, True):
        label = "cached" if fast else "fresh"
        at = 0xB403D8 if fast else 0xB4020C
        t = state(at)
        t.x[25] = SC
        save(t)
        t.x[27] = "class"
        left = narrow("cached", 32) if fast else rd(wordptr(ST), 32)
        if fast:
            t.x[20] = u32(left)
        lv, lvt, lval, tval = comp_guard(left, cp)
        for q in paths(t, {FAST, PAIR, 0xB40500}, PANIC):
            g = join(*q.conditions)
            d = join(fastdom, le("class", bv(255)))
            if q.pc in PANIC:
                c.add(label + "_compose_safe", d, g, "false")
                continue
            rdwant = [] if fast else [(wordptr(ST), 32)]
            if q.pc == PAIR:
                c.add(
                    label + "_table_dispatch",
                    d,
                    g,
                    negate(lv),
                    negate(lvt),
                    regs(
                        q,
                        {
                            0: bv(COMPS),
                            1: bv(11280),
                            2: bv(3),
                            3: u32(left),
                            4: u32(cp),
                            30: bv(0xB40468 if fast else 0xB4030C),
                        },
                    ),
                    invariant(q),
                    loads(q, rdwant),
                    store_list(q, []),
                )
            else:
                lvexec = 0xB40350 in q.instructions or 0xB40230 in q.instructions
                value = lval if lvexec else tval
                more = q.pc == FAST
                c.add(
                    label + "_hangul",
                    d,
                    g,
                    lv if lvexec else lvt,
                    ult(plus(IN, 1), BUFL) if more else eq(plus(IN, 1), BUFL),
                    regs(
                        q,
                        {
                            21: ST,
                            22: SCRATCH,
                            23: SC,
                            24: BUFL,
                            25: SC if more else WR,
                            26: plus(IN, 1),
                            27: bv(CC),
                            28: PRE,
                            20: u32(value),
                        },
                    ),
                    loads(q, rdwant),
                    store_list(q, [(wordptr(ST), 32, value)]),
                    eq(q.read(Stack(40), 64), WR),
                )
                c.reach(
                    label
                    + ("_lv" if lvexec else "_lvt")
                    + ("_next" if more else "_last"),
                    d,
                    g,
                )
        for hit in (False, True):
            pc = 0xB40468 if fast else 0xB4030C
            t = state(pc)
            t.x[25] = SC
            save(t)
            t.x[27] = "class"
            idx = app("bvmul", "row", bv(3))
            addr = plus(scaled(bv(COMPS), idx), 8)
            t.x[0] = bv(int(hit))
            t.x[1] = idx if hit else "r1"
            d = join(fastdom, ult("row", bv(940)), le("class", bv(255)))
            for q in paths(t, {APPEND, FAST, 0xB40500}, PANIC):
                g = join(*q.conditions)
                if q.pc in PANIC:
                    c.add(label + "_returned_index_safe", d, g, "false")
                    continue
                if q.pc == APPEND:
                    c.add(
                        label + "_no_composition",
                        d,
                        g,
                        str(not hit).lower(),
                        regs(
                            q,
                            {
                                19: u32(cp),
                                20: bv(1),
                                21: ST,
                                25: WR,
                                26: IN,
                                27: bv(CC),
                                28: "class",
                            },
                        ),
                        invariant(q),
                        loads(q, []),
                        store_list(q, []),
                    )
                else:
                    more = q.pc == FAST
                    v = rd(addr, 32)
                    c.add(
                        label + "_composed_word",
                        d,
                        g,
                        str(hit).lower(),
                        ult(plus(IN, 1), BUFL) if more else eq(plus(IN, 1), BUFL),
                        regs(
                            q,
                            {
                                20: u32(v),
                                21: ST,
                                25: SC if more else WR,
                                26: plus(IN, 1),
                                27: bv(CC),
                                28: PRE,
                            },
                        ),
                        invariant(q),
                        eq(q.read(Stack(40), 64), WR),
                        loads(q, [(addr, 32)]),
                        store_list(q, [(wordptr(ST), 32, v)]),
                    )
    t = state(APPEND)
    t.x[28] = "class"
    for q in paths(t, {MAIN, 0xB40500}, PANIC):
        g = join(*q.conditions)
        d = join(dom, le("class", bv(255)))
        if q.pc in PANIC:
            c.add("append_safe", d, g, "false")
            continue
        more = q.pc == MAIN
        zero = eq("class", bv(0))
        c.add(
            "append_preserves_order",
            d,
            g,
            ult(plus(IN, 1), BUFL) if more else eq(plus(IN, 1), BUFL),
            regs(
                q,
                {
                    20: app("ite", zero, bv(1), "active"),
                    21: app("ite", zero, WR, ST),
                    25: plus(WR, 1),
                    26: plus(IN, 1),
                    27: bv(CC),
                    28: "class",
                },
            ),
            invariant(q),
            loads(q, []),
            store_list(q, [(wordptr(WR), 32, cp)]),
        )
    # All successful nonempty exits arrive at +0x500 with the same bound as
    # the checked +0x4f8 slicing guard, including the cached fast exit.
    t = state(0xB404F8)
    c.case(
        "slice_composed_prefix",
        t.path({0xB40500}),
        join(limit, le(WR, BUFL)),
        "true",
        regs(t, {22: SCRATCH, 25: WR}),
        loads(t, []),
        store_list(t, []),
    )
