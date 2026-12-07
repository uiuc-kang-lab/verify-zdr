"""Normal entry, each legal UTF-8 input width and the Hangul decomposition arithmetic."""

from bpe_machine import add, le, regs
from first_max_machine import app, bv, eq, join
from nfc_machine import INPUT, OC, OUT, RESULT, SC, SCRATCH, frame, loads, negate, paths
from nfc_output import between, encoded, width_cases
from prefill_machine import Stack, narrow, plus, rd, widen
from text_machine import store_list


def input_cuts(p, c):
    t = frame(p)
    c.case(
        "nonempty_entry",
        t,
        "true",
        app("distinct", "n", bv(0)),
        regs(
            t,
            {
                21: INPUT,
                22: SCRATCH,
                23: SC,
                24: bv(0),
                26: rd(plus(RESULT, 8), 64),
                27: bv(0xAD3389),
            },
        ),
        join(
            *(
                eq(t.read(Stack(a), 64), v)
                for a, v in [(0, OUT), (8, OC), (16, RESULT), (24, add(INPUT, "n"))]
            )
        ),
        loads(t, [(plus(RESULT, 8), 64)]),
        store_list(t, []),
    )
    cp = narrow("cp", 32)
    d = width_cases(cp)
    t = t.at(0xB3FB20)
    t.x[21] = "textptr"
    t.x[24] = "base"
    for q in paths(t, {0xB3FC30, 0xB3FB48}):
        guard = join(*q.conditions)
        for k in range(1, 5):
            # The source &str premise supplies precisely the k UTF8 bytes of
            # this scalar. No extra readable byte is assumed for the end case.
            dom = join(
                d[k - 1],
                *(
                    eq(rd(plus("textptr", j), 8), b)
                    for j, b in enumerate(encoded(cp, k))
                ),
            )
            hg = between(cp, 0xAC00, 0xAC00 + 11171)
            out = join(d[k - 1], hg if q.pc == 0xB3FB48 else negate(hg))
            c.add(
                f"decode_{k}",
                dom,
                guard,
                out,
                regs(
                    q,
                    {
                        19: widen(cp, 32),
                        21: plus("textptr", k),
                        22: SCRATCH,
                        23: SC,
                        24: "base",
                        27: bv(0xAD3389),
                    },
                ),
                loads(q, [(plus("textptr", j), 8) for j in range(k)]),
                store_list(q, []),
            )
            if q.pc == 0xB3FB48:
                c.add(
                    "hangul_offset",
                    dom,
                    guard,
                    eq(narrow(q.x[8], 32), app("bvsub", cp, bv(0xAC00, 32))),
                )
            if k == 3 or q.pc != 0xB3FB48:
                c.reach(
                    f"width_{k}_" + ("hangul" if q.pc == 0xB3FB48 else "other"),
                    dom,
                    guard,
                )


def hangul(p, c):
    t = frame(p).at(0xB3FB48)
    s = narrow("sindex", 32)
    t.x[8] = widen(s, 32)
    t.x[21] = "textptr"
    t.x[24] = "base"
    for q in paths(t, {0xB3FD04}):
        guard = join(*q.conditions)
        dom = le(s, bv(11171, 32))
        mod = lambda x, k: app("bvurem", x, bv(k, 32))
        div = lambda x, k: app("bvudiv", x, bv(k, 32))
        rem = mod(s, 28)
        two = eq(rem, bv(0, 32))
        k = 2 if 0xB3FC04 in q.instructions else 3
        c.add(
            f"hangul_{k}_parts",
            dom,
            guard,
            (two if k == 2 else negate(two)),
            regs(
                q,
                {
                    21: "textptr",
                    22: SCRATCH,
                    23: SC,
                    24: "base",
                    27: bv(0xAD3389),
                    28: bv(k),
                    19: widen(app("bvadd", bv(0x1100, 32), div(s, 588)), 32),
                    20: widen(app("bvadd", bv(0x1161, 32), div(mod(s, 588), 28)), 32),
                },
            ),
            eq(
                q.read(Stack(36), 32),
                bv(0, 32) if k == 2 else app("bvadd", bv(0x11A7, 32), rem),
            ),
            loads(q, []),
            store_list(q, []),
        )
        c.reach("hangul_" + str(k), dom, guard)
