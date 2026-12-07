"""One arbitrary merge, forward overlapping SIMD/scalar shift and decreasing outer loop."""

from bpe_init import LOOP, SC, L, N, S, outer
from bpe_machine import add, le, put_cut, regs, scaled, ult, unchanged
from bpe_scan import FILL, INSERT, round_frame
from first_max_machine import app, bv, eq, join
from prefill_machine import minus, narrow, plus, rd, widen
from text_machine import store_list

BACK = 0xB3BCE0
SHIFT = 0xB3BDCC
VEC = 0xB3BE30
TAIL = 0xB3BE48
SCALAR = 0xB3BE54
ONE = 0xB3BEA0


def compact(program, at_end):
    g = {}
    a = "at"
    t = at_end.at(INSERT)
    t.x[26] = a
    t.x[23] = widen(narrow("best_token", 32), 32)
    d = minus(plus(L, -2), a)
    pre = join(FILL, ult(a, plus(L, -1)))
    for moves in (False, True):
        q = t.at(INSERT).walk({SHIFT if moves else BACK}, [] if moves else [0xB3BDC8])
        put_cut(
            g,
            "replace_" + ("shift" if moves else "last_pair"),
            q,
            pre,
            ult(bv(0), d) if moves else eq(d, bv(0)),
            state=regs(
                q,
                {
                    2: S,
                    8: plus(a, 1),
                    13: L,
                    14: minus(N, L),
                    16: plus(L, -3),
                    20: SC,
                    24: plus(L, -1),
                    26: a,
                },
            ),
            frame=round_frame(q),
            write=store_list(q, [(scaled(S, a), 32, narrow("best_token", 32))]),
        )
    pos = join(pre, ult(bv(0), d))
    r = plus(app("bvand", plus(d, -1), bv(7)), 1)
    vec = minus(d, r)
    for large in (False, True):
        z = q.at(SHIFT).walk({VEC if large else TAIL}, [] if large else [0xB3BDFC])
        props = {
            8: add(plus(a, 1), vec) if large else plus(a, 1),
            13: L,
            14: minus(N, L),
            16: plus(L, -3),
            20: SC,
            24: plus(L, -1),
        }
        if large:
            props.update({9: plus(scaled(S, a), 20), 10: vec})
        put_cut(
            g,
            "shift_plan_" + ("vector" if large else "scalar"),
            z,
            pos,
            ult(bv(8), d) if large else le(d, bv(8)),
            state=regs(z, props),
            counts=join(
                le(r, bv(8)),
                le(bv(1), r),
                le(vec, d),
                eq(app("bvand", vec, bv(7)), bv(0)),
            ),
            frame=round_frame(z),
            external=unchanged(z),
        )
    i = "i"
    base = plus(a, 1)
    idx = add(base, i)
    z.x[9] = plus(scaled(S, idx), 16)
    z.x[10] = minus(vec, i)
    vpre = join(pos, ult(bv(8), d), ult(i, vec), eq(app("bvand", i, bv(7)), bv(0)))
    for more in (True, False):
        w = z.at(VEC).walk({VEC if more else TAIL}, [0xB3BE44] if more else [])
        k = plus(i, 8)
        at = scaled(S, idx)
        put_cut(
            g,
            "shift_eight_" + ("more" if more else "last"),
            w,
            vpre,
            ult(k, vec) if more else eq(k, vec),
            writes=store_list(
                w,
                [
                    (at, 128, rd(plus(at, 4), 128)),
                    (plus(at, 16), 128, rd(plus(at, 20), 128)),
                ],
            ),
            cursor=regs(
                w,
                {
                    8: add(base, vec),
                    9: plus(scaled(S, add(base, k)), 16),
                    10: minus(vec, k),
                },
            ),
            frame=round_frame(w),
            source_and_destination=join(
                le(plus(idx, 9), L), le(L, SC), ult(idx, plus(idx, 1))
            ),
            external_state=regs(
                w, {2: S, 13: L, 14: minus(N, L), 16: plus(L, -3), 24: plus(L, -1)}
            ),
        )
    j = "j"
    left = join(pos, le(base, j), ult(j, plus(L, -1)))
    q.x[8] = j
    tail = q.at(TAIL).walk({SCALAR})
    put_cut(
        g,
        "shift_tail_setup",
        tail,
        left,
        state=regs(tail, {0: plus(j, 1), 9: scaled(S, plus(j, 1)), 13: L}),
        external=unchanged(tail),
        frame=round_frame(tail),
    )
    for more in (True, False):
        w = tail.at(SCALAR).walk({SCALAR if more else BACK}, [0xB3BE70] if more else [])
        k = plus(j, 1)
        put_cut(
            g,
            "shift_one_" + ("more" if more else "last"),
            w,
            left,
            ult(k, plus(L, -1)) if more else eq(k, plus(L, -1)),
            writes=store_list(w, [(scaled(S, j), 32, rd(scaled(S, k), 32))]),
            cursor=regs(w, {0: plus(k, 1), 9: scaled(S, plus(k, 1)), 13: L}),
            bounds=join(ult(j, k), ult(k, L), le(L, SC)),
            frame=round_frame(w),
            external_state=regs(
                w, {2: S, 14: minus(N, L), 16: plus(L, -3), 24: plus(L, -1)}
            ),
        )
    q.x[13] = L
    for next_round in (True, False):
        w = q.at(BACK).walk(
            {LOOP if next_round else ONE}, [] if next_round else [0xB3BCEC]
        )
        put_cut(
            g,
            "merge_" + ("another_round" if next_round else "singleton"),
            w,
            FILL,
            le(bv(3), L) if next_round else eq(L, bv(2)),
            state=outer(w, plus(L, -1)),
            decreases=ult(w.x[24], L),
            external=unchanged(w),
        )
    return g
