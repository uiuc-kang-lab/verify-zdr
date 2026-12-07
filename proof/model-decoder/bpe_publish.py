"""Bounded publication copies only the reduced prefix and leaves the caller's output tail intact."""

from bpe_compact import ONE
from bpe_init import OC, SC, VALID, L, N, O, R, S, header
from bpe_machine import le, put_cut, regs, saved, scaled, ult, unchanged
from bpe_scan import FILL, NO_MERGE
from first_max_machine import app, bv, eq, join
from prefill_machine import minus, plus, rd
from text_machine import store_list

PUBLISH = 0xB3BEB4
VEC = 0xB3BEF0
TAIL = 0xB3BF08


def publish(program, at_end):
    g = {}
    for source in (0xB3BC98, ONE, NO_MERGE):
        length = L if source == NO_MERGE else bv(1)
        for fit in (False, True):
            br = (
                ([0xB3BE8C] if fit else [])
                if source == NO_MERGE
                else ([] if fit else [0xB3BEB0])
            )
            q = at_end.at(source)
            if source == ONE:
                # The previous merge restores the scratch pointer before
                # the singleton branch; its exact outer frame proves X2.
                q.x[2] = S
            if source == 0xB3BC98:
                br = [] if fit else [0xB3BC9C]
                for k, v in {2: S, 4: O, 5: OC, 8: R, 13: bv(1), 20: SC}.items():
                    q.x[k] = v
            q.walk({PUBLISH if fit else None}, br)
            if fit:
                props = {
                    "state": regs(q, {2: S, 4: O, 5: OC, 8: R, 13: length, 20: SC}),
                    "frame": header(q),
                    "external": unchanged(q),
                }
            else:
                props = {
                    "abi": saved(q, 176),
                    "record": store_list(
                        q, [(plus(R, 1), 8, bv(2, 8)), (R, 8, bv(1, 8))]
                    ),
                }
            put_cut(
                g,
                "publish_"
                + {ONE: "merged_one", 0xB3BC98: "original_one", NO_MERGE: "stable"}[
                    source
                ]
                + ("_fit" if fit else "_short"),
                q,
                join(VALID, eq(N, bv(1))) if source == 0xB3BC98 else FILL,
                le(length, OC) if fit else ult(OC, length),
                **props,
            )
    pre = join(VALID, le(bv(1), L), le(L, N), le(L, OC))
    r = plus(app("bvand", plus(L, -1), bv(7)), 1)
    vec = minus(L, r)
    for large in (False, True):
        q = at_end.at(PUBLISH)
        q.x[2] = S
        q.x[4] = O
        q.x[5] = OC
        q.x[8] = R
        q.x[13] = L
        q.walk({VEC if large else TAIL}, [0xB3BEC4] if large else [])
        fields = {2: S, 4: O, 8: R, 12: vec if large else bv(0), 13: L, 20: SC}
        if large:
            fields.update({9: plus(O, 16), 10: plus(S, 16), 11: vec})
        put_cut(
            g,
            "publish_plan_" + ("vector" if large else "scalar"),
            q,
            pre,
            ult(bv(8), L) if large else le(L, bv(8)),
            state=regs(q, fields),
            split=join(
                le(bv(1), r),
                le(r, bv(8)),
                le(vec, L),
                eq(app("bvand", vec, bv(7)), bv(0)),
            ),
            external=unchanged(q),
            frame=header(q),
        )
    i = "i"
    q.x[9] = plus(scaled(O, i), 16)
    q.x[10] = plus(scaled(S, i), 16)
    q.x[11] = minus(vec, i)
    bp = join(pre, ult(bv(8), L), ult(i, vec), eq(app("bvand", i, bv(7)), bv(0)))
    for more in (False, True):
        w = q.at(VEC).walk({VEC if more else TAIL}, [0xB3BF04] if more else [])
        k = plus(i, 8)
        src = scaled(S, i)
        dst = scaled(O, i)
        put_cut(
            g,
            "publish_eight_" + ("more" if more else "last"),
            w,
            bp,
            ult(k, vec) if more else eq(k, vec),
            frame=header(w),
            prefix_stores=store_list(
                w,
                [
                    (dst, 128, rd(src, 128)),
                    (plus(dst, 16), 128, rd(plus(src, 16), 128)),
                ],
            ),
            state=regs(
                w,
                {
                    2: S,
                    4: O,
                    8: R,
                    9: plus(scaled(O, k), 16),
                    10: plus(scaled(S, k), 16),
                    11: minus(vec, k),
                    12: vec,
                    13: L,
                    20: SC,
                },
            ),
            bounds=join(le(k, L), le(k, SC), le(k, OC)),
        )
    q.x[12] = i
    one = join(pre, ult(i, L))
    for more in (True, False):
        w = q.at(TAIL).walk({TAIL if more else None}, [0xB3BF20] if more else [])
        writes = [(scaled(O, i), 32, rd(scaled(S, i), 32))]
        if not more:
            writes += [(plus(R, 8), 64, L), (R, 8, bv(0, 8))]
        k = plus(i, 1)
        put_cut(
            g,
            "publish_one_" + ("more" if more else "return"),
            w,
            one,
            ult(k, L) if more else eq(k, L),
            stores=store_list(w, writes),
            abi=header(w) if more else saved(w, 176),
            bounds=join(le(k, L), le(k, OC)),
            state=regs(w, {2: S, 4: O, 8: R, 12: k, 13: L}) if more else "true",
        )
    return g
