"""Bound the native append and byte-loop backedge for any source step emitting 0..6 bytes."""

from first_max_machine import app, bv, eq, join
from prefill_cuts import facts
from prefill_machine import ZERO, Stack, bits, plus, rd
from text_machine import call_arguments, store_list
from text_token_table import pushes

APPEND, COPY, ADVANCE, BYTE, FAIL = 0xB3DB20, 0xB3DB8C, 0xB3D954, 0xB3D964, 0xB3DBC4


def append(program, setup=None):
    # The table-load proof establishes every constant and the normal return
    # frame at the first byte. Rename only byte-step state at subsequent cuts.
    s = setup or pushes(program)["ordinary_token_bytes"][0]
    t = s.at(APPEND)
    t.x[0] = "new_pending"
    t.x[9] = "token_bytes"
    t.x[10] = "prior_written"
    t.x[11] = "byte_index"
    t.x[13] = "token_ptr"
    # The scalar source pointer can be expressed numerically relative to SP;
    # emitted byte values may be arbitrary, as supplied by the byte transition.
    t.x[16] = bits(Stack(8))
    emitted = t.x[16]
    dest = "dest"
    cap = "capacity"
    used = "prior_written"
    space = app("bvsub", cap, used)
    left = join(
        app("bvule", used, cap),
        app("bvult", "byte_index", "token_bytes"),
        app("bvule", "token_bytes", bv(128)),
    )
    g = {}

    def keep(q):
        return facts(
            [
                (q.x[0], "new_pending"),
                (q.x[9], "token_bytes"),
                (q.x[12], app("bvor", bits(Stack(8)), bv(3))),
                (q.x[13], "token_ptr"),
                (q.x[14], plus("state", 8)),
                (q.x[15], app("bvneg", cap)),
                (q.x[16], emitted),
                (q.x[19], "decode_result"),
                (q.x[20], "state"),
                (q.x[21], cap),
                (q.x[22], dest),
                (q.x[2], bv(16)),
                (q.x[3], bv(2)),
                (q.x[4], bv(4)),
                (q.x[5], bv(0xBFEF)),
                (q.x[6], bv(0xBD)),
                (q.x[17], bv(1)),
                (q.x[18], bv(0xEF)),
                (q.x[1], bv(0xBDBF)),
            ]
        )

    for count in range(7):
        q = t.at(APPEND)
        q.x[7] = bv(count)
        if count == 0:
            q.walk({ADVANCE}, (True,))
        else:
            q.walk({COPY}, (False, True))
            for j in range(count):
                again = j + 1 != count
                q.walk({COPY if again else ADVANCE}, (False, again))
        dest_start = app("bvadd", dest, used)
        stores = [
            (plus(dest_start, i), 8, rd(plus(emitted, i), 8)) for i in range(count)
        ]
        pre = join(left, app("bvule", bv(count), space))
        g[f"append_{count}_bytes"] = (
            q,
            pre,
            "true",
            {
                "exact_copied_bytes": store_list(q, stores),
                "byte_state": keep(q),
                "indices": facts(
                    [(q.x[7], bv(count)), (q.x[10], used), (q.x[11], "byte_index")]
                ),
            },
        )
    t.x[7] = "emitted_count"
    next_i = plus("byte_index", 1)
    new_used = app("bvadd", used, "emitted_count")
    pre = join(
        left, app("bvule", "emitted_count", bv(6)), app("bvule", "emitted_count", space)
    )
    for final in (False, True):
        q = t.at(ADVANCE).walk({None if final else BYTE}, (final,))
        checks = {
            "new_index": eq(q.x[11], next_i),
            "new_count": eq(q.x[10], new_used),
            "bounded": app("bvule", q.x[10], cap),
            "rank": app(
                "bvult",
                app("bvsub", "token_bytes", next_i),
                app("bvsub", "token_bytes", "byte_index"),
            ),
        }
        if final:
            checks["return"] = facts(
                [
                    (q.sp, Stack(96)),
                    (q.ret, "r30"),
                    *[(q.x[i], f"r{i}") for i in range(19, 31)],
                ]
            )
            checks["publication"] = store_list(
                q,
                [
                    (plus("decode_result", 8), 64, new_used),
                    ("decode_result", 8, bv(0, 8)),
                ],
            )
        else:
            checks.update(next_state=keep(q), caller_writes=store_list(q, []))
        g["byte_return" if final else "byte_advance"] = (
            q,
            pre,
            app("=" if final else "distinct", next_i, "token_bytes"),
            checks,
        )
    for empty in (True, False):
        q = t.at(FAIL).walk({None}, (empty,))
        pre = join(
            left,
            app("bvugt", "emitted_count", space),
            app("bvule", "emitted_count", bv(6)),
        )
        w = [
            (plus("state", 8), 32, bv(0, 32)),
            ("state", 64, bv(0)),
            ("decode_result", 16, bv(0x201, 16)),
        ]
        g["push_short_" + str(int(empty))] = (
            q,
            pre,
            app("=" if empty else "distinct", cap, bv(0)),
            {
                "clear": call_arguments(
                    q, [] if empty else [(ZERO, [dest, bv(0), cap])]
                ),
                "failure_and_state": store_list(q, w),
                "return": facts(
                    [
                        (q.sp, Stack(96)),
                        (q.ret, "r30"),
                        *[(q.x[i], f"r{i}") for i in range(19, 31)],
                    ]
                ),
            },
        )
    return g
