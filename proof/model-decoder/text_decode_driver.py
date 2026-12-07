"""Bounded slice and result semantics for the native all-token decode driver."""

from first_max_machine import app, bv, eq, indexed, join
from prefill_cuts import facts, same
from prefill_machine import ZERO, Stack, minus, plus, rd, widen
from text_machine import DECODE, PUSH, TextTrace, call_arguments, store_list

LOOP = 0xB3F998
FINISH = 0xB3F9D8
ERROR = 0xB3FA18
CAP = "capacity"
RESULT = "decode_result"
USED = "used"
N = "ntokens"
REM = minus(CAP, USED)
NEXT = plus("index", 1)
CURRENT = rd(indexed("ids", "index"), 32)
GROWTH = rd(plus(RESULT, 8), 64)
PRE = join(app("bvult", "index", N), app("bvule", USED, CAP))
NEXT_USED = app("bvadd", USED, GROWTH)
SUCCESS = eq(rd(RESULT, 8), bv(0, 8))
PENDING = "pending"


def abi(t):
    return facts(
        [(t.sp, Stack(96)), (t.ret, "r30"), *[(t.x[i], f"r{i}") for i in range(19, 31)]]
    )


def driver(program):
    g = {}

    def add(label, t, pre, want, **props):
        g[label] = (t, pre, want, props)

    t = TextTrace(program, DECODE)
    t.sp = Stack(96)
    t.x[:5] = ["ids", N, "dest", CAP, bv(1)]
    t.x[8] = RESULT
    for empty_out in (True, False):
        for empty_ids in (True, False):
            pc = FINISH if empty_ids else LOOP
            q = t.at(DECODE).walk({pc}, (empty_out, empty_ids))
            guards = [
                app("=" if b else "distinct", v, bv(0))
                for b, v in [(empty_out, CAP), (empty_ids, N)]
            ]
            calls = [] if empty_out else [(ZERO, ["dest", bv(0), CAP])]
            add(
                f"decode_init_{int(empty_out)}{int(empty_ids)}",
                q,
                "true",
                join(*guards),
                initial=facts(
                    [
                        (q.x[19], CAP),
                        (q.x[20], RESULT),
                        (q.x[21], "dest"),
                        (q.x[22], bv(0)),
                        (q.x[23], bv(1)),
                        (q.x[24], N),
                        (q.x[25], "ids"),
                        (q.read(Stack(0), 64), bv(0)),
                        (q.read(Stack(8), 32), bv(0, 32)),
                    ]
                ),
                call=call_arguments(q, calls),
                direct_writes=store_list(q, []),
            )
    t = q.at(LOOP)
    t.x[22] = USED
    t.x[24] = minus(N, "index")
    t.x[25] = indexed("ids", "index")
    q = t.at(LOOP).walk({PUSH}, (False,))
    add(
        "push_exact_token_suffix",
        q,
        PRE,
        "true",
        args=facts(
            [
                (q.x[0], Stack(0)),
                (q.x[1], widen(CURRENT, 32)),
                (q.x[2], app("bvadd", "dest", USED)),
                (q.x[3], REM),
                (q.x[4], bv(1)),
                (q.x[8], RESULT),
                (q.x[30], bv(0xB3F9B8)),
            ]
        ),
        next_pointer=same(q.x[25], indexed("ids", NEXT)),
        direct_writes=store_list(q, []),
    )
    p = q.external_return(0xB3F9B8)
    p.stack[0, 64] = PENDING
    normal = join(PRE, app("bvule", GROWTH, REM))
    for label, edges, pc, pre, want in [
        ("push_failure", (True,), ERROR, PRE, app("not", SUCCESS)),
        (
            "push_next",
            (False, True),
            LOOP,
            normal,
            join(SUCCESS, app("bvult", NEXT, N)),
        ),
        (
            "push_last",
            (False, False, False),
            FINISH,
            normal,
            join(SUCCESS, eq(NEXT, N)),
        ),
    ]:
        q = p.at(0xB3F9B8).walk({pc}, edges)
        goals = {
            "direct_writes": store_list(q, []),
            "unchanged_state_and_destination": facts(
                [
                    (q.read(Stack(0), 64), PENDING),
                    (q.x[19], CAP),
                    (q.x[20], RESULT),
                    (q.x[21], "dest"),
                ]
            ),
        }
        if label != "push_failure":
            goals.update(
                progress=facts(
                    [
                        (q.x[22], NEXT_USED),
                        (q.x[24], minus(N, NEXT)),
                        (q.x[25], indexed("ids", NEXT)),
                        (q.x[23], bv(1)),
                    ]
                ),
                bound=app("bvule", q.x[22], CAP),
                rank=app("bvult", q.x[24], minus(N, "index")),
            )
        add(label, q, pre, want, **goals)

    finish = t.at(FINISH)
    finish.x[22] = USED
    finish.stack[0, 64] = PENDING
    pre = app("bvule", USED, CAP)
    empty = eq(REM, bv(0))
    clean = eq(PENDING, bv(0))
    tail = app("bvadd", "dest", USED)
    for label, path, none, success, check, extra in [
        ("finish_full_clean", (False, False), True, True, join(empty, clean), False),
        (
            "finish_full_pending",
            (False, True),
            True,
            False,
            join(empty, app("not", clean)),
            False,
        ),
        (
            "finish_room_clean",
            (True, True),
            False,
            True,
            join(app("not", empty), clean),
            False,
        ),
        (
            "finish_short_pending",
            (True, False, False),
            False,
            False,
            join(app("not", empty), app("not", clean), app("bvult", REM, bv(3))),
            False,
        ),
        (
            "finish_replacement",
            (True, False, True),
            False,
            True,
            join(app("not", clean), app("bvuge", REM, bv(3))),
            True,
        ),
    ]:
        q = finish.at(FINISH).walk({None} if success else {ERROR}, path)
        calls = [] if none else [(ZERO, [tail, bv(0), REM])]
        writes = []
        if extra:
            writes.extend([(tail, 16, bv(0xBFEF, 16)), (plus(tail, 2), 8, bv(0xBD, 8))])
        used = plus(USED, 3) if extra else USED
        writes += (
            [(RESULT, 8, bv(0, 8)), (plus(RESULT, 8), 64, used)]
            if success
            else [(RESULT, 16, bv(0x201, 16))]
        )
        props = {
            "suffix_zero": call_arguments(q, calls),
            "publication": store_list(q, writes),
        }
        if success:
            props.update(abi=abi(q), bytes_fit=app("bvule", used, CAP))
        add(label, q, pre, check, **props)
    fail = p.at(ERROR)
    for is_empty in (True, False):
        q = fail.at(ERROR).walk({None} if is_empty else {ZERO}, (is_empty,))
        if not is_empty:
            # Failed nonempty decode tail-calls the linked memset with caller LR.
            q.ret = q.x[30]
        props = {"original_abi": abi(q), "retain_error": store_list(q, [])}
        if not is_empty:
            props["zero_all"] = facts(
                [(q.x[0], "dest"), (q.x[1], bv(0)), (q.x[2], CAP)]
            )
        add(
            "decode_error_empty" if is_empty else "decode_error_clear",
            q,
            "true",
            app("=" if is_empty else "distinct", CAP, bv(0)),
            **props,
        )
    return g
