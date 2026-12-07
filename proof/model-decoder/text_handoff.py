"""Linked chat caller provenance from entry through format/encode and generation/decode ABIs."""

from first_max_machine import app, bv, eq, join
from prefill_cuts import facts, same
from prefill_machine import RESET, ZERO, Stack, narrow, plus, rd
from text_machine import (
    CHAT,
    DECODE,
    ENCODE,
    FORMAT,
    GEN,
    UTF,
    TextTrace,
    bv_min,
    call_arguments,
    store_list,
)

RESULT = Stack(96)
END_ERROR = 0xB0B724
END_KEEP = 0xB0B994
SAVED = [
    (112, 29),
    (120, 30),
    (128, 28),
    (136, 27),
    (144, 26),
    (152, 25),
    (160, 24),
    (168, 23),
    (176, 22),
    (184, 21),
    (192, 20),
    (200, 19),
]


def yes(flag):
    return "true" if flag else "false"


def nonzero(a):
    return app("distinct", a, bv(0))


def bfield(k):
    return rd(plus("buffers", k), 64)


def policy(k):
    return rd(plus("limits", k), 64)


def bytes_of(n, scale):
    return app("bvshl", n, bv(2)) if scale == 4 else n


def saved(t):
    return facts(
        [
            (t.sp, Stack(0)),
            (t.x[29], Stack(112)),
            *[(t.read(Stack(k), 64), f"r{r}") for k, r in SAVED],
        ]
    )


def regs(t, pairs):
    return facts([(t.x[r], v) for r, v in pairs])


def schat(t):
    return facts(
        [
            (t.read(Stack(48), 64), "textres"),
            (t.read(Stack(56), 64), "owner"),
            (t.read(Stack(88), 64), "out"),
            (t.x[24], "outlen"),
            (t.x[19], "buffers"),
        ]
    )


def err(t, kind, sub=None):
    want = [("textres", 8, bv(kind, 8))]
    if sub is not None:
        want.append((plus("textres", 1), 8, narrow(sub, 8)))
    want.append((plus("textres", 16), 8, bv(255, 8)))
    return store_list(t, want)


def caller(program):
    out = {}

    def add(name, t, domain, guard, **goals):
        out[name] = (
            t,
            domain,
            guard,
            goals | {"saved_bank": saved(t), "request": schat(t)},
        )

    t = TextTrace(program, CHAT)
    t.sp = Stack(208)
    t.x[:9] = [
        "owner",
        "system",
        "slen",
        "user",
        "ulen",
        "buffers",
        "out",
        "outlen",
        "textres",
    ]
    t.stack.update({(208, 64): "limits", (216, 64): "budget", (224, 64): "capture"})
    t.walk({0xB0B5C0})
    add(
        "entry",
        t,
        "true",
        "true",
        reset=call_arguments(t, [(RESET, ["owner"])]),
        caller_writes=store_list(t, []),
    )
    # The two outcomes of each independent zero-fill guard join with the
    # same active stack and nonvolatile bank. Volatile values are forgotten.
    cuts = [
        (0xB0B5C0, 0xB0B5D8, 0, 1),
        (0xB0B5D8, 0xB0B5F8, 16, 4),
        (0xB0B5F8, 0xB0B618, 32, 4),
        (0xB0B618, 0xB0B63C, 48, 4),
        (0xB0B63C, 0xB0B658, 64, 1),
        (0xB0B658, 0xB0B678, 80, 4),
        (0xB0B678, 0xB0B68C, None, 1),
    ]
    for k, (begin, end, o, scale) in enumerate(cuts):
        paths = []
        length = "outlen" if o is None else bfield(o + 8)
        ptr = "out" if o is None else bfield(o)
        for empty in (True, False):
            q = t.at(begin).walk({end}, (empty,))
            paths.append(q)
            call = [] if empty else [(ZERO, [ptr, bv(0), bytes_of(length, scale)])]
            add(
                f"clear_{k}_{int(empty)}",
                q,
                "true",
                eq(length, bv(0)) if empty else nonzero(length),
                calls=call_arguments(q, call),
                caller_writes=store_list(q, []),
            )
        a, b = paths
        for q in paths:
            out[f"clear_{k}_{int(q is a)}"][3]["same_live_join"] = yes(
                a.x[19:30] == b.x[19:30] and a.stack == b.stack and a.sp == b.sp
            )
        t = b.external_return(end)

    opt = app("ite", eq("system", bv(0)), bv(0), "slen")
    total = app("bvadd", "ulen", opt)
    overflow = app("bvult", total, "ulen")
    cap = policy(0)
    allowed = join(app("not", overflow), app("bvule", total, cap))
    for name, choices, point, guard in [
        ("input_overflow", (True,), END_ERROR, overflow),
        (
            "input_limit",
            (False, False),
            END_ERROR,
            join(app("not", overflow), app("bvugt", total, cap)),
        ),
        ("format_call", (False, True), FORMAT, allowed),
    ]:
        q = t.at(0xB0B68C).walk({point}, choices)
        g = (
            {"record": err(q, 0)}
            if point == END_ERROR
            else {
                "format_abi": regs(
                    q,
                    [
                        (0, "system"),
                        (1, "slen"),
                        (2, "user"),
                        (3, "ulen"),
                        (4, bfield(0)),
                        (5, bfield(8)),
                        (8, RESULT),
                    ],
                ),
                "caller_writes": store_list(q, []),
            }
        )
        add(name, q, "true", guard, **g)
    fbad = q.external_return(0xB0B6EC)
    fbad.store(RESULT, 8, bv(1, 8))
    fbad.store(Stack(97), 8, narrow("ferr", 8))
    fbad = fbad.at(0xB0B6EC).walk({END_ERROR}, (False,))
    add("format_error", fbad, "true", "true", record=err(fbad, 2, "ferr"))
    fmt = q.external_return(0xB0B6EC)
    fmt.store(RESULT, 8, bv(0, 8))
    fmt.store(Stack(104), 64, "formatted")
    trap = fmt.at(0xB0B6EC).walk({0xB0B9BC}, (True, True))
    add(
        "format_overcount_trap",
        trap,
        "true",
        app("bvugt", "formatted", bfield(8)),
        caller_writes=store_list(trap, []),
    )
    q = fmt.at(0xB0B6EC).walk({UTF}, (True, False))
    add(
        "utf8_call",
        q,
        "true",
        app("bvule", "formatted", bfield(8)),
        args=regs(q, [(0, bfield(0)), (1, "formatted"), (8, RESULT)]),
    )
    utf = q.external_return(0xB0B800)
    utf.store(RESULT, 64, "utfptr")
    utf.store(Stack(104), 64, "utfbytes")
    ubad = utf.at(0xB0B800).walk({END_ERROR}, (True,))
    add(
        "utf8_error", ubad, "true", eq("utfptr", bv(0)), record=err(ubad, 2, "utfbytes")
    )
    q = utf.at(0xB0B800).walk({ENCODE}, (False,))
    add(
        "encode_call",
        q,
        "true",
        nonzero("utfptr"),
        args=regs(
            q,
            [
                (0, "utfptr"),
                (1, "utfbytes"),
                (2, bfield(16)),
                (3, bfield(24)),
                (4, bfield(48)),
                (5, bfield(56)),
                (6, bfield(64)),
                (7, bfield(72)),
                (8, RESULT),
            ],
        ),
    )
    ebad = q.external_return(0xB0B830)
    ebad.store(RESULT, 8, bv(1, 8))
    ebad.store(Stack(97), 8, narrow("eerr", 8))
    ebad = ebad.at(0xB0B830).walk({END_ERROR}, (False,))
    add("encoding_error", ebad, "true", "true", record=err(ebad, 2, "eerr"))
    enc = q.external_return(0xB0B830)
    enc.store(RESULT, 8, bv(0, 8))
    enc.store(Stack(104), 64, "count")
    for name, choices, point, guard in [
        (
            "too_many_prompt_tokens",
            (True, False),
            END_ERROR,
            app("bvugt", "count", policy(8)),
        ),
        (
            "encode_overcount_trap",
            (True, True, True),
            0xB0B9D0,
            join(app("bvule", "count", policy(8)), app("bvugt", "count", bfield(24))),
        ),
        (
            "generate_call",
            (True, True, False),
            GEN,
            join(app("bvule", "count", policy(8)), app("bvule", "count", bfield(24))),
        ),
    ]:
        q = enc.at(0xB0B830).walk({point}, choices)
        g = {}
        if point == END_ERROR:
            g["record"] = err(q, 1)
        elif point == GEN:
            g["generate_args"] = regs(
                q,
                [
                    (0, "owner"),
                    (1, bfield(16)),
                    (2, "count"),
                    (3, bfield(32)),
                    (4, bfield(40)),
                    (5, bfield(80)),
                    (6, bfield(88)),
                    (7, "budget"),
                    (8, RESULT),
                    (30, bv(0xB0B8E4)),
                ],
            )
            g["capture"] = same(q.read(Stack(0), 64), "capture")
            g["caller_writes"] = store_list(q, [])
        add(name, q, "true", guard, **g)
    gen = q.external_return(0xB0B8E4)
    gen.store(RESULT, 64, "generated")
    gen.store(Stack(104), 8, narrow("reason", 8))
    reason = narrow("reason", 8)
    ordinary = join(
        app("distinct", reason, bv(255, 8)), app("distinct", reason, bv(3, 8))
    )
    amount = bv_min("outlen", policy(16))
    for name, choices, point, guard in [
        ("generation_error", (False,), END_ERROR, eq(reason, bv(255, 8))),
        ("cancelled", (True, False), END_KEEP, eq(reason, bv(3, 8))),
        (
            "generation_overcount_trap",
            (True, True, True),
            0xB0B9E8,
            join(ordinary, app("bvugt", "generated", bfield(40))),
        ),
        (
            "decode_accepted_prefix",
            (True, True, False),
            DECODE,
            join(ordinary, app("bvule", "generated", bfield(40))),
        ),
    ]:
        q = gen.at(0xB0B8E4).walk({point}, choices)
        if name == "generation_error":
            g = {"record": err(q, 3, "generated")}
        elif name == "cancelled":
            g = {
                "record": store_list(
                    q,
                    [
                        ("textres", 64, bv(0)),
                        (plus("textres", 8), 64, bv(0)),
                        (plus("textres", 16), 8, bv(3, 8)),
                    ],
                )
            }
        elif point == DECODE:
            g = {
                "token_and_output_slices": regs(
                    q,
                    [
                        (0, bfield(32)),
                        (1, "generated"),
                        (2, "out"),
                        (3, amount),
                        (4, bv(1)),
                        (8, RESULT),
                        (30, bv(0xB0B964)),
                    ],
                ),
                "bounds": join(
                    app("bvule", q.x[3], "outlen"), app("bvule", q.x[3], policy(16))
                ),
                "caller_writes": store_list(q, []),
            }
        else:
            g = {"no_decode": store_list(q, [])}
        add(name, q, "true", guard, **g)
    dec = q.external_return(0xB0B964)
    dec.store(RESULT, 8, narrow("dtag", 8))
    dec.store(Stack(97), 8, narrow("derr", 8))
    dec.store(Stack(104), 64, "written")
    for name, go, point in [
        ("decode_error", False, END_ERROR),
        ("decode_success", True, END_KEEP),
    ]:
        q = dec.at(0xB0B964).walk({point}, (go,))
        record = (
            err(q, 2, "derr")
            if not go
            else store_list(
                q,
                [
                    ("textres", 64, "written"),
                    (plus("textres", 8), 64, "generated"),
                    (plus("textres", 16), 8, reason),
                ],
            )
        )
        add(
            name,
            q,
            "true",
            eq(narrow("dtag", 8), bv(0, 8))
            if go
            else app("distinct", narrow("dtag", 8), bv(0, 8)),
            record=record,
        )
    cleanup(out, add)
    return out


def cleanup(out, add):
    def retained(t):
        return join(
            regs(
                t,
                [
                    (19, "buffers"),
                    (20, bfield(8)),
                    (21, "owner"),
                    (22, bytes_of(bfield(24), 4)),
                    (24, "outlen"),
                    (25, bfield(56)),
                    (26, bytes_of(bfield(88), 4)),
                    (27, bfield(72)),
                    (28, bfield(24)),
                ],
            ),
            facts(
                [
                    (t.read(Stack(24), 64), bytes_of(bfield(56), 4)),
                    (t.read(Stack(32), 64), bytes_of(bfield(40), 4)),
                    (t.read(Stack(64), 64), bfield(88)),
                    (t.read(Stack(80), 64), bfield(40)),
                ]
            ),
        )

    for t, _, _, checks in out.values():
        if t.pc in (END_ERROR, END_KEEP):
            checks["cleanup_live"] = retained(t)
    t = out["generation_error"][0]
    for empty in (True, False):
        q = t.at(END_ERROR).walk({0xB0B738}, (empty,))
        add(
            "error_output_" + str(int(empty)),
            q,
            "true",
            eq("outlen", bv(0)) if empty else nonzero("outlen"),
            zero=call_arguments(q, [] if empty else [(ZERO, ["out", bv(0), "outlen"])]),
            bank=retained(q),
            caller_writes=store_list(q, []),
        )
    t = q.at(0xB0B738).walk({0xB0B740})
    add(
        "error_owner_reset",
        t,
        "true",
        "true",
        reset=call_arguments(t, [(RESET, ["owner"])]),
        bank=retained(t),
    )
    # On the preserve-output route, the compiler folds the first work-buffer
    # guard into a separate branch after the reset. Both entries rejoin at +472.
    keep = out["decode_success"][0]
    for empty in (True, False):
        q = keep.at(END_KEEP).walk({0xB0B754}, (not empty,))
        calls = [(RESET, ["owner"])] + (
            [] if empty else [(ZERO, [bfield(0), bv(0), bfield(8)])]
        )
        add(
            "keep_reset_" + str(int(empty)),
            q,
            "true",
            eq(bfield(8), bv(0)) if empty else nonzero(bfield(8)),
            clear=call_arguments(q, calls),
            bank=retained(q),
            caller_writes=store_list(q, []),
        )
    for i, (beg, end, field, scale) in enumerate(
        [
            (0xB0B740, 0xB0B754, 0, 1),
            (0xB0B754, 0xB0B768, 16, 4),
            (0xB0B768, 0xB0B780, 32, 4),
            (0xB0B780, 0xB0B794, 48, 4),
            (0xB0B794, 0xB0B7A8, 64, 1),
            (0xB0B7A8, 0xB0B7C0, 80, 4),
        ]
    ):
        length = bfield(field + 8)
        for empty in (True, False):
            q = t.at(beg).walk({end}, (empty,))
            calls = (
                []
                if empty
                else [(ZERO, [bfield(field), bv(0), bytes_of(length, scale)])]
            )
            add(
                f"retire_{i}_{int(empty)}",
                q,
                "true",
                eq(length, bv(0)) if empty else nonzero(length),
                clear=call_arguments(q, calls),
                bank=retained(q),
                caller_writes=store_list(q, []),
            )
        t = q.external_return(end)
    q = t.at(0xB0B7C0).walk({None})
    out["caller_return"] = (
        q,
        "true",
        "true",
        {
            "original_abi": facts(
                [
                    (q.ret, "r30"),
                    (q.sp, Stack(208)),
                    *[(q.x[i], f"r{i}") for i in range(19, 31)],
                ]
            ),
            "caller_writes": store_list(q, []),
        },
    )
