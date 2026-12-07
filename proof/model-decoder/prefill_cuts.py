"""Symbolic path specifications at native validate, prefill and select boundaries."""

from first_max_machine import app, bv, eq, indexed, join
from prefill_machine import (
    CANCEL,
    MAXIMUM,
    POLL,
    RESET,
    STEP,
    VOCAB,
    ZERO,
    Stack,
    Trace,
    bits,
    cancel_law,
    minus,
    narrow,
    plus,
    rd,
    widen,
)

BASE, CLASSIFY, SCAN, BUFFERS = 0xB0DD10, 0xB0DD90, 0xB0DDC8, 0xB0DDE4
POLL_RET, PREFILL, LAST = 0xB0DE94, 0xB0DEF0, 0xB0DF48
ERROR, EMPTY, CLEAR, CLEAN = 0xB0DE0C, 0xB0DDBC, 0xB0DE10, 0xB0DE20

LEGAL = join(
    app("bvugt", "n", bv(0)), app("bvule", "n", "cap"), app("bvule", "cap", bv(2048))
)
IN_LOOP = join(LEGAL, app("bvult", "i", "n"))
LIVE = join(
    IN_LOOP,
    app("bvult", "n", "cap"),
    app("bvugt", "budget", bv(0)),
    app("bvule", "budget", "outlen"),
    eq("ln", bv(VOCAB)),
)
ROOM = minus("cap", "n")
NEXT = plus("i", 1)
TOKEN = rd(indexed("prompt", "i"), 32)
VALID_TOKEN = app("bvult", TOKEN, bv(VOCAB, 32))
FD = rd(rd("capture", 64), 32)
FD_PTR = bits(Stack(160))
YES = "true"


def same(a, b):
    return eq(bits(a), bits(b))


def facts(pairs):
    return join(*(same(a, b) for a, b in pairs))


def negate(p):
    return app("not", p)


def fixed(ok):
    return "true" if ok else "false"


def condition(t):
    return join(*t.conditions)


def outside_writes(t, wanted):
    actual = [(p, n, v) for p, n, v in t.stores if not isinstance(p, Stack)]
    if len(actual) != len(wanted):
        return "false"
    return join(
        *(
            join(same(p, a), fixed(n == w), same(v, b) if n == w else "false")
            for (p, n, v), (a, w, b) in zip(actual, wanted)
        )
    )


def result(t, tag, failure=False):
    return outside_writes(
        t,
        [
            (
                "result",
                8 if failure else 64,
                bv(tag if failure else 0, 8 if failure else 64),
            ),
            (plus("result", 8), 8, bv(255 if failure else tag, 8)),
        ],
    )


def size_bytes(n):
    return app("bvshl", n, bv(2))


def immediate_calls(t, expected):
    if [c[0] for c in t.calls] != [c[0] for c in expected]:
        return "false"
    checks = []
    for (_, a, f), (_, want, fields) in zip(t.calls, expected):
        checks.append(facts(zip(a, want)))
        checks.append(fixed(len(f) == len(fields)))
        checks.append(facts(zip(f, fields)))
    return join(*checks)


def poll_at(k):
    return POLL, [Stack(k), bv(1), bv(0)], [FD, bv(0x2000, 16), bv(0, 16)]


def saved(t):
    return facts((t.read(Stack(k), 64), f"r{r}") for k, r in enumerate_saved())


def enumerate_saved():
    return [
        (64, 29),
        (72, 30),
        (80, 28),
        (88, 27),
        (96, 26),
        (104, 25),
        (112, 24),
        (120, 23),
        (128, 22),
        (136, 21),
        (144, 20),
        (152, 19),
    ]


def common(t):
    return join(
        saved(t),
        same(t.sp, Stack(0)),
        fixed(
            all(
                0 <= p.offset and p.offset + n // 8 <= 160
                for p, n, _ in t.stores
                if isinstance(p, Stack)
            )
        ),
        facts(
            [
                (t.x[21], "owner"),
                (t.x[23], "result"),
                (t.x[24], "out"),
                (t.x[25], "outlen"),
                (t.x[26], size_bytes("outlen")),
                (t.x[29], Stack(64)),
                (t.x[20], "ln"),
                (t.read(Stack(32), 64), "budget"),
                (t.read(Stack(160), 64), "capture"),
            ]
        ),
    )


def cleanup(t):
    return facts([(t.x[19], "logits"), (t.x[22], size_bytes("ln"))])


def start(program):
    t = Trace(program, BASE)
    t.x[:9] = [
        "owner",
        "prompt",
        "n",
        "out",
        "outlen",
        "logits",
        "ln",
        "budget",
        "result",
    ]
    t.stack[160, 64] = "capture"
    return t


def groups(program):
    groups = {}

    def add(label, t, pre, want, **goals):
        groups[label] = (t, pre, {"exact_path": eq(condition(t), want), **goals})

    for out_empty in (True, False):
        for log_empty in (True, False):
            t = start(program).run({CLASSIFY}, (out_empty, log_empty))
            zero = lambda n, flag: eq(n, bv(0)) if flag else app("distinct", n, bv(0))
            expect = [(RESET, ["owner"], [])]
            if not out_empty:
                expect.append((ZERO, ["out", bv(0), size_bytes("outlen")], []))
            if not log_empty:
                expect.append((ZERO, ["logits", bv(0), size_bytes("ln")], []))
            add(
                f"reset_clear_{int(out_empty)}{int(log_empty)}",
                t,
                YES,
                join(zero("outlen", out_empty), zero("ln", log_empty)),
                calls=immediate_calls(t, expect),
                frame=common(t),
                arguments=facts(
                    [
                        (t.x[19], "logits"),
                        (t.x[22], size_bytes("ln")),
                        (t.x[27], "prompt"),
                        (t.x[28], "n"),
                        (t.read(Stack(24), 64), "capture"),
                    ]
                ),
                caller_writes=outside_writes(t, []),
            )
    entry = t
    t = entry.at(CLASSIFY).run({EMPTY}, (True,))
    add(
        "empty_prompt",
        t,
        YES,
        eq("n", bv(0)),
        code=result(t, 5, True),
        cleanup=cleanup(t),
        frame=common(t),
        no_reads=fixed(not t.loads),
    )
    t = entry.at(CLASSIFY).run({ERROR}, (False, False))
    cap_read = eq(rd(plus("owner", 96), 64), "cap")
    add(
        "prompt_too_long",
        t,
        cap_read,
        join(app("distinct", "n", bv(0)), app("bvugt", "n", "cap")),
        code=result(t, 6, True),
        cleanup=cleanup(t),
        frame=common(t),
    )
    t = entry.at(CLASSIFY).run({SCAN}, (False, True))
    add(
        "begin_validation",
        t,
        cap_read,
        join(app("distinct", "n", bv(0)), app("bvule", "n", "cap")),
        frame=common(t),
        scan_args=facts(
            [
                (t.x[8], bv(0)),
                (t.x[27], "prompt"),
                (t.x[28], "n"),
                (t.x[22], "cap"),
                (t.read(Stack(40), 64), size_bytes("ln")),
            ]
        ),
        caller_writes=outside_writes(t, []),
    )
    # The begin-validation post proves the owner-field expression equals cap.
    scan = t.at(SCAN)
    scan.x[22] = "cap"
    for label, branches, dest, guard in [
        ("invalid_token", (True,), ERROR, negate(VALID_TOKEN)),
        (
            "validate_next",
            (False, True),
            SCAN,
            join(VALID_TOKEN, app("bvult", NEXT, "n")),
        ),
        (
            "validate_complete",
            (False, False),
            BUFFERS,
            join(VALID_TOKEN, eq(NEXT, "n")),
        ),
    ]:
        t = scan.at(SCAN)
        t.x[8] = "i"
        t.run({dest}, branches)
        q = {
            "reads_prompt": fixed(t.loads == [(indexed("prompt", "i"), 32)]),
            "frame": common(t),
            "prompt_live": facts([(t.x[27], "prompt"), (t.x[28], "n")]),
        }
        if dest == ERROR:
            q.update(code=result(t, 7, True), cleanup=cleanup(t))
        else:
            q.update(
                index=same(t.x[8], NEXT),
                cap=same(t.x[22], "cap"),
                retained=facts(
                    [
                        (t.x[19], "logits"),
                        (t.read(Stack(24), 64), "capture"),
                        (t.read(Stack(40), 64), size_bytes("ln")),
                    ]
                ),
                caller_writes=outside_writes(t, []),
                strict_rank=app("bvult", minus("n", NEXT), minus("n", "i")),
            )
        add(label, t, IN_LOOP, guard, **q)
    buffers = t
    for label, branches, dest, guard, tag in [
        ("output_buffer", (False,), ERROR, app("bvult", "outlen", "budget"), 8),
        (
            "logits_buffer",
            (True, True),
            ERROR,
            join(app("bvuge", "outlen", "budget"), app("distinct", "ln", bv(VOCAB))),
            9,
        ),
        (
            "initial_poll",
            (True, False),
            POLL_RET,
            join(app("bvuge", "outlen", "budget"), eq("ln", bv(VOCAB))),
            0,
        ),
    ]:
        t = buffers.at(BUFFERS).run({dest}, branches)
        q = {"frame": common(t)}
        if tag:
            q.update(
                code=result(t, tag, True),
                cleanup=cleanup(t),
                calls=immediate_calls(t, []),
            )
        else:
            q.update(
                calls=immediate_calls(t, [poll_at(48)]),
                logits=same(t.read(Stack(16), 64), "logits"),
                saved_extent=same(t.read(Stack(40), 64), size_bytes("ln")),
                caller_writes=outside_writes(t, []),
                kept=facts([(t.x[22], "cap"), (t.x[27], "prompt"), (t.x[28], "n")]),
            )
        add(label, t, LEGAL, guard, **q)
    before = t
    neg = app("bvslt", narrow("status", 32), bv(0, 32))
    hang = app(
        "distinct", app("bvand", narrow("events", 16), bv(0x2038, 16)), bv(0, 16)
    )
    poll_ok = negate(cancel_law())
    # Stop after the result stores, before cleanup's output-length branch.
    cancel_post = 0xB0DF68
    for label, branches, dest, guard, tag in [
        ("initial_poll_error", (True,), cancel_post, neg, 3),
        ("initial_poll_event", (False, True), cancel_post, join(negate(neg), hang), 3),
        (
            "zero_budget",
            (False, False, True),
            CLEAN,
            join(poll_ok, eq("budget", bv(0))),
            1,
        ),
        (
            "full_context",
            (False, False, False, False),
            CLEAN,
            join(poll_ok, app("distinct", "budget", bv(0)), eq("n", "cap")),
            2,
        ),
        (
            "begin_prefill",
            (False, False, False, True),
            PREFILL,
            join(poll_ok, app("distinct", "budget", bv(0)), app("bvult", "n", "cap")),
            None,
        ),
    ]:
        t = before.at(POLL_RET).run({dest}, branches)
        q = {"frame": common(t)}
        if tag is not None:
            q.update(code=result(t, tag), cleanup=cleanup(t))
        else:
            q.update(
                counter=same(t.x[19], "n"),
                decoder=same(t.x[21], "owner"),
                pointer=same(t.x[27], "prompt"),
                live=facts(
                    [
                        (t.x[28], "n"),
                        (t.x[22], "cap"),
                        (t.read(Stack(24), 64), "capture"),
                        (t.read(Stack(16), 64), "logits"),
                        (t.read(Stack(8), 64), ROOM),
                    ]
                ),
                caller_writes=outside_writes(t, []),
            )
        add(label, t, LEGAL, guard, **q)
    loop = t
    step_call = (STEP, ["owner", widen(TOKEN, 32), "logits", bv(VOCAB)], [])
    for label, branches, dest, guard, stepped in [
        ("prefill_poll_error", (True,), cancel_post, neg, False),
        (
            "prefill_poll_event",
            (False, True),
            cancel_post,
            join(negate(neg), hang),
            False,
        ),
        (
            "prefill_next",
            (False, False, True),
            PREFILL,
            join(poll_ok, app("bvult", NEXT, "n")),
            True,
        ),
        (
            "prefill_last",
            (False, False, False),
            LAST,
            join(poll_ok, eq(NEXT, "n")),
            True,
        ),
    ]:
        t = loop.at(PREFILL)
        t.x[19] = minus("n", "i")
        t.x[27] = indexed("prompt", "i")
        t.run({dest}, branches)
        q = {
            "frame": common(t),
            "calls": immediate_calls(
                t, [poll_at(56)] + ([step_call] if stepped else [])
            ),
        }
        if stepped:
            q.update(
                counter=same(t.x[19], minus("n", NEXT)),
                pointer=same(t.x[27], indexed("prompt", NEXT)),
                strict_rank=app("bvult", t.x[19], minus("n", "i")),
                retained=facts(
                    [
                        (t.x[22], "cap"),
                        (t.x[28], "n"),
                        (t.read(Stack(16), 64), "logits"),
                        (t.read(Stack(8), 64), ROOM),
                        (t.read(Stack(24), 64), "capture"),
                        (t.read(Stack(40), 64), size_bytes("ln")),
                    ]
                ),
                caller_writes=outside_writes(t, []),
            )
        else:
            q.update(code=result(t, 3), cleanup=cleanup(t))
        add(label, t, LIVE, guard, **q)
    last = t
    for label, take, dest, guard in [
        ("cancel_before_select", False, cancel_post, cancel_law()),
        ("first_selector", True, MAXIMUM, poll_ok),
    ]:
        t = last.at(LAST).run({dest}, (take,))
        q = {
            "frame": common(t),
            "poll": immediate_calls(t, [(CANCEL, [Stack(160)], [])]),
        }
        if dest == MAXIMUM:
            q.update(
                selector_args=facts(
                    [(t.x[0], "logits"), (t.x[1], bv(VOCAB)), (t.x[30], bv(0xB0DFA0))]
                ),
                invariant=facts(
                    [
                        (t.x[19], bv(0)),
                        (t.x[20], bv(VOCAB)),
                        (t.x[22], minus(ROOM, bv(1))),
                        (t.x[28], bv(151643)),
                        (t.read(Stack(24), 64), minus("budget", bv(1))),
                        (t.read(Stack(8), 64), ROOM),
                        (t.read(Stack(16), 64), "logits"),
                    ]
                ),
                caller_writes=outside_writes(t, []),
            )
        else:
            q.update(code=result(t, 3), cleanup=cleanup(t))
        add(label, t, LIVE, guard, **q)

    # Feed the proved raw selector return and preserved high registers into
    # the caller at its actual first BL continuation (generated index zero).
    for ok in (True, False):
        t = groups["first_selector"][0].at(0xB0DFA0)
        for r in range(8, 16):
            t.x[r] = f"r{r}"
        t.x[0] = (
            app("bvor", app("bvshl", "best", bv(32)), bv(0xA00)) if ok else bv(0xA01)
        )
        if ok:
            t.run({0xB0DFB8}, (False, False))
            add(
                "published_first_choice",
                t,
                join(LIVE, app("bvult", "best", bv(VOCAB))),
                YES,
                first_word=outside_writes(t, [("out", 32, narrow("best", 32))]),
                outgoing=facts(
                    [
                        (t.x[27], "best"),
                        (t.x[19], bv(0)),
                        (t.x[9], "budget"),
                        (t.x[28], bv(151643)),
                        (t.x[22], minus(ROOM, bv(1))),
                        (t.read(Stack(24), 64), minus("budget", bv(1))),
                        (t.read(Stack(8), 64), ROOM),
                        (t.read(Stack(16), 64), "logits"),
                    ]
                ),
                frame=common(t),
            )
        else:
            t.run({ERROR}, (True,))
            add(
                "first_nonfinite",
                t,
                LIVE,
                YES,
                code=result(t, 10, True),
                cleanup=cleanup(t),
                frame=common(t),
            )
    # Called by address of the original stack argument after prompt consumption.
    t = Trace(program, CANCEL)
    t.sp = Stack(0)
    t.x[0] = Stack(160)
    t.stack[160, 64] = "capture"
    t.run({None})
    add(
        "out_of_line_poll",
        t,
        YES,
        YES,
        calls=immediate_calls(t, [poll_at(-24)]),
        result=same(t.x[0], app("ite", cancel_law(), bv(1), bv(0))),
        abi=facts(
            [
                (t.sp, Stack(0)),
                (t.ret, "r30"),
                *[(t.x[r], f"r{r}") for r in range(19, 30)],
            ]
        ),
        caller_writes=outside_writes(t, []),
    )
    # Trace the three independently compiled output-empty tests following each
    # form of record publication. No instruction on these edges overwrites it.
    for label, base, point, positive_taken in [
        ("empty_cleanup", groups["empty_prompt"][0], EMPTY, True),
        ("error_cleanup", groups["invalid_token"][0], ERROR, False),
        ("cancel_cleanup", groups["prefill_poll_error"][0], cancel_post, True),
    ]:
        for nonempty in (False, True):
            target = CLEAR if nonempty else CLEAN
            t = base.at(point).run({target}, (positive_taken == nonempty,))
            guard = app("distinct" if nonempty else "=", "outlen", bv(0))
            add(
                label + ("_clear" if nonempty else "_reset"),
                t,
                YES,
                guard,
                retained=cleanup(t),
                frame=common(t),
                caller_writes=outside_writes(t, []),
                calls=immediate_calls(t, []),
            )
    return groups
