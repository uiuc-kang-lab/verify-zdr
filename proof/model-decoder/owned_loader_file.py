"""Bind File::read, its Linux musl cancellation paths, and the successful read classifier."""

from chat_format_cuts import bank, same, stores
from first_max_machine import app, bv, eq
from kv_lifetime_machine import require
from prefill_machine import Stack, plus, rd
from response_frame_syscall import ASM, SocketTrace
from transport_seal_state import returned


def file_claims(program, trace, names, check):
    names.update(("buf", "tls", "rc"))
    f = trace(program, 0xB6E970)
    f.sp = Stack(32)
    f.x[:3] = ["reader", "buf", "n"]
    raw_fd = rd("reader", 32)
    fd = app("(_ sign_extend 32)", raw_fd)
    native = f.path({0xB8FDA0})
    check(
        "file.read",
        native,
        args=bank(native, {0: app("(_ zero_extend 32)", raw_fd), 1: "buf", 2: "n"}),
    )
    # SocketTrace already implements the shared libc cancellation prologue.
    m = SocketTrace(program, 0xB8FDA0)
    m.sp = Stack(16)
    m.x[:3] = native.x[:3]
    cp = m.path({0xB8DAB0})
    check(
        "file.musl",
        cp,
        args=bank(
            cp, {0: bv(63), 1: fd, 2: "buf", 3: "n", 4: bv(0), 5: bv(0), 6: bv(0)}
        ),
    )
    cp = cp.at(cp.pc).path({0xB8DE9C})
    disabled = rd(plus("tls", -152), 8)
    pending = rd(plus("tls", -156), 32)
    args = {8: bv(63), 0: fd, 1: "buf", 2: "n", 3: bv(0), 4: bv(0), 5: bv(0)}
    fast = cp.at(cp.pc).path({0xB8DF3C}, [0xB8DECC])
    check(
        "file.direct_trap",
        fast,
        guard=eq(disabled, bv(1, 8)),
        args=bank(fast, args),
        writes=stores(fast, []),
    )
    for label, choices, when in (
        ("enabled", [0xB8DEC0], eq(disabled, bv(0, 8))),
        ("other", [], app("bvugt", disabled, bv(1, 8))),
    ):
        enter = cp.at(cp.pc).path({ASM}, choices)
        check(
            "file.cancel_" + label,
            enter,
            guard=when,
            args=bank(
                enter,
                {
                    0: plus("tls", -156),
                    1: bv(63),
                    2: fd,
                    3: "buf",
                    4: "n",
                    5: bv(0),
                    6: bv(0),
                },
            ),
        )
    svc = enter.at(ASM).path({0xB8E08C})
    check(
        "file.cancellable_trap",
        svc,
        guard=eq(pending, bv(0, 32)),
        args=bank(svc, args),
        writes=stores(svc, []),
    )
    cancel = enter.at(ASM).path({0xB8DDA8}, [0xB8E06C])
    check(
        "file.cancel_before_trap",
        cancel,
        guard=app("distinct", pending, bv(0, 32)),
        writes=stores(cancel, []),
    )
    for pc in (0xB8DF3C, 0xB8E08C):
        require(
            program[pc].mnemonic == "svc" and program[pc].op_str == "#0",
            "expected SVC #0",
        )
    after = svc.at(0xB8E090)
    after.x[0] = "rc"
    after.path({None})
    check(
        "file.cancel_asm_ret",
        after,
        returns=same((after.ret, bv(0xB8DEF0)), (after.x[0], "rc")),
    )
    for label, state, pc, choices in (
        ("direct", fast, 0xB8DF40, ()),
        ("cancellable", svc, 0xB8DEF0, [0xB8DEF8]),
    ):
        back = state.at(pc)
        back.x[0] = "rc"
        back.path({None}, choices)
        good = app("bvsge", "rc", bv(0))
        check(
            "file." + label + "_count",
            back,
            good,
            returns=same((back.ret, bv(0xB8FDCC)), (back.x[0], "rc")),
        )
        wrapper = back.at(0xB8FDCC).path({0xB86B54})
        done = wrapper.at(wrapper.pc).path({None})
        check(
            "file." + label + "_libc",
            done,
            good,
            returns=same((done.x[0], "rc"), (done.ret, "r30"), (done.sp, Stack(16))),
        )
    s = returned(native, 0xB6E980)
    s.x[0] = "rc"
    s.path({None})
    check("file.ok", s, app("bvsge", "rc", bv(0)), args=bank(s, {0: bv(0), 1: "rc"}))
    step = trace(program, 0xB41554)
    step.x[0], step.x[1], step.x[8] = s.x[0], s.x[1], "out"
    step.path({None}, [0xB41558])
    check(
        "file.progress",
        step,
        app("bvsge", "rc", bv(0)),
        step=stores(step, [(plus("out", 8), 64, "rc"), ("out", 8, bv(0, 8))]),
    )
