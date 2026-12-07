"""Musl SIGCHLD kernel action and the cancellation routes of openat."""

from chat_format_cuts import bank, same
from first_max_machine import app, bv, eq
from kv_lifetime_machine import require
from prefill_machine import Stack, narrow, plus, rd, widen
from transport_seal_state import returned
from response_frame_syscall import ASM, SocketTrace


def signal_action(action, check):
    # The caller and both nested libc frames are live through this same path.
    core = action.at(action.pc).path({0xB8A050})
    check(
        "sigaction.dispatch", core, args=bank(core, {0: bv(17), 1: Stack(16), 2: bv(0)})
    )
    copy = core.at(core.pc).path({0xB8D220}, [0xB8A07C])
    check(
        "sigaction.mask_copy",
        copy,
        args=bank(copy, {0: Stack(-120), 1: Stack(24), 2: bv(8)}),
    )
    done = copy.at(copy.pc).path({None}, [0xB8D23C])
    check(
        "sigaction.copy_return",
        done,
        returns=same((done.ret, bv(0xB8A18C)), (done.read(Stack(-120), 64), bv(0))),
    )
    svc = done.at(0xB8A18C).path({0xB8A1A8})
    check(
        "rt_sigaction",
        svc,
        args=bank(svc, {8: bv(134), 0: bv(17), 1: Stack(-144), 2: bv(0), 3: bv(8)}),
        kernel_action=same(
            *[
                (svc.read(Stack(-144 + 8 * i), 64), bv(v))
                for i, v in enumerate((0, 0x4000000, 0xB8A2AC, 0))
            ]
        ),
    )
    normalized_return("rt_sigaction", svc, 0xB8A1C0, 0xB8A228, check, narrow_input=True)
    wrapper = core.at(0xB8A228)
    wrapper.x[0] = "rc"
    wrapper.path({None})
    check(
        "sigaction.libc_ret",
        wrapper,
        result=same(
            (wrapper.get("w0"), narrow("rc", 32)),
            (wrapper.ret, bv(0xB0C90C)),
            (wrapper.sp, Stack(0)),
        ),
    )
    require(
        svc.program[svc.pc].mnemonic == "svc" and svc.program[svc.pc].op_str == "#0",
        "missing rt_sigaction trap",
    )


def cancellation(program, openat, check):
    cp = SocketTrace(program, openat.pc)
    cp.x[:7] = openat.x[:7]
    dispatcher = cp.path({0xB8DE9C})
    args = {
        8: bv(56),
        0: bv(-100),
        1: bv(0x202BC7),
        2: bv(0xA0002),
        3: bv(0),
        4: bv(0),
        5: bv(0),
    }
    disabled = rd(plus("tls", -152), 8)
    direct = dispatcher.at(dispatcher.pc).path({0xB8DF3C}, [0xB8DECC])
    check("openat.direct", direct, eq(disabled, bv(1, 8)), args=bank(direct, args))
    for label, choice, guard in (
        ("enabled", [0xB8DEC0], eq(disabled, bv(0, 8))),
        ("other", [], app("bvugt", disabled, bv(1, 8))),
    ):
        enter = dispatcher.at(dispatcher.pc).path({ASM}, choice)
        check(
            "openat." + label,
            enter,
            guard,
            args=bank(
                enter,
                {
                    0: plus("tls", -156),
                    1: bv(56),
                    2: bv(-100),
                    3: bv(0x202BC7),
                    4: bv(0xA0002),
                    5: bv(0),
                    6: bv(0),
                    7: bv(0),
                },
            ),
        )
    pending = rd(plus("tls", -156), 32)
    svc = enter.at(ASM).path({0xB8E08C})
    check("openat.cancellable", svc, eq(pending, bv(0, 32)), args=bank(svc, args))
    stopped = enter.at(ASM).path({0xB8DDA8}, [0xB8E06C])
    check("openat.cancel", stopped, app("distinct", pending, bv(0, 32)))
    for pc in (0xB8DF3C, 0xB8E08C):
        require(
            program[pc].mnemonic == "svc" and program[pc].op_str == "#0",
            "missing musl openat trap",
        )


def sysreturns(trace, program, check):
    # Musl recognizes exactly [-4095,-1]. Capture the single TLS errno store.

    r = trace(program, 0xB86B54)
    r.sp, r.x[0] = Stack(32), "rc"
    error = app("bvugt", "rc", bv(-4096))
    good = r.at(r.pc).path({None})
    check(
        "sysret.pass",
        good,
        app("not", error),
        result=same((good.x[0], "rc"), (good.ret, "r30"), (good.sp, Stack(32))),
    )
    loc = r.path({0xB86804}, [0xB86B68])
    check("sysret.errno", loc, error)
    ptr = loc.at(loc.pc).path({None})
    check(
        "sysret.errno_address",
        ptr,
        result=same((ptr.x[0], plus("tls", -164)), (ptr.ret, bv(0xB86B7C))),
    )
    end = ptr.at(0xB86B7C).path({None})
    check(
        "sysret.minus_one",
        end,
        writes=[(plus("tls", -164), 32, app("bvneg", narrow("rc", 32)))],
        result=same((end.x[0], bv(-1)), (end.ret, "r30"), (end.sp, Stack(32))),
    )


def close_call(call, check, nonnegative):

    fd = widen(narrow("fd", 32), 32)
    aio = call.at(call.pc).path({0xB85E74})
    check("close.aio", aio, args=bank(aio, {0: fd}))
    live = app("distinct", rd(bv(0xBC2110), 32), bv(0, 32))
    end = aio.at(aio.pc).path({None})
    check(
        "close.no_aio",
        end,
        app("not", live),
        args=bank(end, {0: fd}),
        ret=eq(end.ret, bv(0xB8FBD8)),
    )
    cancel = aio.at(aio.pc).path({0xB85D3C}, [0xB85E90])
    check("close.aio_cleanup", cancel, live, args=bank(cancel, {0: fd, 1: bv(0)}))
    end = returned(cancel, 0xB85EA8).path({None})
    check(
        "close.after_aio", end, args=bank(end, {0: fd}), ret=eq(end.ret, bv(0xB8FBD8))
    )
    close = end.at(0xB8FBD8).path({0xB8DAB0})
    check(
        "close.linux",
        close,
        pre=nonnegative,
        args=bank(close, {0: bv(57), 1: fd, **{i: bv(0) for i in range(2, 7)}}),
    )
    # For syscall 57, any nonzero disable flag selects musl's direct syscall.
    cp = SocketTrace(close.program, close.pc)
    cp.x[:7] = close.x[:7]
    dispatch = cp.path({0xB8DE9C})
    disabled = rd(plus("tls", -152), 8)
    direct = dispatch.at(dispatch.pc).path({0xB8DF3C}, [0xB8DECC])
    kernel = {8: bv(57), 0: fd, **{i: bv(0) for i in range(1, 6)}}
    check(
        "close.direct",
        direct,
        app("distinct", disabled, bv(0, 8)),
        nonnegative,
        args=bank(direct, kernel),
    )
    enter = dispatch.at(dispatch.pc).path({ASM}, [0xB8DEC0])
    check(
        "close.cancellation",
        enter,
        eq(disabled, bv(0, 8)),
        nonnegative,
        args=bank(
            enter,
            {0: plus("tls", -156), 1: bv(57), 2: fd, **{i: bv(0) for i in range(3, 8)}},
        ),
    )
    svc = enter.at(ASM).path({0xB8E08C})
    check(
        "close.cancellable",
        svc,
        eq(rd(plus("tls", -156), 32), bv(0, 32)),
        nonnegative,
        args=bank(svc, kernel),
    )


def open_result(openat, check):
    # O_CLOEXEC gets a follow-up F_SETFD. That return value cannot replace the
    # openat descriptor. Kernel errors bypass this follow-up.

    t = returned(openat, 0xB86B1C)
    t.x[0] = "rc"
    word = narrow("rc", 32)
    incoming = app("(_ sign_extend 32)", word)
    ok = app("bvsge", word, bv(0, 32))
    failed = t.at(t.pc).path({0xB86B54}, [0xB86B24])
    check("openat.error_ret", failed, app("not", ok), args=bank(failed, {0: incoming}))
    ctl = t.at(t.pc).path({0xB86B3C})
    check(
        "openat.setfd",
        ctl,
        ok,
        args=bank(ctl, {8: bv(25), 0: incoming, 1: bv(2), 2: bv(1)}),
    )
    require(
        ctl.program[ctl.pc].mnemonic == "svc" and ctl.program[ctl.pc].op_str == "#0",
        "missing F_SETFD trap",
    )
    after = ctl.at(0xB86B40)
    after.x[0] = "r17"  # arbitrary fcntl result
    after.path({0xB86B54})
    check("openat.preserve_fd", after, args=bank(after, {0: incoming}))
    back = returned(after, 0xB86B44)
    back.x[0] = "rc"
    back.path({None})
    check(
        "openat.libc_ret",
        back,
        result=same((back.ret, bv(0xB0C970)), (back.x[0], "rc"), (back.sp, Stack(0))),
    )


def normalized_return(label, trap, bl, target, check, guard="true", narrow_input=False):
    # Execute every instruction between the Linux trap and libc normalization.
    # Successful fd/status values and Linux errno values fit in a signed word.

    after = trap.at(trap.pc + 4)
    after.x[0] = "rc"
    after.path({0xB86B54})
    signed_word = app("(_ sign_extend 32)", narrow("rc", 32))
    raw = signed_word if narrow_input else "rc"
    check(
        label + ".normalizer", after, guard, args=bank(after, {0: raw, 30: bv(bl + 4)})
    )
    normalized = app("ite", app("bvugt", raw, bv(-4096)), bv(-1), raw)
    back = returned(after, bl)
    back.x[0] = normalized
    back.path({None})
    link = bv(target) if target is not None else "r30"
    check(
        label + ".caller_ret",
        back,
        result=same((back.get("w0"), narrow(normalized, 32)), (back.ret, link)),
    )
