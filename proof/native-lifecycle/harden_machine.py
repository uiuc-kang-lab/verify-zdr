"""Symbolic transfer of the compiled Linux bootstrap and its syscall arguments."""

from capstone.arm64 import ARM64_OP_IMM
from chat_format_cuts import bank, same, stores
from first_max_machine import app, bv, eq, join
from harden_linux import (
    cancellation,
    close_call,
    normalized_return,
    open_result,
    signal_action,
    sysreturns,
)
from kv_lifetime_machine import register, require
from owned_loader_machine import LoaderTrace, restored
from prefill_machine import Stack, bits, narrow, plus, rd, widen
from transport_seal_state import returned

HARDEN, SETLIMIT, DUMP, EMPTY, ACTION = 0xB0C890, 0xB896B8, 0xB86CAC, 0xB8A320, 0xB8A1F8
SYSCALL, OPEN, DUP, CLOSE, ERR, INSTALL = (
    0xB8974C,
    0xB86AB8,
    0xB8FC30,
    0xB8FBCC,
    0xB86804,
    0xB97EE4,
)
NULL_NAME = 0x202BC7


class HardenTrace(LoaderTrace):
    def walk(self, stops, decisions=()):
        i = self.program[self.pc]
        op, a = i.mnemonic, i.operands
        if (
            op == "add"
            and a[2].type != ARM64_OP_IMM
            and isinstance(self.get(register(i, a[1])), Stack)
        ):
            # The eight-byte memcpy computes both ends from the actual size register.
            size = self.get(register(i, a[2]))
            require(
                not decisions and size == bv(8) and not a[2].shift.value,
                "nonconstant stack extent",
            )
            self.put(register(i, a[0]), plus(self.get(register(i, a[1])), 8))
            self.pc += 4
            return self
        if op in ("adr", "orr", "cmn", "nop", "cmp", "ccmp", "tst", "dmb", "mrs"):
            require(not decisions, "conditional decision at arithmetic instruction")

            def reg(k):
                return register(i, a[k])

            if op == "dmb":
                require(i.op_str == "ish", "unexpected barrier")
            elif op == "mrs":
                require(i.op_str == "x0, tpidr_el0", "unexpected TLS register")
                self.x[0] = "tls"
            elif op == "adr":
                self.put(reg(0), bv(a[1].imm))
            elif op == "orr":
                width = 32 if reg(0).startswith("w") else 64
                require(a[2].type == ARM64_OP_IMM, "expected immediate bitwise OR")
                self.put(
                    reg(0), app("bvor", bits(self.get(reg(1))), bv(a[2].imm, width))
                )
            elif op == "ccmp":
                require(
                    a[1].type == ARM64_OP_IMM and a[2].imm == 0,
                    "unexpected conditional compare",
                )
                # Immediate NZCV=0 has C=0, hence LS is true on the fallback.
                lhs = self.get(reg(0))
                if i.op_str.endswith(", ls"):
                    self.flags = {
                        "ls": app(
                            "ite",
                            self.flags["ls"],
                            app("bvule", lhs, bv(a[1].imm, 32)),
                            "true",
                        )
                    }
                else:
                    require(i.op_str.endswith(", ne"), "unexpected CCMP condition")
                    self.flags = {
                        "eq": app(
                            "ite", self.flags["ne"], eq(lhs, bv(a[1].imm, 32)), "false"
                        )
                    }
            elif op == "tst":
                width = 32 if reg(0).startswith("w") else 64
                require(a[1].type == ARM64_OP_IMM, "nonconstant bit mask")
                z = eq(
                    app("bvand", self.get(reg(0)), bv(a[1].imm, width)), bv(0, width)
                )
                self.flags = {"eq": z, "ne": app("not", z)}
            elif op in ("cmp", "cmn"):
                width = 32 if reg(0).startswith("w") else 64
                left = bits(self.get(reg(0)))
                right = (
                    bv(a[1].imm << a[1].shift.value, width)
                    if a[1].type == ARM64_OP_IMM
                    else bits(self.get(reg(1)))
                )
                if op == "cmn":
                    zero = eq(app("bvadd", left, right), bv(0, width))
                    self.flags = {
                        "eq": zero,
                        "ne": app("not", zero),
                        "hi": app("bvugt", left, app("bvneg", right)),
                    }
                else:
                    zero = eq(left, right)
                    self.flags = {
                        "eq": zero,
                        "ne": app("not", zero),
                        "lo": app("bvult", left, right),
                        "ls": app("bvule", left, right),
                        "hi": app("bvugt", left, right),
                    }
            self.pc += 4
            return self
        return super().walk(stops, decisions)


def claims(program):
    names = {"frame", "rc", "fd", "target"} | {f"r{i}" for i in range(31)}
    rows = {}

    def check(label, state, guard="true", pre="true", writes=(), **properties):
        names.update(state.fresh)
        require(not state.calls, "unexpected opaque call in " + label)
        path = join(*state.conditions)
        rows[label + ".reachable"] = join(pre, path)
        rows[label + ".route"] = join(pre, app("distinct", path, guard))
        properties["writes"] = stores(state, writes)
        for k, v in properties.items():
            rows[label + "." + k] = join(pre, path, app("not", v))

    def result(call, at, value="rc"):
        state = returned(call, at)
        state.x[0] = value
        return state

    def finish(label, t, guard, value, pre="true"):
        check(label, t, guard, pre, abi=restored(t, 208), value=eq(t.x[0], bv(value)))

    def failed_and_continued(
        label,
        call,
        pc,
        next_target,
        successful,
        branch_success=False,
        failed_pc=ERR,
        value="rc",
    ):
        t = result(call, pc, value)
        b = pc + 4
        failed = t.at(b).path({failed_pc}, [] if branch_success else [b])
        check(label + ".failure", failed, app("not", successful))
        ok = t.path({next_target}, [b] if branch_success else [])
        return ok

    t = HardenTrace(program, HARDEN)
    t.sp = Stack(208)
    lim = t.path({SETLIMIT})
    check(
        "core",
        lim,
        args=bank(lim, {0: bv(4), 1: Stack(0)}),
        limits=same((lim.read(Stack(0), 64), bv(0)), (lim.read(Stack(8), 64), bv(0))),
    )
    svc = lim.at(SETLIMIT).path({0xB896DC})
    check(
        "prlimit64",
        svc,
        args=bank(svc, {8: bv(261), 0: bv(0), 1: bv(4), 2: Stack(0), 3: bv(0)}),
    )
    normalized_return(
        "prlimit64",
        svc,
        0xB896EC,
        0xB0C8B0,
        check,
        guard=app("distinct", narrow("rc", 32), bv(-38, 32)),
        narrow_input=True,
    )
    zero = eq(narrow("rc", 32), bv(0, 32))
    pr = failed_and_continued("core", lim, 0xB0C8AC, DUMP, zero)
    check(
        "dumpable",
        pr,
        zero,
        args=bank(pr, {0: bv(4), **{i: bv(0) for i in range(1, 5)}}),
    )
    svc = pr.at(DUMP).path({0xB86CDC})
    check(
        "prctl",
        svc,
        args=bank(svc, {8: bv(167), 0: bv(4), **{i: bv(0) for i in range(1, 5)}}),
    )
    normalized_return("prctl", svc, 0xB86CE0, 0xB0C8CC, check)
    empty = failed_and_continued("dumpable", pr, 0xB0C8C8, EMPTY, zero)

    def clear_action(s):
        return join(*(eq(s.read(Stack(i), 8), bv(0, 8)) for i in range(16, 168)))

    check(
        "empty",
        empty,
        zero,
        args=bank(empty, {0: Stack(24)}),
        action=clear_action(empty),
    )
    # The action is fully zero before calling sigemptyset. Inspect all writes of
    # that helper at its actual pointer, then carry its one zero word into the caller.
    e = empty.at(EMPTY).path({None})
    names.update(e.fresh)
    rows["sigemptyset.writes"] = app("not", stores(e, [(bits(Stack(24)), 64, bv(0))]))
    rows["sigemptyset.return"] = app(
        "not", same((e.ret, bv(0xB0C8F8)), (e.x[0], bv(0)))
    )
    action = failed_and_continued("empty", empty, 0xB0C8F4, ACTION, zero)
    action.store(Stack(24), 64, bv(0))
    check(
        "sigchld",
        action,
        zero,
        args=bank(action, {0: bv(17), 1: Stack(16), 2: bv(0)}),
        action=clear_action(action),
    )
    signal_action(action, check)
    close_range = failed_and_continued("sigchld", action, 0xB0C908, SYSCALL, zero)
    check(
        "close_range",
        close_range,
        zero,
        args=bank(close_range, {0: bv(436), 1: bv(3), 2: bv(0xFFFFFFFF), 3: bv(0)}),
    )
    svc = close_range.at(SYSCALL).path({0xB89798})
    check(
        "close_range.svc",
        svc,
        args=bank(svc, {8: bv(436), 0: bv(3), 1: bv(0xFFFFFFFF), 2: bv(0)}),
    )
    normalized_return("close_range", svc, 0xB8979C, 0xB0C924, check)
    success_range = eq("rc", bv(0))
    opened = failed_and_continued(
        "close_range", close_range, 0xB0C920, OPEN, success_range, True
    )
    check(
        "open",
        opened,
        success_range,
        args=bank(opened, {0: bv(NULL_NAME), 1: bv(0x80002)}),
    )
    openat = opened.at(OPEN).path({0xB8DAB0}, [0xB86AE4])
    check(
        "openat",
        openat,
        args=bank(
            openat, {0: bv(56), 1: bv(-100), 2: bv(NULL_NAME), 3: bv(0xA0002), 4: bv(0)}
        ),
    )
    fd = widen(narrow("fd", 32), 32)
    nonnegative = app("bvsge", narrow("fd", 32), bv(0, 32))
    dup = failed_and_continued("open", opened, 0xB0C96C, DUP, nonnegative, value="fd")
    check(
        "dup.0",
        dup,
        nonnegative,
        args=bank(dup, {1: bv(0), 19: fd}),
        oldfd=eq(dup.get("w0"), narrow("fd", 32)),
    )
    ok = app("bvsge", narrow("rc", 32), bv(0, 32))
    for k, pc in ((1, 0xB0C97C), (2, 0xB0C98C)):
        dup = failed_and_continued(f"dup.{k - 1}", dup, pc, DUP, ok, failed_pc=0xB0C9C8)
        check(f"dup.{k}", dup, ok, args=bank(dup, {0: fd, 1: bv(k), 19: fd}))
    after = failed_and_continued(
        "dup.2", dup, 0xB0C99C, 0xB0C9A4, ok, failed_pc=0xB0C9C8
    )
    check("redirected", after, ok, fd=bank(after, {19: fd}))
    low = app("bvule", fd, bv(2))
    finish(
        "keep_stdio", after.at(after.pc).path({None}, [0xB0C9A8]), low, 1, nonnegative
    )
    closing = after.at(after.pc).path({CLOSE})
    check(
        "close_temporary",
        closing,
        app("not", low),
        nonnegative,
        args=bank(closing, {0: fd}),
    )
    finish("success", result(closing, 0xB0C9B0).path({None}), "true", 1)
    installed = eq(rd(rd(bv(0xBB0A28), 64), 64), bv(0xBABEF8))
    common = returned(lim, 0xB0C928)
    finish("early_error", common.at(common.pc).path({None}), installed, 0)
    install = common.path({INSTALL}, [0xB0C944])
    check(
        "early_install",
        install,
        app("not", installed),
        arg=bank(install, {0: bv(0xBABEF8)}),
    )
    finish("early_after_install", returned(install, 0xB0CA28).path({None}), "true", 0)
    d = returned(dup, 0xB0C9C8)
    normal = d.at(d.pc).path({0xB0C9E8})
    check("dup_error", normal, installed, fd=bank(normal, {19: fd}))
    install = d.path({INSTALL}, [0xB0C9E4])
    check(
        "dup_install",
        install,
        app("not", installed),
        arg=bank(install, {0: bv(0xBABEF8), 19: fd}),
    )
    for label, cur, jump in (
        ("ready", normal, 0xB0C9EC),
        ("installed", returned(install, 0xB0CA48), 0xB0CA50),
    ):
        finish(
            label + ".low_failure",
            cur.at(cur.pc).path({None}, [jump]),
            low,
            0,
            nonnegative,
        )
        c = cur.at(cur.pc).path({CLOSE})
        check(label + ".reclaim", c, app("not", low), nonnegative, fd=bank(c, {0: fd}))
        finish(label + ".high_failure", returned(c, 0xB0C9F4).path({None}), "true", 0)
    # dup2 has a valid self-dup path whenever open returned a standard descriptor.
    d = HardenTrace(program, DUP)
    d.x[:2] = ["fd", "target"]
    valid = join(nonnegative, app("bvule", "target", bv(2)))
    equal = eq(fd, "target")
    diff = d.at(DUP).path({0xB8FC4C})
    check(
        "dup3",
        diff,
        app("not", equal),
        valid,
        args=bank(diff, {8: bv(24), 0: fd, 1: "target", 2: bv(0)}),
    )
    normalized_return(
        "dup3",
        diff,
        0xB8FC64,
        None,
        check,
        guard=app("distinct", narrow("rc", 32), bv(-16, 32)),
        narrow_input=True,
    )
    selfdup = d.at(DUP).path({0xB8FC7C}, [0xB8FC38])
    check(
        "self_dup",
        selfdup,
        equal,
        valid,
        args=bank(selfdup, {8: bv(25), 0: fd, 1: bv(1)}),
    )
    ret = selfdup.at(0xB8FC80)
    ret.x[0] = "rc"
    ret.path({None})
    check(
        "self_dup.success",
        ret,
        ok,
        valid,
        args=bank(ret, {0: fd}),
        returns=eq(ret.ret, "r30"),
    )
    retry = diff.at(0xB8FC50)
    retry.x[0] = "rc"
    retry.path({0xB8FC4C}, [0xB8FC54])
    check(
        "dup3.retry_busy",
        retry,
        eq(narrow("rc", 32), bv(-16, 32)),
        valid,
        args=bank(retry, {8: bv(24), 0: fd, 1: "target", 2: bv(0)}),
    )
    names.add("tls")
    cancellation(program, openat, check)
    open_result(openat, check)
    close_call(closing, check, nonnegative)
    sysreturns(HardenTrace, program, check)
    for addr in (0xB896DC, 0xB86CDC, 0xB89798, 0xB8FC4C, 0xB8FC7C):
        require(
            program[addr].mnemonic == "svc" and program[addr].operands[0].imm == 0,
            "unexpected kernel trap",
        )
    return names, rows
