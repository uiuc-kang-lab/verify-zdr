"""Bind both ordinary musl sendto trap paths to the frame writer's data and socket flags."""

from capstone.arm64 import ARM64_OP_IMM, ARM64_SFT_LSL
from chat_format_cuts import bank, same, stores
from check_response_record import ResponseTrace
from first_max_machine import app, bv, eq
from kv_lifetime_machine import register, require
from prefill_machine import Stack, bits, narrow, plus, rd

MUSL = {
    "send": (
        0xB89B44,
        12,
        "send",
        "d203c94c2e5cc2bfe5265d3771c6b076714c9f2845d81c098a38ed7f3e86f07a",
    ),
    "sendto": (
        0xB89B50,
        60,
        "sendto",
        "da31005c031a5ca58a5669f6a1435e9c054ae4f5aca5a12520724a8b79b12085",
    ),
    "cancel_stub": (
        0xB8DAB0,
        4,
        "__syscall_cp",
        "64d4a4e93c448aa39b6d93cc9b2f8b4ec5771ce31a17e42deb9a8a67c3060f7f",
    ),
    "cancel": (
        0xB8DE9C,
        184,
        "__syscall_cp_c",
        "ddf6c0a3b84017cb42c5938f216388eb475bf2a5a6179d0ba4cd8e6e7a37680d",
    ),
    "sys_ret": (
        0xB86B54,
        60,
        "__syscall_ret",
        "2186a9321f94852493ec88333cd53b8bbad403dcf4cb9c0d3d975bebe2831427",
    ),
}
ASM = 0xB8E068


class SocketTrace(ResponseTrace):
    def walk(self, stops, decisions=()):
        ins = self.program[self.pc]
        op = ins.mnemonic
        if op == "mrs":
            require(ins.op_str == "x20, tpidr_el0", "unexpected system register read")
            self.x[20] = "tls"
        elif op == "sxtw":
            dest, src = (register(ins, x) for x in ins.operands)
            self.put(dest, app("(_ sign_extend 32)", self.get(src)))
        elif op == "ccmp":
            require(ins.op_str == "w8, #1, #4, ne", "unexpected cancellation CCMP")
            self.flags = {
                "eq": app(
                    "ite", self.flags["ne"], eq(self.get("w8"), bv(1, 32)), "true"
                )
            }
        elif op == "ccmn":
            require(ins.op_str == "x0, #4, #0, ne", "unexpected cancellation CCMN")
            zero = app("ite", self.flags["ne"], eq(plus(self.x[0], 4), bv(0)), "false")
            self.flags = {"ne": app("not", zero)}
        elif op == "cmn" and ins.operands[1].shift.value:
            a, b = ins.operands
            require(
                b.type == ARM64_OP_IMM
                and b.shift.type == ARM64_SFT_LSL
                and b.shift.value == 12,
                "unexpected shifted errno range",
            )
            v = bits(self.get(register(ins, a)))
            self.flags = {"hi": app("bvugt", v, bv(-(b.imm << 12)))}
        else:
            return super().walk(stops, decisions)
        require(not decisions, "unexpected branch at native socket instruction")
        self.pc += 4
        return self


def socket_cuts(programs, names, save):
    names.add("tls")
    code = {}
    for k in (*MUSL, "cp_asm"):
        code.update(programs[k])
    t = SocketTrace(code, 0xB89B44)
    t.sp = Stack(96)
    fdword = narrow("fd", 32)
    fd = app("(_ sign_extend 32)", fdword)
    t.x[:4] = [app("(_ zero_extend 32)", fdword), "buf", "n", bv(0x4000)]
    t.path({0xB8DAB0})
    args = {0: bv(206), 1: fd, 2: "buf", 3: "n", 4: bv(0x4000), 5: bv(0), 6: bv(0)}
    save(
        "sendto_cancel_entry",
        t,
        "true",
        "true",
        args=bank(t, args | {30: bv(0xB89B84)}),
        no_writes=stores(t, []),
    )
    stub = t.at(t.pc).path({0xB8DE9C})
    save("cancel_dispatch", stub, "true", "true", args=bank(stub, args))
    disabled = rd(plus("tls", -152), 8)
    syscall = {8: bv(206), 0: fd, 1: "buf", 2: "n", 3: bv(0x4000), 4: bv(0), 5: bv(0)}
    direct = stub.at(stub.pc).path({0xB8DF3C}, [0xB8DECC])
    save(
        "direct_sendto_trap",
        direct,
        "true",
        eq(disabled, bv(1, 8)),
        args=bank(direct, syscall),
        no_writes=stores(direct, []),
    )
    for label, branches, pred in (
        ("enabled", [0xB8DEC0], eq(disabled, bv(0, 8))),
        ("other", [], app("bvugt", disabled, bv(1, 8))),
    ):
        at = stub.at(stub.pc).path({ASM}, branches)
        save(
            "cancellable_" + label,
            at,
            "true",
            pred,
            args=bank(
                at,
                {
                    0: plus("tls", -156),
                    1: bv(206),
                    2: fd,
                    3: "buf",
                    4: "n",
                    5: bv(0x4000),
                    6: bv(0),
                    7: bv(0),
                    30: bv(0xB8DEF0),
                },
            ),
        )
    checked = at.at(ASM).path({0xB8E08C})
    pending = rd(plus("tls", -156), 32)
    save(
        "checked_sendto_trap",
        checked,
        "true",
        eq(pending, bv(0, 32)),
        args=bank(checked, syscall),
        no_writes=stores(checked, []),
    )
    cancelled = at.at(ASM).path({0xB8DDA8}, [0xB8E06C])
    save(
        "cancel_before_trap",
        cancelled,
        "true",
        app("distinct", pending, bv(0, 32)),
        no_writes=stores(cancelled, []),
    )
    after_trap = checked.at(0xB8E090)
    after_trap.x[0] = "rc"
    after_trap.path({None})
    save(
        "cancel_asm_return",
        after_trap,
        "true",
        "true",
        return_pc=eq(after_trap.ret, bv(0xB8DEF0)),
        count=eq(after_trap.x[0], "rc"),
        no_writes=stores(after_trap, []),
    )
    for pc in (0xB8DF3C, 0xB8E08C):
        ins = code[pc]
        require(
            ins.mnemonic == "svc" and ins.op_str == "#0",
            "different system call boundary",
        )

    def original(q):
        return same(
            (q.sp, Stack(96)),
            (q.ret, "r30"),
            *[(q.x[i], f"r{i}") for i in range(19, 30)],
        )

    for label, state, pc, steps in (
        ("direct", direct, 0xB8DF40, []),
        ("cancellable", checked, 0xB8DEF0, [0xB8DEF8]),
    ):
        back = state.at(pc)
        back.x[0] = "rc"
        back.path({None}, steps)
        save(
            label + "_send_result",
            back,
            app("bvsge", "rc", bv(0)),
            "true",
            return_to_send=eq(back.ret, bv(0xB89B84)),
            count=eq(back.x[0], "rc"),
        )
        wrapper = back.at(0xB89B84).path({0xB86B54})
        root = wrapper.at(wrapper.pc).path({None})
        save(
            label + "_libc_return",
            root,
            app("bvsge", "rc", bv(0)),
            "true",
            number=eq(root.x[0], "rc"),
            restored=original(root),
            no_writes=stores(root, []),
        )
