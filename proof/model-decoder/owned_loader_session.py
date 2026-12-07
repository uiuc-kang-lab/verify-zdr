"""Transfer the returned artifact through ordinary LinuxPlatform::session to Decoder construction."""

from chat_format_cuts import bank, le, same
from first_max_machine import app, bv, eq
from prefill_machine import Stack, plus
from transport_seal_state import returned


def session_claims(program, trace, digest_byte, names, check):
    # Each pointer definition is a cut from this same symbol. All are relative
    # to the active session stack after its fixed frame allocation.
    root = trace(program, 0xB0D0E8)
    root.sp = Stack(0)
    for reg, first, second, offset in (
        (25, 0xB0CAB8, 0xB0CAC4, 0x21420),
        (24, 0xB0CB48, 0xB0CB54, 0x10258),
        (26, 0xB0CC08, 0xB0CC14, 0x10350),
        (28, 0xB0CC90, None, 0xC0),
    ):
        part = root.at(first).path({first + 4})
        if second:
            part = part.at(second).path({second + 4})
        check(
            "session.frame_x" + str(reg), part, pointer=bank(part, {reg: Stack(offset)})
        )
        root.x[reg] = part.x[reg]
    scratch = Stack(0x10350)
    artifact = Stack(0x10258)
    tmp = Stack(0x21420)
    root.store(Stack(0xB0), 64, "n")
    root.store(plus(artifact, 0x4C), 32, app("(_ extract 31 0)", "fd"))
    for i in range(32):
        root.store(Stack(0x164 + i), 8, digest_byte(i))
    call = root.path({0xB07780})
    check(
        "session.load_file",
        call,
        args=bank(
            call, {0: Stack(0x1029C), 1: "n", 2: "n", 3: Stack(0x21440), 8: scratch}
        ),
        fd=eq(call.read(Stack(0x1029C), 32), app("(_ extract 31 0)", "fd")),
        identity=same(
            *[(call.read(plus(tmp, 32 + i), 8), digest_byte(i)) for i in range(32)]
        ),
    )
    owned = returned(call, 0xB0D11C)
    for i, v in ((0, "n"), (8, "owner"), (16, "n")):
        owned.store(plus(scratch, i), 64, v)
    for i in range(32):
        owned.store(plus(scratch, 24 + i), 8, digest_byte(i))
    failed = owned.at(owned.pc)
    failed.store(scratch, 64, bv(-1))
    failed.path({0xB0D1A4}, [0xB0D138])
    check("session.error_exit", failed)
    close = owned.path({0xB8FBCC})
    check(
        "session.close_model",
        close,
        le("n", bv(2**63 - 1)),
        args=bank(close, {0: app("(_ zero_extend 32)", app("(_ extract 31 0)", "fd"))}),
        retained=same(
            (close.read(plus(artifact, 8), 64), "owner"),
            (close.read(plus(artifact, 16), 64), "n"),
            *[
                (close.read(plus(artifact, 24 + i), 8), digest_byte(i))
                for i in range(32)
            ],
        ),
    )

    # Only the documented result objects and callee-owned stack/heap may be
    # written by these calls. Deliberately forget the prior return area before
    # each new output, including the later Workspace that reuses the same slot.
    def result(caller, callsite, size):
        state = returned(caller, callsite)
        for i in range(size):
            name = f"sret_{callsite:x}_{i}"
            names.add(name)
            state.store(plus(scratch, i), 8, app("(_ extract 7 0)", name))
        return state

    listen = returned(close, 0xB0D164).path({0xB0F214})
    check("session.listen", listen, args=bank(listen, {8: scratch}))
    listener = result(listen, 0xB0D178, 16)
    listener.store(scratch, 32, bv(0, 32))
    accept = listener.path({0xB0F2E8}, [0xB0D180])
    check(
        "session.accept", accept, args=bank(accept, {0: plus(artifact, 60), 8: scratch})
    )
    client = result(accept, 0xB0D1F0, 16)
    client.store(scratch, 32, bv(0, 32))
    close_listener = client.path({0xB8FBCC}, [0xB0D1F8])
    workspace = returned(close_listener, 0xB0D248).path({0xB12BD4})
    check("session.workspace", workspace, args=bank(workspace, {8: scratch}))
    ws = result(workspace, 0xB0D258, 168)
    cap = ws.read(scratch, 64)
    failure = ws.at(ws.pc).path({0xB0D3A4}, [0xB0D264])
    check("session.workspace_error", failure, guard=eq(cap, bv(-1)))
    decoder = ws.path({0xB3DC04})
    check(
        "session.decoder",
        decoder,
        guard=app("distinct", cap, bv(-1)),
        slice=bank(decoder, {0: "owner", 1: "n", 4: bv(2048)}),
        digest=same(
            *[
                (decoder.read(plus(artifact, 24 + i), 8), digest_byte(i))
                for i in range(32)
            ]
        ),
    )
