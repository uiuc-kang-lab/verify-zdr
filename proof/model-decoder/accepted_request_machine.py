"""Inductive exact-read cuts and the authenticated private slice through both clears."""

from capstone.arm64 import ARM64_CC_HS, ARM64_CC_NE, ARM64_OP_REG
from chat_format_cuts import bank, le, lt, stores
from check_encrypted_channel import TABLE, ChannelTrace, returned
from check_large_zero import solve
from check_response_record import ResponseTrace
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import register, require
from prefill_machine import (
    ZERO,
    Stack,
    bits,
    declarations,
    narrow,
    plus,
    rd,
    uf_declarations,
)
from service_channel_handoff import WorkerTrace

RECV = 0xB0F3D8
STEP = 0xB13870


class FrameTrace(ResponseTrace):
    def run(self, stops, choices=()):
        i = self.program[self.pc]
        if i.mnemonic != "ccmp":
            return super().run(stops, choices)
        a, b, flags = i.operands[:3]
        require(
            i.cc in (ARM64_CC_NE, ARM64_CC_HS)
            and a.type == b.type == ARM64_OP_REG
            and flags.imm == 0,
            "unexpected frame length comparison",
        )
        cond = self.flags["ne" if i.cc == ARM64_CC_NE else "hs"]
        self.flags = {
            "hs": app(
                "ite",
                cond,
                le(self.get(register(i, b)), self.get(register(i, a))),
                "false",
            )
        }
        self.pc += 4
        return self


def badd(x, y):
    return app("bvadd", x, y)


def bsub(x, y):
    return app("bvsub", x, y)


def reverse_word(x):
    return app("concat", *(app(f"(_ extract {k + 7} {k})", x) for k in (0, 8, 16, 24)))


def obligations(frame, service, reader, step, worker, channel):
    probes = {}
    names = {
        "frame",
        "owner",
        "wire",
        "fdptr",
        "cap",
        "limit",
        "idx",
        "n",
        "got",
        "header",
        "index",
        "old_byte",
        "recv_kind",
        "reply",
        "private",
        "result",
        "gate",
        "producer",
    } | {f"r{i}" for i in range(31)}

    def cut(label, t, domain, guard, *facts):
        names.update(t.fresh)
        route = join(*t.conditions)
        probes[label + ".reach"] = join(domain, route)
        probes[label + ".guard"] = join(domain, app("distinct", route, guard))
        probes[label + ".effect"] = join(domain, route, app("not", join(*facts)))

    # Discharge ordinary successful read and its io_step representation. The
    # POSIX recv callee supplies a success tag and the kernel's byte count.
    sock = ResponseTrace(reader, RECV)
    sock.sp = Stack(32)
    sock.x[:3] = ["fdptr", "wire", "n"]
    call = sock.path({0xB0F55C})
    cut(
        "socket_uses_owner",
        call,
        "true",
        "true",
        bank(
            call,
            {
                0: app("(_ zero_extend 32)", rd("fdptr", 32)),
                1: "wire",
                2: "n",
                3: bv(0),
                8: Stack(0),
                30: bv(0xB0F3F4),
            },
        ),
        stores(call, []),
    )
    back = returned(call, 0xB0F3F0)
    back.store(Stack(0), 32, bv(0, 32))
    back.store(Stack(8), 64, "got")
    back = back.at(back.pc).path({None}, [0xB0F3F8])
    cut(
        "socket_preserves_count",
        back,
        "true",
        "true",
        bank(back, {0: bv(0), 1: "got"}),
        eq(back.ret, "r30"),
    )
    mapped = ResponseTrace(step, STEP)
    mapped.x[:2] = back.x[:2]
    mapped.path({None}, [0xB13874])
    cut(
        "io_step_preserves_count",
        mapped,
        "true",
        "true",
        bank(mapped, {0: bv(0), 1: "got"}),
        eq(mapped.ret, "r30"),
    )

    start = FrameTrace(frame, 0xB06440)
    start.sp = Stack(96)
    start.x[:5] = ["owner", "fdptr", "wire", "cap", "limit"]
    head = start.path({0xB06494})
    cut(
        "frame_entry",
        head,
        "true",
        "true",
        bank(
            head,
            {
                19: "owner",
                20: "wire",
                21: "fdptr",
                22: "limit",
                23: "cap",
                24: bv(0),
                25: bv(4),
                26: Stack(12),
            },
        ),
    )
    parsed = head.at(0xB064BC)
    parsed.store(Stack(12), 32, narrow("header", 32))
    n = app("(_ zero_extend 32)", reverse_word(narrow("header", 32)))
    admit = join(lt(bv(0), n), le(n, "cap"), le(n, "limit"))
    end = parsed.at(parsed.pc).path({0xB064F4}, [0xB064D0])
    cut(
        "framed_length",
        end,
        "true",
        admit,
        bank(end, {19: "owner", 20: "wire", 21: "fdptr", 22: bv(0), 24: n}),
    )
    stop = parsed.at(parsed.pc).path({0xB06534})
    cut(
        "framed_length_reject",
        stop,
        "true",
        app("not", admit),
        stores(stop, [(plus("owner", 1), 8, bv(4, 8))]),
        bank(stop, {8: bv(1)}),
    )

    # At a loop head idx equals the number of bytes already received from this
    # socket. For any byte index, previous prefix bytes agree with the stream.
    # The ordinary socket contract writes precisely the next got bytes.
    for label, pc, call, rv, cont, done, idxreg, base, size in (
        (
            "header",
            0xB06494,
            0xB064A0,
            0xB064A8,
            0xB06494,
            0xB064BC,
            24,
            bits(Stack(12)),
            bv(4),
        ),
        ("body", 0xB064F4, 0xB06500, 0xB06508, 0xB064F4, 0xB0651C, 22, "wire", "n"),
    ):
        t = head.at(pc) if label == "header" else end.at(pc)
        t.x[idxreg] = "idx"
        if label == "header":
            t.x[26] = base
        else:
            t.x[24] = size
        domain = join(lt("idx", size), le(size, bv(61466)))
        request = t.path({RECV})
        cut(
            label + "_next_recv",
            request,
            domain,
            "true",
            bank(
                request,
                {
                    0: "fdptr",
                    1: badd(base, "idx"),
                    2: bsub(size, "idx"),
                    30: bv(call + 4),
                },
            ),
            stores(request, []),
        )
        at_step = returned(request, call).path({STEP})
        cut(
            label + "_map_return",
            at_step,
            domain,
            "true",
            bank(at_step, {0: f"call_{call:x}_0", 1: f"call_{call:x}_1", 30: bv(rv)}),
        )
        neg = returned(at_step, rv - 4)
        neg.x[0] = "recv_kind"
        neg.x[1] = "got"
        remaining = bsub(size, "idx")
        ordinary = join(domain, le("got", remaining))
        positive = join(eq("recv_kind", bv(0)), lt(bv(0), "got"))
        next_index = badd("idx", "got")
        for final in (False, True):
            route = neg.at(rv).path(
                {done if final else cont}, [] if final else [rv + 16]
            )
            condition = eq(next_index, size) if final else lt(next_index, size)
            # The decoded destination and post-step offset determine whether a
            # byte was overwritten, as well as which stream offset was used.
            delta = bsub(request.x[1], base)
            changed = join(le(delta, "index"), lt(bsub("index", delta), "got"))
            after_byte = app(
                "ite",
                changed,
                app("stream_byte", badd("idx", bsub("index", delta))),
                narrow("old_byte", 8),
            )
            prior = app(
                "=>",
                lt("index", "idx"),
                eq(narrow("old_byte", 8), app("stream_byte", "index")),
            )
            prefix = app(
                "=>",
                join(prior, lt("index", route.x[idxreg])),
                eq(after_byte, app("stream_byte", "index")),
            )
            cut(
                label + ("_finish" if final else "_advance"),
                route,
                ordinary,
                join(positive, condition),
                bank(route, {idxreg: next_index}),
                prefix,
                lt(bsub(size, next_index), remaining),
                stores(route, []),
            )
        interrupted = neg.at(rv).path({cont}, [rv])
        cut(
            label + "_interrupted",
            interrupted,
            domain,
            eq("recv_kind", bv(1)),
            bank(interrupted, {idxreg: "idx"}),
            stores(interrupted, []),
        )
        for errorname, choices, event in [
            ("eof", [rv + 4], join(eq("recv_kind", bv(0)), eq("got", bv(0)))),
            (
                "error",
                [rv, pc - 12],
                join(
                    app("distinct", "recv_kind", bv(0)),
                    app("distinct", "recv_kind", bv(1)),
                ),
            ),
        ]:
            fail = neg.at(rv).path({0xB06538}, choices)
            cut(
                label + "_" + errorname,
                fail,
                domain,
                event,
                stores(fail, [(plus("owner", 1), 8, bv(3, 8)), ("owner", 8, bv(1, 8))]),
            )
    final = end.at(0xB0651C)
    final.x[24] = "n"
    final.path({None})
    cut(
        "frame_returns_extent",
        final,
        "true",
        "true",
        stores(final, [(plus("owner", 8), 64, "n"), ("owner", 8, bv(0, 8))]),
        eq(final.ret, "r30"),
        bank(final, {i: f"r{i}" for i in range(19, 27)}),
    )

    # One physical caller state enters the frame reader, worker, service,
    # Channel::open and its two vtable slots. Only summarize callees at their
    # actual return records/addresses. Keep the same frame and pointers.
    private_len = plus("n", -16)
    admitted = join(le(bv(25), "n"), le("n", bv(16417)))
    names.update(("cipherout", "receiver"))

    def enter(caller, program, pc):
        state = ChannelTrace(program, pc)
        state.x, state.sp, state.stack = caller.x.copy(), caller.sp, caller.stack.copy()
        return state

    w = WorkerTrace(worker, 0xB05C78)
    w.sp, w.x[29] = Stack(0), Stack(0x820)
    w.x[21], w.x[22], w.x[23], w.x[25], w.x[28] = (
        "private",
        "reply",
        "cipherout",
        bv(16392),
        bv(61440),
    )
    for off, value in [
        (0x138, "fdptr"),
        (0x38, "wire"),
        (0x30, "producer"),
        (0x570 + 264, "receiver"),
        (0x570 + 272, bv(TABLE)),
    ]:
        w.store(Stack(off), 64, value)
    for off in (281, 282):
        w.store(Stack(0x570 + off), 8, bv(0, 8))
    frame_call = w.at(w.pc).path({0xB06440})
    cut(
        "worker_enters_frame",
        frame_call,
        "true",
        "true",
        bank(
            frame_call,
            {0: Stack(0x448), 1: "fdptr", 2: "wire", 3: bv(61466), 4: bv(61466)},
        ),
    )
    frame_back = returned(frame_call, 0xB05C8C)
    # Instantiate the two native frame-result stores proved above at X0.
    frame_back.store(frame_call.x[0], 8, bv(0, 8))
    frame_back.store(plus(frame_call.x[0], 8), 64, "n")
    service_call = frame_back.at(frame_back.pc).path({0xB0E054}, [0xB05C94, 0xB05CB4])
    cut(
        "worker_reuses_completed_frame",
        service_call,
        "true",
        admitted,
        bank(
            service_call,
            {3: "wire", 4: "n", 5: "private", 6: private_len, 30: bv(0xB05CF8)},
        ),
    )
    at_open = enter(service_call, service, 0xB0E054).path({0xB07F9C}, [0xB0E078])
    cut(
        "service_reuses_completed_frame",
        at_open,
        admitted,
        "true",
        bank(
            at_open,
            {
                0: Stack(0x570),
                1: "wire",
                2: "n",
                3: "private",
                4: private_len,
                8: Stack(0x448),
                26: "private",
                27: private_len,
                30: bv(0xB0E114),
            },
        ),
    )
    at_set = enter(at_open, channel, 0xB07F9C).path({0xB08018})
    table = join(
        eq(rd(plus(bv(TABLE), 32), 64), bv(0xB41E90)),
        eq(rd(plus(bv(TABLE), 48), 64), bv(0xB41EAC)),
    )
    cut(
        "channel_installs_receive_key",
        at_set,
        join(admitted, table),
        "true",
        bank(at_set, {0: "receiver", 1: Stack(0x570 + 32), 28: bv(0xB41E90)}),
    )
    decrypt = returned(at_set, 0xB08018, "x28").path({0xB08044})
    cut(
        "channel_opens_completed_frame",
        decrypt,
        join(admitted, table),
        "true",
        bank(
            decrypt,
            {
                0: "receiver",
                1: bv(0),
                3: bv(0),
                4: "wire",
                5: "n",
                6: "private",
                7: private_len,
                9: bv(0xB41EAC),
            },
        ),
    )
    opened = returned(decrypt, 0xB08044, "x9")
    # Matching-tag branch of the original Snow public return. The wrapper
    # proof and detached verdict are checked against this same image.
    opened.store(decrypt.x[8], 8, bv(0, 8))
    opened.store(plus(decrypt.x[8], 8), 64, private_len)
    retire = opened.at(opened.pc).path({0xB08054})
    cut(
        "retire_after_matching_tag",
        retire,
        join(admitted, table),
        "true",
        bank(retire, {0: "receiver", 1: bv(0x202D38), 28: bv(0xB41E90)}),
    )
    returned_channel = returned(retire, 0xB08054, "x28").path({None}, [0xB0805C])
    cut(
        "channel_returns_to_service",
        returned_channel,
        admitted,
        "true",
        eq(returned_channel.ret, bv(0xB0E114)),
        bank(returned_channel, {26: "private", 27: private_len}),
        eq(returned_channel.read(at_open.x[8], 8), bv(0, 8)),
        eq(returned_channel.read(plus(at_open.x[8], 8), 64), private_len),
    )
    t = enter(returned_channel, service, 0xB0E114)
    ok = join(admitted, eq(rd("private", 8), bv(1, 8)))
    a = t.path({ZERO}, [0xB0E118])
    cut(
        "private_to_first_clear",
        a,
        ok,
        "true",
        bank(a, {0: "reply", 1: bv(0), 2: bv(61450), 26: "private", 27: private_len}),
        stores(a, []),
        eq(a.read(Stack(0x7EC), 16), bv(0x102, 16)),
        eq(a.read(Stack(0x7EE), 8), bv(1, 8)),
    )
    b = returned(a, 0xB0E1A0).path({ZERO})
    cut(
        "private_to_second_clear",
        b,
        ok,
        "true",
        bank(
            b,
            {
                0: plus("reply", 10),
                1: bv(0),
                2: bv(61440),
                26: "private",
                27: private_len,
            },
        ),
        stores(b, []),
    )
    # Both real memset targets are inside the disjoint reply allocation.
    for label, trace in [("first", a), ("second", b)]:
        full = badd("reply", bv(61450))
        end_private = badd("private", private_len)
        geom = join(
            ok,
            le("reply", full),
            le("private", end_private),
            app("or", le(full, "private"), le(end_private, "reply")),
            lt("index", private_len),
        )
        addr = badd("private", "index")
        probes[label + "_clear_cannot_write_private.reach"] = geom
        probes[label + "_clear_cannot_write_private.effect"] = join(
            geom, le(trace.x[0], addr), lt(addr, badd(trace.x[0], trace.x[2]))
        )
    parser = returned(b, 0xB0E1C0)
    parser.path({0xB3C408}, [0xB0E1DC])
    tag = join(
        *(eq(rd(plus("private", 9 + j), 8), bv(c, 8)) for j, c in enumerate(b"ZNR1"))
    )
    budget = reverse_word(rd(plus("private", 13), 32))
    user = join(le(bv(33), "n"), tag, le(bv(1, 32), budget), le(budget, bv(256, 32)))
    cut(
        "private_to_utf8",
        parser,
        ok,
        user,
        bank(parser, {0: plus("private", 17), 1: plus("n", -33), 30: bv(0xB0E264)}),
        stores(parser, []),
        # Equality of both byte indices for every permitted user offset.
        app(
            "=>",
            lt("index", parser.x[1]),
            join(
                lt(plus("index", 17), private_len),
                eq(badd(parser.x[0], "index"), badd("private", plus("index", 17))),
            ),
        ),
    )
    # Instantiate the detached HOL byte result at the address produced by the
    # actual user-slice instructions. Its input index refers to the body read
    # from the accepted stream. The frame-prefix and disjoint-clear cuts keep
    # those ciphertext and plaintext views in the caller's physical storage.
    addr = badd(parser.x[0], "index")
    offset = bsub(addr, "private")
    expected_offset = plus("index", 17)

    def decrypted_byte(idx):
        return app("bvxor", app("stream_byte", idx), app("payload_stream_byte", idx))

    returned_byte = app(
        "=>", lt(offset, private_len), eq(rd(addr, 8), decrypted_byte(offset))
    )
    byte_domain = join(ok, *parser.conditions, lt("index", parser.x[1]), returned_byte)
    probes["user_byte_from_received_ciphertext.reach"] = byte_domain
    probes["user_byte_from_received_ciphertext.effect"] = join(
        byte_domain, app("distinct", rd(addr, 8), decrypted_byte(expected_offset))
    )
    return names, probes


def verify(frame, service, reader, step, worker, channel, solver, one=None):
    names, queries = obligations(frame, service, reader, step, worker, channel)
    if one:
        queries = {one: queries[one]}
    script = (
        uf_declarations()
        + declarations(names)
        + "(declare-fun stream_byte ((_ BitVec 64)) (_ BitVec 8))\n(declare-fun payload_stream_byte ((_ BitVec 64)) (_ BitVec 8))\n"
    )
    script += "".join(f"(push)(assert {q})(check-sat)(pop)\n" for q in queries.values())
    return dict(zip(queries, solve(solver, script), strict=True))
