"""Transport-mode Snow seal, including initial/counter-one state, cipher callbacks and tag placement."""

from chat_format_cuts import bank, le, same, stores
from check_response_frame import FrameTrace
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import require
from prefill_machine import Stack, bits, narrow, plus, rd


class SealTrace(FrameTrace):
    def read(self, p, width):
        try:
            return super().read(p, width)
        except ValueError:
            if not isinstance(p, Stack):
                raise
            if width == 8:
                # Padded storage can contain arbitrary bytes. Memoize their initial identity.
                name = f"old_stack_{p.offset + 1024}"
                self.fresh.add(name)
                return narrow(name, 8)
            parts = [self.read(plus(p, i), 8) for i in reversed(range(width // 8))]
            return app("concat", *parts)

    def walk(self, stops, decisions=()):
        ins = self.program[self.pc]
        if ins.mnemonic == "movi":
            require(
                ins.op_str == "v0.2d, #0000000000000000",
                "unsupported vector initialization",
            )
            self.q0 = bv(0, 128)
            self.pc += 4
            return self
        return super().walk(stops, decisions)


def returned(t, pc):
    """A normal ABI return may change caller-saved registers and vector registers."""
    s = t.at(pc + 4)
    for i in (*range(19), 30):
        name = f"clobber_{pc:x}_x{i}"
        s.fresh.add(name)
        s.x[i] = name
    for i in range(32):
        l, h = f"clobber_{pc:x}_v{i}_lo", f"clobber_{pc:x}_v{i}_hi"
        s.fresh.update((l, h))
        setattr(s, f"q{i}", app("concat", h, l))
    return s


def seal_claims(programs):
    names = {
        "frame",
        "key",
        "nonce",
        "ad",
        "msg",
        "n",
        "dst",
        "cap",
        "flag",
        "taglo",
        "taghi",
    } | {f"r{i}" for i in range(31)}
    queries = {}
    public = programs["aead_noise_encrypt"]
    detached = programs["aead_detached_encrypt"]
    domain = join(le(bv(10), "n"), le("n", bv(61450)), le("cap", bv(61466)))
    fits = le("n", "cap")
    room = le(plus("n", 16), "cap")
    tag = app("concat", "taghi", "taglo")

    def save(label, t, context="true", guard="true", **facts):
        route = join(*t.conditions)
        d = join(domain, context)
        names.update(t.fresh)
        queries[label + ".reachable"] = join(d, route)
        queries[label + ".route"] = join(d, app("distinct", route, guard))
        for k, value in facts.items():
            queries[label + "." + k] = join(d, route, app("not", value))

    def home(t):
        return same(
            (t.sp, Stack(608)),
            (t.ret, "r30"),
            *((t.x[i], f"r{i}") for i in range(19, 30)),
        )

    state = SealTrace(public, 0xB42330)
    state.sp = Stack(608)
    state.x[:8] = ["key", "nonce", "ad", bv(0), "msg", "n", "dst", "cap"]
    short = state.at(state.pc).path({0xB426EC}, [0xB42358])
    save("payload_too_large", short, guard=app("not", fits), writes=stores(short, []))
    copying = state.at(state.pc).path({0xB8D220})
    save(
        "copy_plaintext",
        copying,
        guard=fits,
        arguments=bank(
            copying,
            {
                0: "dst",
                1: "msg",
                2: "n",
                19: "n",
                20: "dst",
                22: bv(0),
                23: "ad",
                24: "key",
                25: "nonce",
                30: bv(0xB42384),
            },
        ),
        stack=same((copying.sp, Stack(0))),
    )
    init = returned(copying, 0xB42380).path({0xB44CD4})

    def octets(t, offset, values):
        return same(*[(t.read(Stack(offset + i), 8), v) for i, v in enumerate(values)])

    sigma = b"expand 32-byte k"
    initial = octets(init, 320, [bv(v, 8) for v in sigma])
    keybytes = [rd(plus("key", i), 8) for i in range(32)]
    aliases = same(
        *[(init.read(Stack(124 - 4 * i), 8), v) for i, v in enumerate(keybytes)]
    )
    save(
        "counter_zero_block",
        init,
        fits,
        args=bank(init, {0: Stack(320), 1: Stack(464), 2: bv(32), 30: bv(0xB4253C)}),
        constants=initial,
        key=octets(init, 336, keybytes),
        nonce=same(
            (init.read(Stack(368), 64), bv(0)), (init.read(Stack(376), 64), "nonce")
        ),
        cursor=eq(init.read(Stack(448), 8), bv(0, 8)),
        zero_input=octets(init, 464, [bv(0, 8)] * 32),
        key_aliases=aliases,
        writes=stores(init, []),
    )
    one = returned(init, 0xB42538)
    # The fresh stream's ordinary contract supplies the first 32 key-stream bytes.
    # Only its cache, counter/cursor and the 32 output bytes can have changed.
    for j in range(32):
        name = f"otk_{j}"
        names.add(name)
        one.store(Stack(464 + j), 8, narrow(name, 8))
    for offset, width in (
        (368, 32),
        (384, 128),
        (400, 128),
        (416, 128),
        (432, 128),
        (448, 32),
    ):
        sym = f"after_block_{offset}"
        names.add(sym)
        if width == 128:
            high = sym + "_hi"
            names.add(high)
            value = app("concat", high, sym)
        else:
            value = narrow(sym, width)
        one.store(Stack(offset), width, value)
    one = one.at(one.pc).path({0xB452E8})
    save(
        "one_time_key",
        one,
        fits,
        args=bank(one, {0: Stack(464), 8: Stack(128), 30: bv(0xB42548)}),
        bytes=octets(one, 464, [narrow(f"otk_{j}", 8) for j in range(32)]),
    )
    seeded = returned(one, 0xB42544)
    poly_words = [f"poly_{i}" for i in range(7)]
    names.update(poly_words)
    for i, word in enumerate(poly_words):
        seeded.store(Stack(128 + 8 * i), 64, word)
    call = seeded.at(seeded.pc).path({0xB44A84})
    save(
        "detached_call",
        call,
        fits,
        args=bank(
            call,
            {
                0: Stack(128),
                1: "ad",
                2: bv(0),
                3: "dst",
                4: "n",
                8: Stack(320),
                30: bv(0xB42628),
            },
        ),
        unchanged_authenticator=same(
            *[(call.read(Stack(128 + 8 * i), 64), w) for i, w in enumerate(poly_words)]
        ),
        initial_constant=octets(call, 184, [bv(v, 8) for v in sigma]),
        payload_key=octets(call, 200, keybytes),
        counter=eq(call.read(Stack(232), 64), bv(1)),
        nonce=eq(call.read(Stack(240), 64), "nonce"),
        fresh=eq(call.read(Stack(312), 8), bv(0, 8)),
        key_erasure=octets(call, 464, [bv(0, 8)] * 32),
        writes=stores(call, []),
    )
    out = returned(call, 0xB42624)
    out.store(Stack(320), 8, narrow("flag", 8))
    out.store(Stack(321), 128, tag)
    out = out.at(out.pc)
    good = eq(narrow("flag", 8), bv(0, 8))
    err = out.at(out.pc).path({0xB42704}, [0xB4262C])
    save(
        "unexpected_detached_error", err, fits, app("not", good), writes=stores(err, [])
    )
    small = out.at(out.pc).path({0xB42728}, [0xB426BC])
    save(
        "short_tag_space",
        small,
        fits,
        join(good, app("not", room)),
        writes=stores(small, []),
    )
    tail = out.at(out.pc).path({None})
    save(
        "tag_and_return",
        tail,
        fits,
        join(good, room),
        returned=bank(tail, {0: plus("n", 16)}),
        abi=home(tail),
        only_tag_store=stores(tail, [(app("bvadd", "dst", "n"), 128, tag)]),
        key_aliases=same(*[(tail.read(Stack(4 * j), 8), bv(0, 8)) for j in range(32)]),
    )
    # Follow the detached entry through both associated-data branches when AD length is zero.
    t = SealTrace(detached, 0xB44A84)
    t.sp = Stack(160)
    t.x[:5] = ["key", "ad", bv(0), "dst", "n"]
    t.x[8] = "msg"
    t = t.at(t.pc).path({0xB44CD4}, [0xB44AB8, 0xB44B4C, 0xB44B70])
    save(
        "payload_stream",
        t,
        arguments=bank(
            t,
            {
                0: plus("key", 56),
                1: "dst",
                2: "n",
                19: "key",
                20: "msg",
                21: "n",
                22: bv(0),
                23: "dst",
                30: bv(0xB44BB8),
            },
        ),
        no_external_writes=stores(t, []),
    )
    # The message loop authenticates transformed bytes in order, then pads its
    # sole possible partial block and finalizes over the RFC little-endian lengths.
    aligned = app("bvand", "n", bv(-16))
    remainder = app("bvand", "n", bv(15))
    transformed = returned(t, 0xB44BB4)
    for short in (False, True):
        end = 0xB44BE8 if short else 0xB44BD0
        q = transformed.at(transformed.pc).path({end}, [0xB44BC4] if short else [])
        registers = {
            19: "key",
            20: "msg",
            21: "n",
            22: bv(0),
            23: "dst",
            24: aligned,
            25: remainder,
        }
        if not short:
            registers.update({1: "dst", 26: aligned})
        save(
            "blocks_" + ("empty" if short else "start"),
            q,
            guard=app("bvult" if short else "bvuge", "n", bv(16)),
            setup=bank(q, registers),
        )
    names.add("j")
    block = transformed.at(0xB44BD0)
    block.x[26] = app("bvsub", aligned, "j")
    block.x[1] = app("bvadd", "dst", "j")
    invariant = join(app("bvult", "j", aligned), eq(app("bvand", "j", bv(15)), bv(0)))
    block.path({0xB451BC})
    save(
        "poly_block",
        block,
        invariant,
        args=bank(block, {0: "key", 1: app("bvadd", "dst", "j"), 30: bv(0xB44BDC)}),
    )
    for more in (False, True):
        q = returned(block, 0xB44BD8).path(
            {0xB44BD0, 0xB44BE8}, [0xB44BE4] if more else []
        )
        nextj = plus("j", 16)
        guard = app("bvult", nextj, aligned) if more else eq(nextj, aligned)
        save(
            "poly_" + ("next" if more else "last"),
            q,
            invariant,
            guard,
            advances=bank(
                q, {1: app("bvadd", "dst", nextj), 26: app("bvsub", aligned, nextj)}
            ),
        )
    pad = transformed.at(0xB44BE8)
    pad.x[24], pad.x[25] = aligned, remainder
    empty = pad.at(pad.pc).path({0xB44C20}, [0xB44BE8])
    save("no_padding", empty, guard=eq(remainder, bv(0)), writes=stores(empty, []))
    clear = pad.at(pad.pc).path({0xB8D3B0})
    nz = app("distinct", remainder, bv(0))
    save(
        "pad_suffix",
        clear,
        guard=nz,
        args=bank(
            clear,
            {
                0: app("bvadd", bits(Stack(0)), remainder),
                1: bv(0),
                2: app("bvsub", bv(16), remainder),
                30: bv(0xB44C04),
            },
        ),
    )
    copy = returned(clear, 0xB44C00).path({0xB8D220})
    save(
        "pad_prefix",
        copy,
        nz,
        args=bank(
            copy,
            {
                0: Stack(0),
                1: app("bvadd", "dst", aligned),
                2: remainder,
                30: bv(0xB44C14),
            },
        ),
    )
    process = returned(copy, 0xB44C10).path({0xB451BC})
    save(
        "padded_block",
        process,
        nz,
        args=bank(process, {0: "key", 1: Stack(0), 30: bv(0xB44C20)}),
        exact_range=eq(app("bvadd", aligned, remainder), "n"),
    )
    length = transformed.at(0xB44C20).path({0xB451BC})
    save(
        "length_block",
        length,
        args=bank(length, {0: "key", 1: Stack(0), 30: bv(0xB44C30)}),
        rfc=same((length.read(Stack(0), 64), bv(0)), (length.read(Stack(8), 64), "n")),
    )
    final = returned(length, 0xB44C2C).path({0xB45184})
    save(
        "finalize_tag",
        final,
        args=bank(final, {0: Stack(0), 8: plus("msg", 1), 30: bv(0xB44C54)}),
        whole_state=same(
            *[
                (final.read(Stack(i), w), rd(plus("key", i), w))
                for i, w in ((0, 128), (16, 128), (32, 128), (48, 64))
            ]
        ),
    )
    drop = returned(final, 0xB44C50).path({0xB43D40})
    save(
        "detached_success",
        drop,
        args=bank(drop, {0: plus("key", 56), 30: bv(0xB44C60)}),
        status=stores(drop, [("msg", 8, bv(0, 8))]),
    )
    exit = returned(drop, 0xB44C5C).path({None})
    save(
        "detached_return",
        exit,
        checked_wipe=stores(
            exit, [(plus("key", 56 + 4 * i), 32, bv(0, 32)) for i in range(16)]
        ),
        abi=same(
            (exit.sp, Stack(160)),
            (exit.ret, "r30"),
            *((exit.x[i], f"r{i}") for i in range(19, 30)),
        ),
    )
    return names, queries
