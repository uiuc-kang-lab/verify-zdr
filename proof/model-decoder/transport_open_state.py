"""Follow the key, nonce, tag pointer, output and return bank across the original Snow open."""

from chat_format_cuts import bank, le, same, stores
from first_max_machine import app, bv, eq, join
from prefill_machine import Stack, narrow, plus, rd
from transport_seal_state import SealTrace, returned


def open_claims(program):
    names = {
        "key",
        "nonce",
        "ad",
        "alen",
        "wire",
        "n",
        "dst",
        "cap",
        "result",
        "status",
        "frame",
    } | {f"r{i}" for i in range(31)}
    checks = {}
    domain = join(le(bv(1), "n"), le("n", bv(65519)), le("n", "cap"))

    def save(label, t, guard="true", **facts):
        names.update(t.fresh)
        path = join(*t.conditions)
        checks[label + ".reachable"] = join(domain, path)
        checks[label + ".route"] = join(domain, app("distinct", path, guard))
        for k, fact in facts.items():
            checks[label + "." + k] = join(domain, path, app("not", fact))

    def octets(t, offset, values):
        return same(*[(t.read(Stack(offset + i), 8), v) for i, v in enumerate(values)])

    t = SealTrace(program, 0xB41EAC)
    t.sp = Stack(608)
    t.x[:9] = [
        "key",
        "nonce",
        "ad",
        "alen",
        "wire",
        plus("n", 16),
        "dst",
        "cap",
        "result",
    ]
    copy = t.path({0xB8D220})
    save(
        "copy",
        copy,
        arguments=bank(copy, {0: "dst", 1: "wire", 2: "n", 30: bv(0xB41F14)}),
        writes=stores(copy, []),
    )

    zero = returned(copy, 0xB41F10).path({0xB44CD4})
    keybytes = [rd(plus("key", i), 8) for i in range(32)]
    sigma = [bv(b, 8) for b in b"expand 32-byte k"]
    save(
        "counter_zero",
        zero,
        args=bank(zero, {0: Stack(320), 1: Stack(464), 2: bv(32), 30: bv(0xB420D4)}),
        sigma=octets(zero, 320, sigma),
        key=octets(zero, 336, keybytes),
        nonce=same(
            (zero.read(Stack(368), 64), bv(0)), (zero.read(Stack(376), 64), "nonce")
        ),
        key_spills=same(
            *[(zero.read(Stack(128 - 4 * i), 8), b) for i, b in enumerate(keybytes)]
        ),
        cursor=eq(zero.read(Stack(448), 8), bv(0, 8)),
        zero_plaintext=octets(zero, 464, [bv(0, 8)] * 32),
        writes=stores(zero, []),
    )

    # The stream return owns its output, cache and counter. Supply fresh
    # symbols throughout the writable ranges instead of assuming a prior value.
    poly = returned(zero, 0xB420D0)
    otp = [f"otk_{j}" for j in range(32)]
    names.update(otp)
    for j, symbol in enumerate(otp):
        poly.store(Stack(464 + j), 8, narrow(symbol, 8))
    for off in [368, *range(384, 449)]:
        name = f"stream_return_{off}"
        names.add(name)
        poly.store(
            Stack(off), 32 if off == 368 else 8, narrow(name, 32 if off == 368 else 8)
        )
    poly = poly.at(poly.pc).path({0xB452E8})
    save(
        "poly_key",
        poly,
        args=bank(poly, {0: Stack(464), 8: Stack(132), 30: bv(0xB420E0)}),
        bytes=octets(poly, 464, [narrow(w, 8) for w in otp]),
    )

    call = returned(poly, 0xB420DC)
    state = [f"poly_{i}" for i in range(7)]
    names.update(state)
    for i, w in enumerate(state):
        call.store(Stack(132 + 8 * i), 64, w)
    call = call.at(call.pc).path({0xB446C0})
    save(
        "detached",
        call,
        args=bank(
            call,
            {
                0: Stack(132),
                1: "ad",
                2: "alen",
                3: "dst",
                4: "n",
                5: app("bvadd", "wire", "n"),
                19: "result",
                20: "n",
                30: bv(0xB421C0),
            },
        ),
        sigma=octets(call, 188, sigma),
        key=octets(call, 204, keybytes),
        nonce=same(
            (call.read(Stack(236), 64), bv(1)), (call.read(Stack(244), 64), "nonce")
        ),
        fresh=eq(call.read(Stack(316), 8), bv(0, 8)),
        poly_state=same(
            *[(call.read(Stack(132 + 8 * i), 64), w) for i, w in enumerate(state)]
        ),
        otk_erasure=octets(call, 464, [bv(0, 8)] * 32),
        writes=stores(call, []),
    )

    out = returned(call, 0xB421BC)
    out.x[0] = "status"
    ok = eq(narrow("status", 32), bv(0, 32))
    for mode, choices, guard, result in (
        (
            "success",
            [0xB421C0],
            ok,
            [(plus("result", 8), 64, "n"), ("result", 8, bv(0, 8))],
        ),
        (
            "mismatch",
            [],
            app("not", ok),
            [(plus("result", 1), 8, bv(6, 8)), ("result", 8, bv(1, 8))],
        ),
    ):
        ret = out.at(out.pc).path({None}, choices)
        save(
            mode,
            ret,
            guard,
            abi=same(
                (ret.sp, Stack(608)),
                (ret.ret, "r30"),
                *[(ret.x[i], f"r{i}") for i in range(19, 30)],
            ),
            result=stores(ret, result),
            key_spill_erasure=octets_at_spills(ret),
        )
    return names, checks


def octets_at_spills(t):
    return same(*[(t.read(Stack(4 + 4 * i), 8), bv(0, 8)) for i in range(32)])
