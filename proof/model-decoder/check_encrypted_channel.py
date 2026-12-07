#!/usr/bin/env python3
"""Check the service's one-use request channel, typed return, and dispatch to its linked Snow methods."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from capstone.arm64 import ARM64_OP_IMM, ARM64_SFT_LSL
from chat_format_cuts import bank, le, same, stores
from check_decoder import HERE, IMAGES, ROOT, integration
from check_large_zero import solve
from check_response_frame import run as check_frame
from check_response_record import ResponseTrace
from first_max_machine import app, bv, decode, eq, join
from kv_lifetime_machine import register, require
from prefill_machine import ZERO, Stack, declarations, narrow, plus, rd, uf_declarations
from service_channel_handoff import DST, SIZE, SRC, channel_copy, handoff

OPEN = 0xB07F9C
WIPE = 0xB4153C
TABLE = 0xBAE4F8
OPEN_LAYOUT = {
    "symbol": "_RNvXs1_NtCsbx7qpnpzxB3_17confined_boundary8noise_nkINtB5_7ChannelINtNtCsesMwPgq1z2L_12confined_tee5noise10PrimitivesNtNtNtCs1f98MnNkBTk_4snow9resolvers7default10HashSHA256EENtNtB7_11composition9Transport4openCsgMkMwc8WcH2_13nitro_service",
    "pc": hex(OPEN),
    "bytes": 324,
    "sha256": "77d62824fffa90d01b6dfed14a59becfd86b18744899c3f4ddb807f6b6bfdc64",
}


class ChannelTrace(ResponseTrace):
    def run(self, stops, choices=()):
        ins = self.program[self.pc]
        if ins.mnemonic == "cmp" and ins.operands[1].shift.value:
            require(
                ins.operands[1].type == ARM64_OP_IMM
                and ins.operands[1].shift.type == ARM64_SFT_LSL
                and ins.operands[1].shift.value == 12,
                "unsupported shifted comparison",
            )
            reg = register(ins, ins.operands[0])
            a = self.get(reg)
            b = bv(ins.operands[1].imm << 12, 32 if reg.startswith("w") else 64)
            self.flags = {
                name: app(op, a, b)
                for name, op in (
                    ("eq", "="),
                    ("ne", "distinct"),
                    ("hs", "bvuge"),
                    ("hi", "bvugt"),
                )
            }
            self.pc += 4
            return self
        if ins.mnemonic == "ccmp":
            # CCMP with an immediate NZCV fallback. The following B.HI uses C and Z.
            require(ins.op_str == "x11, x23, #2, eq", "unexpected admission CCMP")
            self.flags["hi"] = app(
                "ite", self.flags["eq"], app("bvugt", self.x[11], self.x[23]), "true"
            )
            self.pc += 4
            return self
        return super().run(stops, choices)


def returned(t, pc, insreg=None):
    if insreg is not None:
        ins = t.program[pc]
        require(
            ins.mnemonic == "blr" and register(ins, ins.operands[0]) == insreg,
            "different channel callback",
        )
    q = t.at(pc + 4)
    for i in (*range(19), 30):
        sym = f"call_{pc:x}_{i}"
        q.fresh.add(sym)
        q.x[i] = sym
    return q


def claims(progs, layout):
    names = {
        "frame",
        "chan",
        "output",
        "wire",
        "n",
        "size",
        "result",
        "receiver",
        "key",
        "got",
        "auth",
        "gate",
        "maximum",
        "packet",
    } | {f"r{i}" for i in range(31)}
    probes = {}

    def check(label, t, domain, guard, **facts):
        names.update(t.fresh)
        route = join(*t.conditions)
        probes[label + ".reachable"] = join(domain, route)
        probes[label + ".route"] = join(domain, app("distinct", route, guard))
        for name, value in facts.items():
            probes[label + "." + name] = join(domain, route, app("not", value))

    # Entry to Channel::open and all four short-circuit checks, including the
    # wrapping subtraction the compiler uses to combine the two cipher bounds.
    t = ChannelTrace(progs["open"], OPEN)
    t.sp = Stack(144)
    t.x[:5] = ["chan", "wire", "n", "output", "size"]
    t.x[8] = "result"
    fits = le(plus("n", -16), "size")
    limits = join(le(bv(16), "n"), le("n", bv(65535)))

    def clearbit(off):
        return eq(app("bvand", rd(plus("chan", off), 8), bv(1, 8)), bv(0, 8))

    unused, active = clearbit(281), clearbit(282)
    object_ptr = rd(plus("chan", 264), 64)
    table = rd(plus("chan", 272), 64)
    installed = eq(table, bv(TABLE))
    relevant = ("cipher_set", "aead_noise_encrypt", "aead_noise_decrypt")
    setter, encrypt, decrypt = [bv(int(layout[k]["pc"], 16)) for k in relevant]
    home = lambda q: same(
        (q.sp, Stack(144)), (q.ret, "r30"), *[(q.x[i], f"r{i}") for i in range(19, 30)]
    )

    def fail_return(label, at):
        q = returned(at, 0xB08070).path({None})
        check(
            label,
            q,
            "true",
            "true",
            failure=stores(
                q, [(plus("result", 1), 8, bv(1, 8)), ("result", 8, bv(1, 8))]
            ),
            abi=home(q),
        )

    for label, pc, condition in (
        ("capacity", 0xB07FE0, app("not", fits)),
        ("length", 0xB07FF4, join(fits, app("not", limits))),
        ("already_received", 0xB07FF8, join(fits, limits, app("not", unused))),
        ("failed_channel", 0xB08000, join(fits, limits, unused, app("not", active))),
    ):
        q = t.at(OPEN).path({WIPE}, [pc])
        check(
            label,
            q,
            "true",
            condition,
            failure_marks=stores(
                q, [(plus("chan", 281), 8, bv(1, 8)), (plus("chan", 282), 8, bv(1, 8))]
            ),
            wipe=bank(q, {0: "output", 1: "size", 30: bv(0xB08074)}),
        )
        fail_return(label + "_return", q)
    ready = t.at(OPEN).path({0xB08018})
    check(
        "receive_key",
        ready,
        installed,
        join(fits, limits, unused, active),
        key=bank(ready, {0: object_ptr, 1: plus("chan", 32), 28: setter}),
        consumed=stores(ready, [(plus("chan", 281), 8, bv(1, 8))]),
    )
    opened = returned(ready, 0xB08018, "x28").path({0xB08044})
    check(
        "decrypt_arguments",
        opened,
        installed,
        "true",
        args=bank(
            opened,
            {
                0: object_ptr,
                1: bv(0),
                2: Stack(47),
                3: bv(0),
                4: "wire",
                5: "n",
                6: "output",
                7: "size",
                8: Stack(8),
                9: decrypt,
            },
        ),
        no_writes=stores(opened, []),
    )
    q = returned(opened, 0xB08044, "x9")
    q.store(Stack(8), 8, narrow("auth", 8))
    q.store(Stack(16), 64, "got")
    retire = q.at(q.pc).path({0xB08054})
    check(
        "retire_after_auth",
        retire,
        installed,
        "true",
        args=bank(retire, {0: object_ptr, 1: bv(0x202D38), 28: setter}),
        unchanged=stores(retire, []),
    )
    restored = returned(retire, 0xB08054, "x28")
    successbit = eq(app("bvand", narrow("auth", 8), bv(1, 8)), bv(0, 8))
    goodlen = eq("got", plus("n", -16))
    ok = restored.at(restored.pc).path({None}, [0xB0805C])
    check(
        "authenticated_result",
        ok,
        "true",
        join(successbit, goodlen),
        result=stores(
            ok, [(plus("result", 8), 64, plus("n", -16)), ("result", 8, bv(0, 8))]
        ),
        abi=home(ok),
    )
    rejected = restored.at(restored.pc).path({WIPE})
    check(
        "failed_tag",
        rejected,
        "true",
        app("not", successbit),
        fail=stores(rejected, [(plus("chan", 282), 8, bv(1, 8))]),
        wipe=bank(rejected, {0: "output", 1: "size", 30: bv(0xB08074)}),
    )
    fail_return("failed_tag_return", rejected)
    mismatch = restored.at(restored.pc).path({0xB080BC}, [0xB0805C, 0xB0808C])
    check(
        "provider_length_assertion",
        mismatch,
        "true",
        join(successbit, app("not", goodlen)),
        unchanged=stores(mismatch, []),
    )

    # Actual Snow key install and zero retirement, checked for arbitrary keys and both roles.
    for label, key in (("arbitrary_key", "key"), ("zero_key", bv(0x202D38))):
        a = ChannelTrace(progs["cipher_set"], int(layout["cipher_set"]["pc"], 16))
        a.sp = Stack(144)
        a.x[:2] = ["receiver", key]
        a.path({None})
        words = [
            rd(plus(key, i), 128) if label == "arbitrary_key" else bv(0, 128)
            for i in (0, 16)
        ]
        check(
            label,
            a,
            "true",
            "true",
            changed=stores(
                a, [("receiver", 128, words[0]), (plus("receiver", 16), 128, words[1])]
            ),
            abi=home(a),
        )

    # Induct on the remaining public slice length. Every nonempty iteration writes
    # just the current byte and reduces the remaining count by one.
    names.add("index")
    initial = ChannelTrace(progs["wipe"], WIPE)
    initial.sp = Stack(144)
    initial.x[:2] = ["output", "size"]
    empty = initial.at(WIPE).path({None}, [WIPE])
    check(
        "wipe_empty",
        empty,
        "true",
        eq("size", bv(0)),
        abi=home(empty),
        writes=stores(empty, []),
    )
    start = initial.at(WIPE).path({WIPE + 4})
    check(
        "wipe_begin",
        start,
        "true",
        app("distinct", "size", bv(0)),
        remaining=bank(start, {0: "output", 1: "size"}),
        writes=stores(start, []),
    )
    counter = app("bvsub", "size", "index")
    for final, taken in ((False, [WIPE + 16]), (True, [])):
        iteration = initial.at(WIPE + 4)
        iteration.x[:2] = [app("bvadd", "output", "index"), counter]
        iteration.path({WIPE + 16})
        iteration.path({WIPE + 4, None}, taken)
        next_count = plus(counter, -1)
        guard = eq(counter, bv(1)) if final else app("bvugt", counter, bv(1))
        check(
            "wipe_" + ("last" if final else "advance"),
            iteration,
            app("bvult", "index", "size"),
            guard,
            writes=stores(iteration, [(app("bvadd", "output", "index"), 8, bv(0, 8))]),
            next=bank(
                iteration, {0: app("bvadd", "output", plus("index", 1)), 1: next_count}
            ),
            decrease=app("bvult", next_count, counter),
            frame=home(iteration) if final else eq(iteration.x[30], "r30"),
        )

    # The ordinary service ABI supplies the lengths of both packet buffers,
    # the output slices, and the same channel at its open and seal sites.
    names.update(("reply", "cipherout", "clen", "rlen", "maxreply", "handler"))
    serve_entry = ChannelTrace(progs["serve"], 0xB0E054)
    serve_entry.sp = Stack(192)
    serve_entry.x[:9] = [
        "gate",
        "chan",
        "handler",
        "wire",
        "n",
        "packet",
        "size",
        "reply",
        "result",
    ]
    for offset, value in [
        (0, "rlen"),
        (8, "cipherout"),
        (16, "clen"),
        (24, "maximum"),
        (32, "maxreply"),
    ]:
        serve_entry.store(Stack(192 + offset), 64, value)
    first = serve_entry.at(serve_entry.pc).path({OPEN}, [0xB0E078])
    geometry = join(
        eq(rd("gate", 8), bv(0, 8)),
        eq("clen", plus("maxreply", 26)),
        eq("rlen", plus("maxreply", 10)),
        eq("size", plus("n", -16)),
        le("n", plus("maximum", 25)),
        le(bv(25), "n"),
        le("maximum", bv(61440)),
        le("maxreply", bv(61440)),
    )
    check(
        "serve_enters_open",
        first,
        "true",
        geometry,
        arguments=bank(
            first,
            {
                0: "chan",
                1: "wire",
                2: "n",
                3: "packet",
                4: "size",
                8: "result",
                19: "clen",
                20: "result",
                21: "reply",
                22: "rlen",
                23: "maximum",
                24: "chan",
                25: "gate",
                26: "packet",
                27: "size",
                28: "handler",
                30: bv(0xB0E114),
            },
        ),
        no_external_writes=stores(first, []),
    )
    # The server only admits a request after the real channel returns success,
    # the lengths agree and the first outer record byte is the request type.
    p = progs["serve"]
    caller = ChannelTrace(p, 0xB0E114)
    caller.sp = Stack(0)
    for i, v in {
        20: "result",
        23: "maximum",
        25: "gate",
        26: "packet",
        27: "size",
    }.items():
        caller.x[i] = v
    authok = eq(rd("result", 8), bv(0, 8))
    parsed = eq(rd(plus("result", 8), 64), "size")
    domain = join(le(bv(9), "size"), le("size", bv(61449)), le("maximum", bv(61440)))
    bound = le(plus("size", -9), "maximum")
    request = eq(rd("packet", 8), bv(1, 8))
    for label, takes, end, guard, writes in (
        ("auth_error", [], 0xB0E138, app("not", authok), [("gate", 8, bv(3, 8))]),
        (
            "bad_open_length",
            [0xB0E118, 0xB0E170],
            0xB0E138,
            join(authok, app("not", join(parsed, bound))),
            [("gate", 8, bv(3, 8)), ("result", 16, bv(0x201, 16))],
        ),
        (
            "bad_type",
            [0xB0E118, 0xB0E17C],
            0xB0E138,
            join(authok, parsed, bound, app("not", request)),
            [("gate", 8, bv(3, 8)), ("result", 16, bv(0x201, 16))],
        ),
        (
            "admitted",
            [0xB0E118],
            0xB0E190,
            join(authok, parsed, bound, request),
            [(plus("gate", 2), 8, bv(1, 8)), ("gate", 16, bv(0x102, 16))],
        ),
    ):
        path = caller.at(caller.pc).path({end}, takes)
        check("serve_" + label, path, domain, guard, effects=stores(path, writes))
    preclear = ChannelTrace(p, 0xB0E190)
    preclear.x[21], preclear.x[22] = "reply", "rlen"
    preclear.path({ZERO})
    check(
        "serve_preclears_reply",
        preclear,
        le(bv(10), "rlen"),
        "true",
        span=bank(preclear, {0: "reply", 1: bv(0), 2: "rlen", 30: bv(0xB0E1A4)}),
        no_other_writes=stores(preclear, []),
    )
    facts = [
        eq(rd(plus(bv(TABLE), i), 64), address)
        for i, address in ((32, setter), (40, encrypt), (48, decrypt))
    ]
    facts.extend(eq(rd(bv(0x202D38 + i), 128), bv(0, 128)) for i in (0, 16))
    handoff(progs, names, check)
    return names, probes, facts


MUTATIONS = (
    (
        "shorten_service_ciphertext_allocation",
        "worker",
        0xB05CC8,
        0x529E0329,
        "serve_with_finished_channel.stack_arguments",
    ),
    ("open_with_send_key", "open", 0xB0800C, 0x910002C1, "receive_key.key"),
    (
        "truncate_authenticated_length",
        "open",
        0xB08038,
        0xD2800205,
        "decrypt_arguments.args",
    ),
    (
        "skip_one_output_byte_on_failed_tag",
        "open",
        0xB08068,
        0xD1000681,
        "failed_tag.wipe",
    ),
    (
        "publish_ciphertext_length",
        "open",
        0xB08094,
        0xF9000677,
        "authenticated_result.result",
    ),
    (
        "copy_second_half_twice",
        "cipher_set",
        0xB41E94,
        0xAD000401,
        "arbitrary_key.changed",
    ),
    ("clear_the_next_byte", "wipe", 0xB41544, 0x3900041F, "wipe_advance.writes"),
    (
        "shorten_initial_clear",
        "serve",
        0xB0E19C,
        0xD2800142,
        "serve_preclears_reply.span",
    ),
    ("allow_wrong_outer_type", "serve", 0xB0E178, 0x7100095F, "serve_admitted.route"),
)


def run(elf, solver, controls):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unknown service image")
    primitive = json.loads(
        (ROOT / "experiments/static-sha256/primitive-layout.json").read_bytes()
    )
    static = json.loads(
        (ROOT / "experiments/static-sha256/integration-layout.json").read_bytes()
    )
    layout = {
        k: primitive[k]
        for k in ("cipher_set", "aead_noise_encrypt", "aead_noise_decrypt")
    }
    layout.update(
        open=OPEN_LAYOUT,
        serve=json.loads((HERE / "chat-input-layout.json").read_bytes())["serve"],
        wipe=next(v for v in static.values() if int(v["pc"], 16) == WIPE),
    )
    layout["worker"] = json.loads((HERE / "chat-input-layout.json").read_bytes())[
        "worker"
    ]
    layout["memcpy"] = static["memcpy"]
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp)
        image = integration.bind_code(elf, p, digest, layout)
        raw = {
            k: (p / (k + ".bin")).read_bytes()
            for k in ("open", "serve", "cipher_set", "wipe", "worker", "memcpy")
        }
    table = integration.native.elf._linked_data(image, TABLE, 64, 6, relro=True)
    require(
        struct.unpack("<8Q", table)[4:7]
        == tuple(
            int(layout[k]["pc"], 16)
            for k in ("cipher_set", "aead_noise_encrypt", "aead_noise_decrypt")
        ),
        "cipher dispatch table changed",
    )
    require(
        integration.native.elf._linked_data(image, 0x202D38, 32, 4) == bytes(32),
        "wrong retirement key",
    )

    def check(code, one=None):
        program = {k: decode(buf, int(layout[k]["pc"], 16)) for k, buf in code.items()}
        names, queries, facts = claims(program, layout)
        if one:
            queries = {one: queries[one]}
        head = (
            uf_declarations()
            + "(declare-fun read128 ((_ BitVec 64)) (_ BitVec 128))\n"
            + declarations(names)
        )
        values = solve(
            solver,
            head
            + "(assert "
            + join(*facts)
            + ")\n"
            + "".join(
                f"(push)(assert {v})(check-sat)(pop)\n" for v in queries.values()
            ),
        )
        return dict(zip(queries, values, strict=True))

    copy_code = raw["memcpy"]
    copy_pc = int(layout["memcpy"]["pc"], 16)
    identity = {DST + i: SRC + i for i in range(SIZE)}
    labels, steps = channel_copy(decode(copy_code, copy_pc))
    require(labels == identity, "worker channel copy changes bytes")
    if controls:
        altered = bytearray(copy_code)
        off = 0xB8D3A4 - copy_pc
        word = struct.unpack_from("<I", altered, off)[0]
        struct.pack_into("<I", altered, off, (word & ~(127 << 15)) | (124 << 15))
        witness, _ = channel_copy(decode(bytes(altered), copy_pc))
        require(witness != identity, "changed channel tail was not detected")
    results = check(raw)
    invalid = {
        k: v
        for k, v in results.items()
        if v != ("sat" if k.endswith(".reachable") else "unsat")
    }
    require(not invalid, str(invalid))
    rejected = []
    if controls:
        for label, k, pc, word, goal in MUTATIONS:
            data = bytearray(raw[k])
            off = pc - int(layout[k]["pc"], 16)
            require(
                struct.unpack_from("<I", data, off)[0] != word,
                "unchanged negative control",
            )
            struct.pack_into("<I", data, off, word)
            require(
                check(raw | {k: bytes(data)}, goal)[goal] == "sat",
                "no channel counterexample for " + label,
            )
            rejected.append(label)
    response_bytes = (HERE / "response-record-evidence.json").read_bytes()
    frame_bytes = (HERE / "response-frame-evidence.json").read_bytes()
    wire = check_frame(elf, solver, True)
    require(
        wire.pop("elf_sha256") == digest
        and wire == json.loads(frame_bytes)["common_machine_replay"]
        and wire["response_proof_sha256"] == hashlib.sha256(response_bytes).hexdigest(),
        "different outbound worker proof",
    )
    return {
        "elf_sha256": digest,
        "finished_channel_copy": {
            "bytes": SIZE,
            "instructions_executed": steps,
            "wrong_final_store_rejected": controls,
        },
        "frame_proof_sha256": hashlib.sha256(frame_bytes).hexdigest(),
        "response_proof_sha256": hashlib.sha256(response_bytes).hexdigest(),
        "symbols": layout,
        "vtable_sha256": hashlib.sha256(table).hexdigest(),
        "machine_checks": results,
        "rejected_controls": rejected,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", default="z3")
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.controls), indent=2))
