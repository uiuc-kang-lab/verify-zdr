#!/usr/bin/env python3
"""Check the selected native chat return and response plaintext through the record encoder."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from capstone.arm64 import ARM64_OP_IMM
from chat_format_cuts import bank, le, same, stores
from check_decoder import HERE, IMAGES, integration
from check_large_zero import solve
from first_max_machine import app, bv, decode, eq, join
from format_machine import FormatTrace
from kv_lifetime_machine import register, require
from prefill_machine import (
    ZERO,
    Stack,
    Trace,
    bits,
    declarations,
    narrow,
    plus,
    rd,
    uf_declarations,
)
from text_machine import call_arguments

ENCODE = 0xB4C0B8
RECORD = {
    "symbol": "_RNvNtCsbx7qpnpzxB3_17confined_boundary11composition15encode_response",
    "pc": hex(ENCODE),
    "bytes": 548,
    "sha256": "42289edec5062bd2e1fea7ad982f7526d93cff42878cdbf545f7c9942a23d15e",
}


class ResponseTrace(FormatTrace):
    def path(self, stops, taken=()):
        """Use actual branch destinations, and record stores on each side of the external clear."""
        remaining = set(taken)
        seen = set()
        self.before_clear = None
        while self.pc not in stops:
            pc = self.pc
            require(pc not in seen, "loop in the response encoder")
            seen.add(pc)
            ins = self.program[pc]
            op, operands = ins.mnemonic, ins.operands
            take = pc in remaining
            remaining.discard(pc)
            branch = op.startswith("b.") or op in ("cbz", "cbnz", "tbnz", "tbz")
            ends = {pc + 4}
            if branch or op == "b" or (op == "bl" and operands[0].imm in stops):
                ends.add(operands[-1].imm)
            if op == "ret":
                ends.add(None)
            if op == "cmp":
                left = register(ins, operands[0])
                width = 32 if left.startswith("w") else 64
                right = (
                    bv(operands[1].imm, width)
                    if operands[1].type == ARM64_OP_IMM
                    else bits(self.get(register(ins, operands[1])))
                )
                greater = app("bvsgt", bits(self.get(left)), right)
            if op == "bl" and operands[0].imm == ZERO:
                require(self.before_clear is None, "unexpected second response clear")
                self.before_clear = len(
                    [s for s in self.stores if not isinstance(s[0], Stack)]
                )
            if op in ("cbnz", "tbz", "tbnz"):
                Trace.run(self, ends, (take,))
            else:
                self.walk(ends, (pc,) if take else ())
            if op == "cmp":
                self.flags["gt"] = greater
        require(not remaining, "unused response branch choice")
        return self


def byte_at_return(state, status):
    """Interpret actual byte stores and the checked memset at an arbitrary response offset."""
    address = app("bvadd", "reply", "index")
    old = rd(address, 8)
    value = old
    writes = [row for row in state.stores if not isinstance(row[0], Stack)]
    for i, (ptr, width, word) in enumerate(writes):
        if state.before_clear == i:
            (call,) = state.calls
            dest, fill, count = call[1][:3]
            inside = app("bvult", app("bvsub", address, dest), count)
            value = app("ite", inside, narrow(fill, 8), value)
        require(width == 8, "unexpected non-byte response store")
        value = app("ite", eq(address, bits(ptr)), word, value)
    header = app(
        "ite",
        eq("index", bv(0)),
        bv(2, 8),
        app(
            "ite",
            eq("index", bv(9)),
            bv(status, 8),
            rd(app("bvadd", "packet", "index"), 8),
        ),
    )
    expected = app(
        "ite", app("bvult", "index", bv(10)), header, bv(0, 8) if status else old
    )
    # The mutable gate and reply region are separate borrows. The read-only request
    # and private callee stack also remain disjoint, as assumed by the native cuts.
    separate_gate = app(
        "or", le(plus("gate", 4), "reply"), le(app("bvadd", "reply", "length"), "gate")
    )
    memory = join(
        separate_gate,
        le("gate", plus("gate", 4)),
        le("reply", app("bvadd", "reply", "length")),
        app("bvult", "index", "length"),
    )
    return app("=>", memory, eq(value, expected))


def obligations(programs):
    groups = {}
    names = {
        "gate",
        "index",
        "reply",
        "packet",
        "wire",
        "length",
        "kind",
        "count",
        "stop",
        "frame",
    }
    names.update(f"r{i}" for i in range(31))

    def save(name, state, domain, expected_path, **goals):
        names.update(state.fresh)
        path = join(*state.conditions)
        groups[name + ".reachable"] = join(domain, path)
        groups[name + ".route"] = join(domain, app("distinct", expected_path, path))
        for field, predicate in goals.items():
            groups[name + "." + field] = join(domain, path, app("not", predicate))

    serve = programs["serve"]
    # The validated-request route marks the gate running and reserves ten header bytes.
    admitted = ResponseTrace(serve, 0xB0E180)
    admitted.x[9] = "gate"
    admitted.path({0xB0E190})
    save(
        "admit_handler",
        admitted,
        "true",
        "true",
        gate_state=stores(
            admitted, [(plus("gate", 2), 8, bv(1, 8)), ("gate", 16, bv(0x0102, 16))]
        ),
    )
    sizing = ResponseTrace(serve, 0xB0E1A4)
    sizing.x[21] = "reply"
    sizing.x[22] = "length"
    sizes = join(le(bv(10), "length"), le("length", bv(61450)))
    for name, take, guard, clears in (
        ("empty", [0xB0E1B0], eq("length", bv(10)), []),
        (
            "nonempty",
            [],
            app("bvugt", "length", bv(10)),
            [(ZERO, (plus("reply", 10), bv(0), plus("length", -10)))],
        ),
    ):
        fit = sizing.at(sizing.pc).path({0xB0E1C8}, take)
        save(
            "body_capacity_" + name,
            fit,
            sizes,
            guard,
            span=bank(
                fit, {1: "reply", 21: "reply", 22: "length", 23: plus("length", -10)}
            ),
            clear=call_arguments(fit, clears),
        )
    # The chat callee writes an ordinary 24-byte result at the address given in x8.
    entry = ResponseTrace(serve, 0xB0E298)
    entry.sp = Stack(0)
    entry.x[29] = Stack(96)
    entry.q0 = "read_template_limits"
    entry.x[21] = "reply"
    entry.x[23] = plus("length", -10)
    entry.path({0xB0B57C})
    save(
        "chat_entry",
        entry,
        "true",
        "true",
        return_frame=bank(
            entry,
            {
                6: plus("reply", 10),
                7: plus("length", -10),
                8: Stack(40),
                30: bv(0xB0E2BC),
            },
        ),
    )
    incoming = ResponseTrace(serve, 0xB0E2BC)
    incoming.sp = Stack(0)
    for r, name in {
        21: "reply",
        22: "length",
        25: "gate",
        26: "packet",
        27: "wire",
    }.items():
        incoming.x[r] = name
    incoming.store(Stack(40), 64, "count")
    incoming.store(Stack(48), 64, "generated")
    names.add("generated")
    incoming.store(Stack(56), 8, narrow("stop", 8))
    tag = narrow("stop", 8)
    for name, take, guard, kind in (
        ("complete", [0xB0E2D4], le(tag, bv(2, 8)), 0),
        ("cancel", [], eq(tag, bv(3, 8)), 2),
        ("error", [0xB0E2C4], eq(tag, bv(255, 8)), 1),
    ):
        s = incoming.at(incoming.pc).path({ENCODE}, take)
        args = {
            0: "gate",
            1: "reply",
            2: "length",
            3: "packet",
            4: "wire",
            5: bv(kind),
            30: bv(0xB0E2EC),
        }
        if kind == 0:
            args[6] = "count"
        legal = app("or", le(tag, bv(3, 8)), eq(tag, bv(255, 8)))
        save(
            "chat_" + name,
            s,
            legal,
            guard,
            arguments=bank(s, args),
            unchanged=stores(s, []),
        )

    proc = ResponseTrace(programs["record"], ENCODE)
    proc.sp = Stack(64)
    proc.x[:7] = ["gate", "reply", "length", "packet", "wire", "kind", "count"]
    domain = join(
        eq(rd("gate", 8), bv(2, 8)),
        le(bv(10), "length"),
        le("length", bv(61450)),
        le(bv(9), "wire"),
        le("wire", bv(61449)),
        le("kind", bv(3)),
    )
    fits = le("count", plus("length", -10))
    for name, kind, fits_guard, take, status in (
        ("complete", 0, fits, [], 0),
        ("overcount", 0, app("not", fits), [0xB4C10C], 3),
        ("rejected", 1, "true", [0xB4C100], 1),
        ("cancelled", 2, "true", [0xB4C0FC], 2),
        ("failed", 3, "true", [0xB4C0FC, 0xB4C138], 3),
    ):
        s = proc.at(ENCODE).path({None}, take)
        expected = [
            ("gate", 8, bv(3, 8)),
            (plus("gate", 3), 8, bv(1, 8)),
            ("reply", 8, bv(2, 8)),
            (plus("reply", 9), 8, bv(status, 8)),
        ]
        expected.extend(
            (plus("reply", i), 8, rd(plus("packet", i), 8)) for i in range(1, 9)
        )
        length = bv(10) if status else plus("count", 10)
        save(
            "record_" + name,
            s,
            domain,
            join(eq("kind", bv(kind)), fits_guard),
            writes=stores(s, expected),
            each_response_byte=byte_at_return(s, status),
            length=eq(s.x[0], length),
            clear=call_arguments(
                s, [(ZERO, ("reply", bv(0), "length"))] if status else []
            ),
            clear_order="true"
            if s.before_clear == (2 if status else None)
            else "false",
            abi=same(
                (s.ret, "r30"),
                (s.sp, Stack(64)),
                *[(s.x[i], f"r{i}") for i in range(19, 30)],
            ),
        )

    # Follow the record length to the actual indirect AEAD call of the one-use channel.
    # Its vtable and state pointers are read from the channel itself.
    names.update(("channel", "cipher", "sealed", "plain"))
    chan, cipher = "channel", "cipher"
    tail = ResponseTrace(serve, 0xB0E2EC)
    tail.sp = Stack(0)
    tail.x[29] = Stack(96)
    tail.store(Stack(200), 64, cipher)
    tail.x[0], tail.x[19], tail.x[21], tail.x[22], tail.x[24] = (
        "plain",
        plus("length", 16),
        "reply",
        "length",
        chan,
    )
    geometry = join(le(bv(10), "plain"), le("plain", "length"), le("length", bv(61450)))
    state_ptr = rd(plus(chan, 264), 64)
    vtable = rd(plus(chan, 272), 64)
    available = lambda addr: eq(
        app("bvand", rd(plus(chan, addr), 8), bv(1, 8)), bv(0, 8)
    )
    usable = join(available(280), available(282))
    ready = tail.at(tail.pc).path({0xB0E33C})
    save(
        "install_key",
        ready,
        geometry,
        usable,
        input=bank(
            ready,
            {
                0: state_ptr,
                1: chan,
                21: "reply",
                23: "plain",
                24: cipher,
                26: vtable,
                27: rd(plus(vtable, 32), 64),
            },
        ),
        consume=stores(ready, [(plus(chan, 280), 8, bv(1, 8))]),
    )
    for name, pc, guard in (
        ("used", 0xB0E320, app("not", available(280))),
        ("disabled", 0xB0E328, join(available(280), app("not", available(282)))),
    ):
        fail = tail.at(tail.pc).path({0xB0E138}, [pc])
        save(
            "seal_" + name,
            fail,
            geometry,
            guard,
            failure=stores(
                fail,
                [
                    (plus(chan, 280), 8, bv(1, 8)),
                    (plus(chan, 282), 8, bv(1, 8)),
                    ("r20", 16, bv(257, 16)),
                ],
            ),
        )

    def indirect(state, pc, reg):
        ins = serve[pc]
        require(
            ins.mnemonic == "blr" and register(ins, ins.operands[0]) == reg,
            "unexpected callback",
        )
        # Ordinary return of the callback can replace all caller-saved registers.
        result = state.at(pc + 4)
        for i in (*range(19), 30):
            var = f"return_{pc:x}_{i}"
            result.x[i] = var
            names.add(var)
        return result

    arg = indirect(ready, 0xB0E33C, "x27").path({0xB0E364})
    save(
        "seal_arguments",
        arg,
        "true",
        "true",
        abi=bank(
            arg,
            {
                0: state_ptr,
                1: bv(0),
                2: Stack(95),
                3: bv(0),
                4: "reply",
                5: "plain",
                6: cipher,
                7: plus("length", 16),
                8: rd(plus(vtable, 40), 64),
            },
        ),
        no_writes=stores(arg, []),
    )
    result = indirect(arg, 0xB0E364, "x8")
    result.x[0] = "sealed"
    result.path({0xB0E37C})
    save(
        "retire_key",
        result,
        "true",
        "true",
        arguments=bank(
            result,
            {
                0: state_ptr,
                1: bv(0x202D38),
                19: "sealed",
                25: plus("plain", 16),
                27: rd(plus(vtable, 32), 64),
            },
        ),
        stores=stores(result, []),
    )
    returned = indirect(result, 0xB0E37C, "x27")
    for name, take, dest, expected, writes in (
        (
            "exact",
            [],
            0xB0E138,
            eq("sealed", plus("plain", 16)),
            [(plus("r20", 8), 64, plus("plain", 16)), ("r20", 8, bv(0, 8))],
        ),
        (
            "wrong",
            [0xB0E388],
            0xB0E3EC,
            app("distinct", "sealed", plus("plain", 16)),
            [],
        ),
    ):
        test = returned.at(returned.pc).path({dest}, take)
        save(
            "seal_length_" + name, test, geometry, expected, stores=stores(test, writes)
        )
    return names, groups


def query(programs, solver, only=None):
    names, groups = obligations(programs)
    if only is not None:
        groups = {only: groups[only]}
    script = (
        uf_declarations()
        + declarations(names)
        + "".join(
            f"(push)(assert {expr})(check-sat)(pop)\n" for expr in groups.values()
        )
    )
    return dict(zip(groups, solve(solver, script), strict=True))


MUTATIONS = (
    (
        "take_token_count_as_bytes",
        "serve",
        0xB0E3C0,
        0xF9401BE6,
        "chat_complete.arguments",
    ),
    (
        "release_cancellation_as_failure",
        "serve",
        0xB0E2D8,
        0x52800065,
        "chat_cancel.arguments",
    ),
    (
        "truncate_success_length",
        "record",
        0xB4C1F8,
        0x910024C0,
        "record_complete.length",
    ),
    (
        "release_oversized_count",
        "record",
        0xB4C10C,
        0x540001C3,
        "record_overcount.route",
    ),
    (
        "copy_wrong_request_id_byte",
        "record",
        0xB4C1F4,
        0x39401E88,
        "record_complete.writes",
    ),
    ("clear_only_ten_bytes", "record", 0xB4C154, 0xD2800142, "record_cancelled.clear"),
    ("seal_wrong_slice_length", "serve", 0xB0E358, 0xAA1903E5, "seal_arguments.abi"),
    (
        "accept_short_ciphertext",
        "serve",
        0xB0E380,
        0xEB17027F,
        "seal_length_exact.route",
    ),
)


def run(elf, solver, controls):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unknown service image")
    layout = {
        "serve": json.loads((HERE / "chat-input-layout.json").read_bytes())["serve"],
        "record": RECORD,
    }
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        image = integration.bind_code(elf, work, digest, layout)
        require(
            integration.native.elf._linked_data(image, 0x202D38, 32, 4) == bytes(32),
            "key retirement constant changed",
        )
        raw = {k: (work / (k + ".bin")).read_bytes() for k in layout}
    programs = {k: decode(v, int(layout[k]["pc"], 16)) for k, v in raw.items()}
    results = query(programs, solver)
    require(
        all(
            v == ("sat" if k.endswith(".reachable") else "unsat")
            for k, v in results.items()
        ),
        str(
            {
                k: v
                for k, v in results.items()
                if v != ("sat" if k.endswith(".reachable") else "unsat")
            }
        ),
    )
    rejected = []
    if controls:
        for name, k, pc, word, goal in MUTATIONS:
            data = bytearray(raw[k])
            base = int(layout[k]["pc"], 16)
            old = struct.unpack_from("<I", data, pc - base)[0]
            require(old != word, "unchanged response control")
            struct.pack_into("<I", data, pc - base, word)
            bad = query(programs | {k: decode(bytes(data), base)}, solver, goal)
            require(bad[goal] == "sat", "missing semantic counterexample for " + name)
            rejected.append(name)
    text_bytes = (HERE / "text-decode-evidence.json").read_bytes()
    chat_bytes = (HERE / "greedy-text-evidence.json").read_bytes()
    text_proof = json.loads(text_bytes)
    greedy_proof = json.loads(chat_bytes)
    handoff = greedy_proof["source_and_semantic_controls"]["native_handoff"]
    label = next(k for k, v in handoff["images"].items() if v == digest)
    native = text_proof["common_machine_results"]
    expected_chat = json.loads((HERE / "chat-input-layout.json").read_bytes())[
        "chat_bounded"
    ]
    require(
        handoff["text_record_sha256"] == hashlib.sha256(text_bytes).hexdigest()
        and text_proof["images"][label]["elf_sha256"] == digest
        and native["symbols"]["chat_bounded"]["sha256"] == expected_chat["sha256"]
        and int(expected_chat["pc"], 16) == 0xB0B57C
        and all(
            native["proofs"][case + ".record"] == "unsat"
            for case in ("cancelled", "decode_success", "decode_error")
        ),
        "producer and tokenizer chat results differ",
    )
    return {
        "elf_sha256": digest,
        "greedy_chat_receipt_sha256": hashlib.sha256(chat_bytes).hexdigest(),
        "symbols": layout,
        "solver_results": results,
        "rejected_controls": rejected,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--solver", default="z3")
    parser.add_argument("--controls", action="store_true")
    a = parser.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.controls), indent=2))
