#!/usr/bin/env python3
"""Check the worker's frame selection, positive and interrupted writes, and linked socket send arguments."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM
from chat_format_cuts import bank, le, same, stores
from check_decoder import HERE, IMAGES, integration
from check_large_zero import solve
from check_response_record import ResponseTrace
from check_response_record import run as check_record
from first_max_machine import app, bv, decode, eq, join
from kv_lifetime_machine import register, require
from prefill_machine import Stack, bits, declarations, narrow, plus, rd, uf_declarations
from response_frame_syscall import ASM, MUSL, socket_cuts

FRAME = 0xB06554
WRITE = 0xB0F42C
IOSTEP = 0xB13870
NIX = 0xB0F5AC
SEND = 0xB89B44
ENTRIES = {
    "frame": (
        FRAME,
        268,
        "_RINvNtCsbx7qpnpzxB3_17confined_boundary7effects11write_frameINtNtB4_6stream7CheckedINtNtCs2lc7NEgtP8a_14confined_nitro8protocol8StreamIoNtCs2g06ONDFP8N_5vsock11VsockStreamEEECsgMkMwc8WcH2_13nitro_service",
        "dd6c01387614f0c7faee31ce321d86b03cb09a8029c84f24bc7336757cd3cee4",
    ),
    "write": (
        WRITE,
        84,
        "_RNvXsf_Cs2g06ONDFP8N_5vsockNtB5_11VsockStreamNtNtNtCs3pgIowhdDUV_4core2io5write5Write5write",
        "4d7b6dcce34e29b59c8ccd07e1c252c2d06a9b77e9f698441543f95cdbad5b3a",
    ),
    "io_step": (
        IOSTEP,
        308,
        "_RNvNtCs2lc7NEgtP8a_14confined_nitro8protocol7io_step",
        "ba8cddd210967a92353341a738ce15f5cd6193bc0a75dc8557a375b2dd97e4a7",
    ),
    "nix_send": (
        NIX,
        80,
        "_RNvNtNtCsj9k3x8dwXCk_3nix3sys6socket4send",
        "8014859b6bf4c273ba6c28d30f413bb7ce283b12e953717bb0b27cd09232c7ab",
    ),
}


class FrameTrace(ResponseTrace):
    def walk(self, stops, decisions=()):
        ins = self.program[self.pc]
        if ins.mnemonic == "sturb":
            reg, mem = ins.operands
            require(
                mem.type == ARM64_OP_MEM
                and not mem.mem.index
                and not ins.writeback
                and not decisions,
                "unsupported byte store",
            )
            base = ins.reg_name(mem.mem.base)
            addr = plus(self.get({"fp": "x29"}.get(base, base)), mem.mem.disp)
            self.store(addr, 8, narrow(self.get(register(ins, reg)), 8))
            self.pc += 4
            return self
        if ins.mnemonic == "add" and ins.operands[2].type != ARM64_OP_IMM:
            a, b, c = (register(ins, x) for x in ins.operands)
            require(
                not ins.operands[2].shift.value
                and not ins.operands[2].ext
                and a.startswith("x"),
                "unexpected pointer add",
            )
            self.put(a, app("bvadd", bits(self.get(b)), bits(self.get(c))))
            self.pc += 4
            return self
        return super().walk(stops, decisions)


def symbolic(p):
    ids = {
        "frame",
        "stream",
        "buf",
        "n",
        "limit",
        "step",
        "sent",
        "i",
        "result",
        "workerio",
        "fd",
        "rc",
        "cipher",
    }
    names = ids | {f"r{i}" for i in range(31)}
    probes = {}

    def save(label, t, pre, guard, **facts):
        names.update(t.fresh)
        path = join(*t.conditions)
        probes[label + ".reachable"] = join(pre, path)
        probes[label + ".route"] = join(pre, app("distinct", guard, path))
        for field, v in facts.items():
            probes[label + "." + field] = join(pre, path, app("not", v))

    def abi(q, sp):
        return same(
            (q.sp, sp), (q.ret, "r30"), *[(q.x[i], f"r{i}") for i in range(19, 30)]
        )

    # Verify that the pointer passed to write_frame is the same allocation
    # supplied as the ciphertext destination at the preceding serve invocation.
    names.update(("reply", "wire", "request", "owner", "max_req", "max_reply"))
    issue = FrameTrace(p["worker"], 0xB05CC0)
    issue.sp = Stack(0)
    issue.x[29] = Stack(0x820)
    issue.x[4] = "n"
    issue.x[21] = "request"
    issue.x[22] = "reply"
    issue.x[23] = "cipher"
    issue.x[25], issue.x[28] = "max_req", "max_reply"
    issue.store(Stack(48), 64, "owner")
    issue.store(Stack(56), 64, "wire")
    issue = issue.at(issue.pc).path({0xB0E054})
    save(
        "worker_calls_serve",
        issue,
        "true",
        "true",
        args=bank(
            issue,
            {
                0: Stack(0x7EC),
                1: Stack(0x570),
                2: "owner",
                3: "wire",
                4: "n",
                5: "request",
                6: plus("n", -16),
                7: "reply",
                8: Stack(0x448),
                30: bv(0xB05CF8),
            },
        ),
        ciphertext=same(
            (issue.read(Stack(0), 64), bv(61450)),
            (issue.read(Stack(8), 64), "cipher"),
            (issue.read(Stack(16), 64), bv(61466)),
            (issue.read(Stack(24), 64), "max_req"),
            (issue.read(Stack(32), 64), "max_reply"),
        ),
    )
    service = FrameTrace(p["serve"], 0xB0E054)
    service.sp = Stack(192)
    service.path({0xB0E074})
    end = service.at(0xB0E138)
    for reg in range(19, 31):
        end.x[reg] = "clobbered"
    names.add("clobbered")
    end.path({None})
    save(
        "serve_restores_worker",
        end,
        "true",
        "true",
        abi=abi(end, Stack(192)),
        no_writes=stores(end, []),
    )
    w = FrameTrace(p["worker"], 0xB05CF8)
    w.sp = Stack(0)
    w.x[23] = "cipher"
    w.store(Stack(0x448), 8, narrow("result", 8))
    w.store(Stack(0x449), 8, bv(3, 8))
    w.store(Stack(0x450), 64, "n")
    w.store(Stack(0x138), 64, "workerio")
    tag = eq(narrow("result", 8), bv(0, 8))
    call = w.at(w.pc).path({FRAME}, [0xB05CFC])
    save(
        "response_frame",
        call,
        "true",
        join(tag, le("n", bv(61466))),
        arguments=bank(
            call, {0: "workerio", 1: "cipher", 2: "n", 3: bv(61466), 30: bv(0xB05D2C)}
        ),
        no_writes=stores(call, []),
    )
    err = w.at(w.pc).path({0xB05D38})
    save(
        "service_error_no_frame",
        err,
        "true",
        app("not", tag),
        status=eq(err.x[0], bv(3)),
        no_writes=stores(err, []),
    )
    oversized = w.at(w.pc).path({0xB05E20}, [0xB05CFC, 0xB05D14])
    save(
        "overcount_no_frame",
        oversized,
        "true",
        join(tag, app("bvugt", "n", bv(61466))),
        no_writes=stores(oversized, []),
    )

    init = FrameTrace(p["frame"], FRAME)
    init.sp = Stack(80)
    init.x[:4] = ["stream", "buf", "n", "limit"]
    small = le("limit", bv(61466))
    allowed = join(app("distinct", "n", bv(0)), le("n", "limit"))
    rejected = init.at(FRAME).path({None}, [0xB0655C])
    save(
        "bad_frame_size",
        rejected,
        small,
        app("not", allowed),
        abi=abi(rejected, Stack(80)),
        result=eq(rejected.x[0], bv(4)),
        no_writes=stores(rejected, []),
    )
    setup = init.at(FRAME).path({0xB065B4})
    header = Stack(12)
    save(
        "build_header",
        setup,
        small,
        allowed,
        bytes=same(
            *[
                (
                    setup.read(plus(header, i), 8),
                    app(f"(_ extract {31 - 8 * i} {24 - 8 * i})", "n"),
                )
                for i in range(4)
            ]
        ),
        first=bank(
            setup, {19: "n", 20: "buf", 21: "stream", 22: bv(0), 23: bv(4), 24: header}
        ),
        outside=stores(setup, []),
    )
    geometry = join(small, allowed)
    # Both loops use bounded progress. An interrupt repeats exactly the same suffix.
    # A finite stream of successes finishes because an advancing cursor is bounded.
    for name, base, extent, send, after, ready, failed, last, branch in (
        (
            "header",
            header,
            bv(4),
            0xB065B4,
            0xB065C8,
            0xB065DC,
            0xB06644,
            0xB065D8,
            0xB065C8,
        ),
        (
            "body",
            "buf",
            "n",
            0xB065F8,
            0xB0660C,
            0xB06620,
            0xB06644,
            0xB0661C,
            0xB0660C,
        ),
    ):
        loop = setup.at(send)
        loop.x[22] = "i"
        domain = join(geometry, app("bvult", "i", extent))
        rem = app("bvsub", extent, "i")
        ptr = app("bvadd", bits(base), "i")
        at_call = loop.at(send).path({WRITE})
        save(
            name + "_send",
            at_call,
            domain,
            "true",
            args=bank(at_call, {0: "stream", 1: ptr, 2: rem, 30: bv(after - 4)}),
            bounds=app("bvugt", rem, bv(0)),
        )
        convert = at_call.at(after - 4).path({IOSTEP})
        save(
            name + "_classify",
            convert,
            domain,
            "true",
            return_pc=bank(convert, {30: bv(after)}),
        )
        returned = loop.at(after)
        returned.x[0], returned.x[1] = "step", "sent"
        step_domain = join(
            domain, le("step", bv(2)), app("=>", eq("step", bv(0)), le("sent", rem))
        )
        advanced = app("bvadd", "i", "sent")
        for label, site, tag, choices, expect_index in (
            (
                "short",
                send,
                join(
                    eq("step", bv(0)),
                    app("bvugt", "sent", bv(0)),
                    app("bvult", "sent", rem),
                ),
                [last],
                advanced,
            ),
            ("done", ready, join(eq("step", bv(0)), eq("sent", rem)), [], extent),
            (
                "zero",
                failed,
                join(eq("step", bv(0)), eq("sent", bv(0))),
                [after + 4],
                "i",
            ),
            ("retry", send, eq("step", bv(1)), [branch], "i"),
            (
                "error",
                failed,
                eq("step", bv(2)),
                [branch, 0xB065A8 if name == "header" else 0xB065EC],
                "i",
            ),
        ):
            z = returned.at(after).path({site}, choices)
            save(
                name + "_" + label,
                z,
                step_domain,
                tag,
                cursor=bank(
                    z,
                    {
                        22: expect_index,
                        19: "n",
                        20: "buf",
                        21: "stream",
                        23: bv(4),
                        24: header,
                    },
                ),
                no_writes=stores(z, []),
            )
    body = setup.at(0xB065DC).path({0xB065F8})
    save(
        "after_header",
        body,
        geometry,
        "true",
        start=bank(body, {22: bv(0), 19: "n", 20: "buf", 21: "stream"}),
    )
    for label, pc, tag in [("success", 0xB06620, 255), ("failure", 0xB06644, 3)]:
        q = setup.at(pc).path({None})
        save(
            "frame_" + label,
            q,
            "true",
            "true",
            status=eq(q.x[0], bv(tag)),
            abi=abi(q, Stack(80)),
            no_writes=stores(q, []),
        )

    # The same pointer and length go from VsockStream::write through nix to libc send.
    t = FrameTrace(p["write"], WRITE)
    t.sp = Stack(32)
    t.x[:3] = ["stream", "buf", "n"]
    t.path({NIX})
    fd = rd("stream", 32)
    save(
        "vsock_call",
        t,
        "true",
        "true",
        args=bank(
            t,
            {
                0: app("(_ zero_extend 32)", fd),
                1: "buf",
                2: "n",
                3: bv(0x4000),
                8: Stack(0),
                30: bv(0xB0F448),
            },
        ),
    )
    nix = FrameTrace(p["nix_send"], NIX)
    nix.sp = Stack(32)
    nix.x[:4] = [app("(_ zero_extend 32)", fd), "buf", "n", bv(0x4000)]
    nix.x[8] = "result"
    nix.path({SEND})
    save(
        "libc_send",
        nix,
        "true",
        "true",
        args=bank(
            nix,
            {
                0: app("(_ zero_extend 32)", fd),
                1: "buf",
                2: "n",
                3: bv(0x4000),
                30: bv(0xB0F5C0),
            },
        ),
    )
    nret = nix.at(0xB0F5C0)
    nret.x[0] = "rc"
    nret.path({None})
    save(
        "send_count",
        nret,
        "true",
        app("distinct", "rc", bv(-1)),
        result=stores(nret, [(plus("result", 8), 64, "rc"), ("result", 32, bv(0, 32))]),
        abi=abi(nret, Stack(32)),
    )
    ioret = t.at(0xB0F448)
    ioret.store(Stack(0), 32, bv(0, 32))
    ioret.store(Stack(8), 64, "rc")
    ioret = ioret.at(ioret.pc).path({None}, [0xB0F44C])
    save(
        "socket_progress",
        ioret,
        "true",
        "true",
        result=bank(ioret, {0: bv(0), 1: "rc"}),
        abi=abi(ioret, Stack(32)),
    )
    classify = FrameTrace(p["io_step"], IOSTEP)
    classify.x[0] = bv(0)
    classify.x[1] = "rc"
    classify.path({None}, [0xB13874])
    save(
        "classify_progress",
        classify,
        "true",
        "true",
        progress=bank(classify, {0: bv(0), 1: "rc"}),
    )
    socket_cuts(p, names, save)
    return names, probes


MUTATIONS = (
    (
        "frame_wrong_response_length",
        "worker",
        0xB05D20,
        0xAA1703E2,
        "response_frame.arguments",
    ),
    ("swap_two_header_bytes", "frame", 0xB0659C, 0x381FE3B3, "build_header.bytes"),
    ("skip_partial_header", "frame", 0xB065D0, 0x910012D6, "header_short.route"),
    ("pass_entire_body_again", "frame", 0xB065F8, 0xAA1403E1, "body_send.args"),
    ("claim_success_on_zero", "frame", 0xB06610, 0xB50001A1, "body_zero.route"),
    (
        "replace_sendto_syscall",
        "sendto",
        0xB89B7C,
        0xD28019E0,
        "sendto_cancel_entry.args",
    ),
    ("drop_no_signal_flag", "write", 0xB0F440, 0x52800003, "vsock_call.args"),
)


def run(elf, solver, controls):
    h = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(h in IMAGES, "unknown service image")
    layout = {
        k: {"pc": hex(addr), "bytes": size, "symbol": sym, "sha256": sha}
        for k, (addr, size, sym, sha) in (ENTRIES | MUSL).items()
    }
    layout["worker"] = json.loads((HERE / "chat-input-layout.json").read_bytes())[
        "worker"
    ]
    layout["serve"] = json.loads((HERE / "chat-input-layout.json").read_bytes())[
        "serve"
    ]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        image = integration.bind_code(elf, path, h, layout)
        raw = {k: (path / (k + ".bin")).read_bytes() for k in layout}

    raw["cp_asm"] = integration.native.elf._linked_data(image, ASM, 48, 5)
    require(
        hashlib.sha256(raw["cp_asm"]).hexdigest()
        == "723fdbb0082f10230781a8b760737cbbb865f5edf3d8552e5f90abb013d51cea",
        "wrong cancellation entry or syscall",
    )
    layout["cp_asm"] = {
        "pc": hex(ASM),
        "bytes": 48,
        "sha256": "723fdbb0082f10230781a8b760737cbbb865f5edf3d8552e5f90abb013d51cea",
    }

    def check(data, only=None):
        p = {k: decode(buf, int(layout[k]["pc"], 16)) for k, buf in data.items()}
        names, q = symbolic(p)
        if only:
            q = {only: q[only]}
        head = uf_declarations() + declarations(names)
        return dict(
            zip(
                q,
                solve(
                    solver,
                    head
                    + "".join(
                        f"(push)(assert {v})(check-sat)(pop)\n" for v in q.values()
                    ),
                ),
                strict=True,
            )
        )

    answers = check(raw)
    wrong = {
        k: v
        for k, v in answers.items()
        if v != ("sat" if k.endswith(".reachable") else "unsat")
    }
    require(not wrong, str(wrong))
    controls_failed = []
    if controls:
        for label, k, pc, word, goal in MUTATIONS:
            copy = bytearray(raw[k])
            offset = pc - int(layout[k]["pc"], 16)
            require(
                struct.unpack_from("<I", copy, offset)[0] != word, "unchanged mutation"
            )
            struct.pack_into("<I", copy, offset, word)
            require(
                check(raw | {k: bytes(copy)}, goal)[goal] == "sat",
                "missing wire counterexample " + label,
            )
            controls_failed.append(label)
    predecessor = (HERE / "response-record-evidence.json").read_bytes()
    saved = json.loads(predecessor)
    physical = check_record(elf, solver, True)
    require(
        physical.pop("elf_sha256") == h
        and physical == saved["machine"]
        and h in {v["elf_sha256"] for v in saved["images"].values()},
        "different service response or caller",
    )
    return {
        "elf_sha256": h,
        "symbols": layout,
        "response_proof_sha256": hashlib.sha256(predecessor).hexdigest(),
        "proof_results": answers,
        "semantic_controls": controls_failed,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", default="z3")
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.controls), indent=2))
