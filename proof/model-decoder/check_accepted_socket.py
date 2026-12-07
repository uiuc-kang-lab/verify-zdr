#!/usr/bin/env python3
"""Qualify the descriptor from the successful service accept to its application frame."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from accepted_socket_machine import Address, analyze, def_sites, path_to
from accepted_socket_vectors import run as vectors
from check_decoder import HERE, ROOT, IMAGES, integration
from kv_lifetime_machine import decoded, require

LAYOUT = HERE / "accepted-socket-layout.json"
A = lambda n: Address("stack", n)
SOCKET = Address("socket")
BORROW = 0x138
ACCEPT = 0xB0D1F0
SERVE = 0xB0D37C
RESPONSE = 0xB05D28
RECEIPT = 0xB05D6C


def at(code, pc, op, arg):
    i = code[pc]
    require((i.mnemonic, i.op_str) == (op, arg), f"unexpected {op} boundary at {pc:#x}")


def registers(states, pc, **facts):
    require(
        all(states[pc].get(k) == v for k, v in facts.items()),
        f"incorrect native operands at {pc:#x}",
    )


def public_accept(code):
    # Nonnegative kernel fd on the ordinary accept4 path, before fallback.
    c = code["accept4"]
    at(c, 0xB899A4, "cbz", "w3, #0xb89a7c")
    at(c, 0xB899F4, "tbz", "w0, #0x1f, #0xb89a64")
    left, unknown, _ = analyze(
        c,
        0xB899A4,
        0xB899E8,
        {"sp": A(512), "x0": "listener", "x1": A(32), "x2": A(64), "x3": 0x80000},
        {},
    )
    registers(
        left,
        0xB899E8,
        x0=242,
        x1="listener",
        x2=A(32),
        x3=A(64),
        x4=0x80000,
        x5=0,
        x6=0,
    )
    at(c, 0xB899E8, "bl", "#0xb8dab0")
    at(c, 0xB899EC, "bl", "#0xb86b54")
    # The ordinary success branch skips all errno/fallback code.
    mid, _, _ = analyze(c, 0xB899E8, 0xB899F4, {"sp": A(512)}, {})
    registers(mid, 0xB899F4, x0="accepted", x23="accepted")
    right, _, _ = analyze(c, 0xB89A64, 0xB89A78, {"sp": A(512), "x23": "accepted"}, {})
    registers(right, 0xB89A78, x0="accepted")
    c = code["listener_accept"]
    at(c, 0xB0F328, "tbnz", "w0, #0x1f, #0xb0f350")
    begin, unknown, _ = analyze(
        c,
        0xB0F2E8,
        0xB0F34C,
        {"sp": A(2048), "x0": Address("listener"), "x8": A(0)},
        {0: 4, 4: 4, 2048 - 64 + 28: 4},
    )
    registers(begin, 0xB0F324, x0="listener", x1=A(1996), x2=A(2012), x3=0x80000)
    require(
        begin[0xB0F324].get(("cell", 2012)) == 16
        and begin[0xB0F34C].get(("cell", 0)) == 0
        and begin[0xB0F34C].get(("cell", 4)) == "accepted"
        and not unknown,
        "wrong accept result object / socklen",
    )
    return {
        "syscall": 242,
        "flags": 0x80000,
        "address_bytes": 16,
        "result_fd_offset": 4,
    }


def session(code):
    c = code["session"]
    # No straight-line assumption across the preparation and allocation error paths.
    for r, base, add, ends0, ends1 in (
        ("x24", 0xB0CB48, 0xB0CB54, "x24, sp, #0x10, lsl #12", "x24, x24, #0x258"),
        ("x26", 0xB0CC08, 0xB0CC14, "x26, sp, #0x10, lsl #12", "x26, x26, #0x350"),
    ):
        at(c, base, "add", ends0)
        at(c, add, "add", ends1)
        require(
            def_sites(c, r, 0xB0CA90, add) == {base}
            and def_sites(c, r, 0xB0CA90, 0xB0D1D8) == {add},
            "unestablished outer stack base " + r,
        )
    require(def_sites(c, "sp", 0xB0CA90, 0xB0D1D8) == {None}, "moving session stack")
    at(c, 0xB0D1F4, "ldr", "w8, [x26]")
    at(c, 0xB0D1F8, "cbz", "w8, #0xb0d23c")
    require(
        0xB0D1FC not in path_to(c, 0xB0D1F8, SERVE),
        "failed accept reaches successful service",
    )
    initial = {
        "sp": A(0),
        "x24": A(0x10258),
        "x26": A(0x10350),
        ("cell", 0x10354): "listener",
    }
    slots = {0x10354: 4, 0x10294: 4, 0x10298: 4, 0x1029C: 4}
    s, unknown, calls = analyze(c, 0xB0D1D8, SERVE, initial, slots, True)
    registers(s, ACCEPT, x0=A(0x10294), x8=A(0x10350))
    require(s[ACCEPT].get(("cell", 0x10294)) == "listener", "incorrect listener object")
    registers(s, 0xB0D248, x0="listener")
    registers(s, 0xB0D258, x8=A(0x10350))
    registers(s, 0xB0D2E4, x8=A(0x21440))
    registers(s, 0xB0D318, x0=A(0x10368), x1=A(0x21458), x2=0x11050)
    registers(s, SERVE, x0=A(0x10298), x2=A(0x48), x3=A(0x10350))
    at(c, SERVE, "bl", "#0xb05778")
    require(
        not unknown
        and s[SERVE].get(("cell", 0x10298)) == "accepted"
        and s[SERVE].get(("cell", 0x1029C)) == "accepted",
        "wrong borrowed stream or cancellation fd",
    )
    expected = {
        ACCEPT: 0xB0F2E8,
        0xB0D248: 0xB8FBCC,
        0xB0D258: 0xB12BD4,
        0xB0D2E4: 0xB3DC04,
        0xB0D318: 0xB8D220,
        0xB0D35C: 0xB0E9F0,
    }
    require(dict(calls) == expected, "unexpected writable session helper")
    return {
        "successful_path_instructions": len(s),
        "close_listener": hex(0xB0D248),
        "stream": hex(0x10298),
        "cancel_fd": hex(0x1029C),
    }


# Concrete ordinary return summaries used at the worker call sites. The named
# service-level mutable borrows (producer/heaps) are distinct from the stream
# object and the SP+0x138 slot. Output-address checks cover caller stack writes.
STACK_OUTPUTS = {
    0xB057BC: {"x8": 0x570},
    0xB0585C: {"x8": 0x108},
    0xB05868: {"x8": 0x120},
    0xB0599C: {"x0": 0x40, "x8": 0x570},
    0xB059BC: {"x0": 0x160},
    0xB05C08: {"x0": 0x570},
    0xB05C28: {"x0": 0x570, "x3": 0x410, "x8": 0x448},
    0xB05C4C: {"x0": 0x570},
    0xB05A8C: {"x0": 0x570, "x2": 0x3E0},
    0xB05C8C: {"x0": 0x448},
    0xB05CF4: {"x0": 0x7EC, "x1": 0x570, "x8": 0x448},
}
TARGETS = {
    0xB057BC: 0xB41254,
    0xB05824: 0xB0F1E4,
    0xB05830: 0xB0F1E0,
    0xB0583C: 0xB0F1E4,
    0xB05848: 0xB0F1E0,
    0xB0585C: 0xB414B4,
    0xB05868: 0xB414B4,
    0xB0586C: 0xB0F1E4,
    0xB05878: 0xB0F1E0,
    0xB058E8: 0xB0F3D8,
    0xB058EC: 0xB13870,
    0xB0595C: 0xB0F3D8,
    0xB05960: 0xB13870,
    0xB0599C: 0xB0E428,
    0xB059BC: 0xB8D220,
    0xB05A2C: 0xB4C2DC,
    0xB05A4C: 0xB0C328,
    0xB05A64: 0xB0C328,
    0xB05A8C: 0xB06440,
    0xB05C08: 0xB8D220,
    0xB05C28: 0xB0E8B8,
    0xB05C4C: 0xB8D220,
    0xB05C68: 0xB06554,
    0xB05C8C: 0xB06440,
    0xB05CF4: 0xB0E054,
}


def worker(code):
    c = code["worker"]
    s, unknown, calls = analyze(
        c, 0xB05778, RECEIPT, {"sp": A(0x880), "x0": SOCKET}, {BORROW: 8}
    )
    require(
        not unknown and dict(calls) == (TARGETS | {RESPONSE: 0xB06554}),
        "unclassified explicit store or call",
    )
    for pc, regs in STACK_OUTPUTS.items():
        registers(s, pc, **{r: A(n) for r, n in regs.items()})
    # Local output ranges of the constructors below the private borrow. The
    # second 24-byte SecretBuffer ends exactly where the stream slot begins.
    for pc, reg, extent in (
        (0xB0585C, "x8", 24),
        (0xB05868, "x8", 24),
        (0xB0599C, "x0", 64),
    ):
        pointer = s[pc][reg]
        require(
            pointer.owner == "stack" and pointer.offset + extent <= BORROW,
            "constructor output aliases the stored borrow",
        )
    for pc, regs in STACK_OUTPUTS.items():
        for reg, start in regs.items():
            if start >= BORROW:
                require(
                    s[pc][reg].offset >= BORROW + 8,
                    "callee stack output overlaps the stored borrow",
                )
    for pc, region, length in (
        (0xB059BC, 0x160, 632),
        (0xB05C08, 0x570, 632),
        (0xB05C4C, 0x570, 288),
    ):
        registers(s, pc, x0=A(region), x2=length)
    registers(s, 0xB05894, x25=SOCKET)
    for pc, reg in (
        (0xB058E8, "x0"),
        (0xB0595C, "x0"),
        (0xB05A8C, "x1"),
        (0xB05C68, "x0"),
        (0xB05C8C, "x1"),
        (RESPONSE, "x0"),
        (RECEIPT, "x1"),
    ):
        registers(s, pc, **{reg: SOCKET})
    for pc in (0xB05A4C, 0xB05A64):
        registers(s, pc, x0=A(BORROW))
    require(s[RESPONSE].get(("cell", BORROW)) == SOCKET, "wrong response socket spill")
    registers(s, RESPONSE, x3=61466)
    at(c, RESPONSE, "bl", "#0xb06554")
    at(c, RECEIPT, "bl", "#0xb06440")
    registers(s, RECEIPT, x0=A(0x448), x1=SOCKET, x2=A(0x7F0), x3=32, x4=32)
    for key, start, end, xreg in (
        ("checked_write", 0xB0C328, 0xB0C36C, "x0"),
        ("stream_write", 0xB0F42C, 0xB0F444, "x0"),
    ):
        arg = Address("borrow") if key == "checked_write" else SOCKET
        checker, unknown, _ = analyze(
            code[key],
            start,
            end,
            {"sp": A(4096), "x0": arg, "x1": Address("bytes")},
            {},
        )
        require(not unknown, "unclassified socket-wrapper write")
        registers(
            checker, end, **{xreg: SOCKET if key == "checked_write" else "accepted"}
        )
    # Every ordinary return of these borrowing socket helpers is checked. The
    # receiver is separate from caller results/read buffers and private stack.
    helper_args = {
        "checked_write": {"x0": Address("borrow"), "x1": Address("input")},
        "frame": {"x0": SOCKET, "x1": Address("input")},
        "checked_read": {
            "x0": Address("result"),
            "x1": SOCKET,
            "x2": Address("output"),
        },
        "stream_read": {"x0": SOCKET, "x1": Address("output")},
        "stream_write": {"x0": SOCKET, "x1": Address("input")},
    }
    returns = {}
    for key, args in helper_args.items():
        pg = code[key]
        stops = [pc for pc, i in pg.items() if i.mnemonic == "ret"]
        require(stops, "no normal socket-helper return")
        pcs = set()
        for stop in stops:
            by_pc, unknown, _ = analyze(pg, min(pg), stop, {"sp": A(4096), **args}, {})
            require(not unknown, "unclassified write in socket helper " + key)
            pcs.update(by_pc)
            if key == "checked_read":
                for site in (0xB064A0, 0xB06500):
                    if site in by_pc:
                        registers(by_pc, site, x0=SOCKET)
            if key == "stream_read" and 0xB0F3F0 in by_pc:
                registers(by_pc, 0xB0F3F0, x0="accepted", x3=0)
        returns[key] = {"normal_returns": len(stops), "instructions": len(pcs)}
    return {
        "instructions_reaching_receipt": len(s),
        "classified_calls": len(calls),
        "socket_helpers": returns,
        "unclassified_store_sites": 0,
        "endpoint_spill": hex(BORROW),
        "response_writer": hex(RESPONSE),
        "handshake_writer": hex(0xB05C68),
        "request_reader": hex(0xB05C8C),
        "receipt_reader": hex(RECEIPT),
    }


def proof(code):
    return {
        "accept": public_accept(code),
        "session": session(code),
        "worker": worker(code),
    }


def controls(code):
    # Each change is decoded again before repeating the same semantic proof.
    changes = {
        "accept_family_in_place_of_returned_fd": ("listener_accept", 0xB0F330, None),
        "skip_accept_tag_test": ("session", 0xB0D1F8, 0xD503201F),
        "store_listener_as_stream": ("session", 0xB0D244, None),
        "close_returned_connection": ("session", 0xB0D240, None),
        "borrow_cancellation_copy": ("session", 0xB0D370, None),
        "remember_second_argument_as_stream": ("worker", 0xB057A0, None),
        "send_response_on_adjacent_handle": ("worker", 0xB05D18, None),
        "read_receipt_from_adjacent_handle": ("worker", 0xB05D54, None),
        "load_adjacent_write_descriptor": ("stream_write", 0xB0F438, None),
    }
    rejected = {}
    for label, (component, pc, word) in changes.items():
        ins = code[component][pc]
        raw = int.from_bytes(ins.bytes, "little")
        if word is None:
            if label == "accept_family_in_place_of_returned_fd":
                word = (raw & ~31) | 20
            elif label == "store_listener_as_stream":
                word = (raw & ~31) | 22
            elif label == "close_returned_connection":
                word = (raw & ~(31 << 16)) | (23 << 16)
            elif label == "borrow_cancellation_copy":
                word = raw + (4 << 10)
            elif label == "remember_second_argument_as_stream":
                word = (raw & ~(31 << 16)) | (1 << 16)
            elif label == "send_response_on_adjacent_handle":
                word = raw + (1 << 10)
            else:
                word = raw + (1 << 10)
        replacement = decoded(struct.pack("<I", word), pc)
        altered = {**code, component: {**code[component], **replacement}}
        try:
            proof(altered)
        except (ValueError, AssertionError) as error:
            rejected[label] = {"pc": hex(pc), "diagnostic": str(error)}
        else:
            raise ValueError("accepted instruction mutation " + label)
    return rejected


def check(elf, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unqualified executable")
    layout = json.loads(LAYOUT.read_bytes())
    with tempfile.TemporaryDirectory() as tmp:
        data = integration.bind_code(elf, Path(tmp), digest, layout)
        code = {
            k: decoded(
                integration.native.elf._linked_data(
                    data, int(v["pc"], 16), v["bytes"], 5
                ),
                int(v["pc"], 16),
            )
            for k, v in layout.items()
        }
    receipt = json.loads((HERE / "response-frame-evidence.json").read_bytes())
    require(
        any(v["elf_sha256"] == digest for v in receipt["images"].values()),
        "missing response-frame certificate",
    )
    for path, expected in receipt["source_inputs_sha256"].items():
        require(
            hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == expected,
            "changed frame proof input " + path,
        )
    for name, row in receipt["common_machine_replay"]["symbols"].items():
        raw = integration.native.elf._linked_data(
            data, int(row["pc"], 16), row["bytes"], 5
        )
        require(
            hashlib.sha256(raw).hexdigest() == row["sha256"],
            "different frame callee " + name,
        )
    return {
        "image": digest,
        "machine": proof(code),
        "controls": controls(code),
        "vectors": vectors(elf, digest, layout, clang, lld, qemu),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", nargs="+", type=Path)
    for name, default in (
        ("clang", "clang"),
        ("lld", "ld.lld"),
        ("qemu", "qemu-aarch64"),
    ):
        parser.add_argument("--" + name, default=default)
    args = parser.parse_args()
    import shutil
    import capstone
    import cryptography

    files = [
        "accepted_socket_machine.py",
        "accepted_socket_vectors.py",
        "check_accepted_socket.py",
        "accepted_socket_fixture.S",
        "accepted-socket-layout.json",
        "response-frame-evidence.json",
        "kv_lifetime_machine.py",
        "embedding_vectors.py",
    ]
    inputs = [HERE / f for f in files] + [
        ROOT / "experiments/static-sha256/check_primitive_vectors.py",
        ROOT / "tee/nitro/src/bin/service.rs",
        ROOT / "tee/nitro/src/protocol.rs",
        ROOT / "tee/boundary/src/effects.rs",
        ROOT / "tee/boundary/src/stream.rs",
        ROOT / "proof/machine/lifecycle/receipt.json",
    ]
    images = [check(p, args.clang, args.lld, args.qemu) for p in args.elf]
    print(
        json.dumps(
            {
                "images": images,
                "source_inputs_sha256": {
                    str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                    for p in inputs
                },
                "tools_sha256": {
                    name: hashlib.sha256(
                        Path(shutil.which(getattr(args, name))).read_bytes()
                    ).hexdigest()
                    for name in ("clang", "lld", "qemu")
                },
                "capstone": capstone.__version__,
                "cryptography": cryptography.__version__,
            },
            indent=2,
        )
    )
