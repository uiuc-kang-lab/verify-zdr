#!/usr/bin/env python3
"""Observe exact templates and input slices at the native format/UTF-8/encode call sites."""

import argparse
import hashlib
import json
import socket
import struct
import subprocess
import tempfile
import time
from pathlib import Path
from check_decoder import HERE, IMAGES
from check_chat_format import source_fragments
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require
from norm_call_vectors import memory, stop_at

BASE = 0x41000000
TEMPLATE = BASE + 0x22000
RESULT = BASE + 0x212000
UTF = 0xB3C408
FMT = 0xB3C980
ENC = 0xB3C460


def fixtures():
    for s, u, cap, limit in [
        (None, b"", 69, 0),
        (b"", b"", 99, 0),
        (b"role", b"hello", 108, 9),
        ("系統".encode(), "привет 👋".encode(), 256, 80),
        (None, b"<|im_start|>system\n\0<|im_end|>", 200, 64),
        (b"a" * 16, b"b" * 17, 132, 33),
        (b"c" * 17, b"d" * 32, 150, 49),
        (b"A" * 32, b"B" * 33, 164, 65),
        (b"x" * 64, b"y" * 65, 228, 129),
        (None, b"y" * 16384, 32768, 16384),
        (None, b"y" * 16385, 32768, 16384),
        (b"a" * 8192, b"b" * 8192, 32768, 16384),
        (b"a" * 8193, b"b" * 8192, 32768, 16384),
        (None, b"", 0, 16384),
        (None, b"x", 69, 16384),
        (b"", b"", 98, 16384),
        (b"x" * 128, b"y" * 128, 127, 16384),
        (None, b"x" * 33, 50, 16384),
    ]:
        yield s, u, cap, limit


def observe(args, directory, case):
    system, user, cap, limit = case
    sys = system or b""
    header, send, userhead, tail = source_fragments()
    formed = (
        (header + sys + send if system is not None else b"") + userhead + user + tail
    )
    payload = (
        struct.pack("<5Q", int(system is not None), len(sys), len(user), cap, limit)
        + sys
        + user
    )
    endpoint = directory / "chat.sock"
    endpoint.unlink(missing_ok=True)
    with subprocess.Popen(
        [*args[:-1], "-g", str(endpoint), args[-1]],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ) as p:
        try:
            with socket.socket(socket.AF_UNIX) as c:
                c.settimeout(30)
                for _ in range(400):
                    try:
                        c.connect(str(endpoint))
                        break
                    except (FileNotFoundError, ConnectionRefusedError):
                        time.sleep(0.01)
                else:
                    raise TimeoutError("QEMU debugger unavailable")
                # The loader can now read all input. The larger payloads would
                # otherwise fill the pipe before the stopped guest starts.
                import threading

                def send_input():
                    p.stdin.write(payload)
                    p.stdin.close()

                sender = threading.Thread(target=send_input)
                sender.start()
                r = stop_at(c, 0xB0B57C)
                sender.join(timeout=10)
                require(not sender.is_alive(), "input delivery")
                return_pc = r[30]
                require(
                    r[1:5]
                    == (
                        (BASE + 0x300000) if system is not None else 0,
                        len(sys),
                        BASE + 0x308000,
                        len(user),
                    ),
                    "normal chat UTF-8 inputs",
                )
                if len(sys) + len(user) > limit:
                    stop_at(c, return_pc)
                    rec = memory(c, RESULT, 24)
                    require(rec[0] == 0 and rec[16] == 255, "input limit result")
                    expected = bytes(cap)
                    label = "input_limit"
                else:
                    r = stop_at(c, FMT)
                    require(
                        r[:6]
                        == (
                            (BASE + 0x300000) if system is not None else 0,
                            len(sys),
                            BASE + 0x308000,
                            len(user),
                            TEMPLATE,
                            cap,
                        ),
                        "formatter ABI",
                    )
                    result = r[8]
                    stop_at(c, 0xB0B6EC)
                    rec = memory(c, result, 16)
                    written = (
                        bytes(cap) if len(formed) > cap else formed.ljust(cap, b"\x00")
                    )
                    require(
                        memory(c, TEMPLATE - 1, cap + 2) == b"\xa5" + written + b"\xa5",
                        "format return bytes or canary",
                    )
                    if len(formed) > cap:
                        require(rec[:2] == b"\x01\x02", "formatter capacity result")
                        expected = bytes(cap)
                        label = "format_capacity"
                        stop_at(c, return_pc)
                        rec = memory(c, RESULT, 24)
                        require(
                            rec[:2] == b"\x02\x02" and rec[16] == 255,
                            "chat capacity error",
                        )
                    else:
                        require(
                            rec[0] == 0
                            and int.from_bytes(rec[8:16], "little") == len(formed),
                            "formatter output count",
                        )
                        r = stop_at(c, UTF)
                        require(r[:2] == (TEMPLATE, len(formed)), "UTF-8 input slice")
                        r = stop_at(c, ENC)
                        require(
                            r[:8]
                            == (
                                TEMPLATE,
                                len(formed),
                                BASE + 0x30000,
                                2048,
                                BASE + 0x40000,
                                131072,
                                BASE + 0xE0000,
                                131072,
                            ),
                            "encoder input slice and buffers",
                        )
                        expected = formed.ljust(cap, b"\x00")
                        label = "encode"
                data = memory(c, TEMPLATE - 1, cap + 2)
                if data != b"\xa5" + expected + b"\xa5":
                    want = b"\xa5" + expected + b"\xa5"
                    pos = next(i for i, (a, b) in enumerate(zip(want, data)) if a != b)
                    raise ValueError(
                        f"template offset {pos - 1} at system={len(sys)} user={len(user)} cap={cap} phase={label}: {data[pos]} != {want[pos]}"
                    )
                return label
        finally:
            p.kill()
            p.wait()


def run(elf, clang, lld, qemu):
    h = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(h in IMAGES, "unknown service image")
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        entries = json.loads((HERE / "chat-input-layout.json").read_text())
        runner = build_linked_runner(
            elf, d, clang, lld, entries, (HERE / "chat_input_fixture.S").read_text(), h
        )
        profiles = {}
        for cpu in ("max", "cortex-a53"):
            counts = {}
            for c in fixtures():
                name = observe([qemu, "-cpu", cpu, str(runner)], d, c)
                counts[name] = counts.get(name, 0) + 1
            profiles[cpu] = counts
    return dict(elf_sha256=h, profiles=profiles)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for k, v in [("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")]:
        p.add_argument("--" + k, default=v)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
