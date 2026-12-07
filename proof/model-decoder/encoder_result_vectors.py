#!/usr/bin/env python3
"""Run the original public chat path through token publication against the locked Qwen tokenizer."""

import argparse
import hashlib
import json
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
import time
from check_decoder import HERE, ROOT, IMAGES
from check_chat_format import source_fragments
from chat_input_vectors import BASE
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require
from norm_call_vectors import memory, stop_at
from text_chat_vectors import put
from text_handoff import END_ERROR
from text_machine import CHAT, GEN


def format_input(system, user):
    head, end, user_head, tail = source_fragments()
    return (
        ((head + system.encode() + end) if system is not None else b"")
        + user_head
        + user.encode()
        + tail
    )


def fixtures(oracle):
    cases = [
        ("empty", None, ""),
        ("empty_system", "", ""),
        ("user_text", None, "Hello, world!"),
        ("unicode_system", "系統", "e\u0301\u0327👩‍🚀 한글"),
        ("added_lookalikes", None, "<|im_starts|><|im_start|>𐀀"),
        ("empty_think", None, "<think></think>"),
        ("contractions", None, "'ſ it'LL\r\n  Here’S mine"),
        ("unicode_order", None, "가\u0301\u0327\t ſ𝒜٩😀"),
        ("explicit_role", "<|im_end|>", "a\0b\r\n\n"),
        ("unclosed_marker", None, "<|endoftext"),
    ]
    for size in (2047, 2048, 2049):
        n = (
            size
            - len(
                oracle.encode(
                    format_input(None, "7").decode(), add_special_tokens=False
                ).ids
            )
            + 1
        )
        user = "7" * n
        require(
            len(
                oracle.encode(
                    format_input(None, user).decode(), add_special_tokens=False
                ).ids
            )
            == size,
            "expected token boundary",
        )
        cases.append((f"tokens_{size}", None, user))
    cases.append(("max_request", None, "7" * 16384))
    return cases


def execute(args, d, row, oracle):
    label, system, user = row
    sb = (system or "").encode()
    ub = user.encode()
    prompt = format_input(system, user)
    ids = oracle.encode(prompt.decode(), add_special_tokens=False).ids
    stdin = d / "request.bin"
    stdin.write_bytes(
        struct.pack("<5Q", int(system is not None), len(sb), len(ub), 32768, 16384)
        + sb
        + ub
    )
    path = d / "encoder.sock"
    path.unlink(missing_ok=True)
    with (
        stdin.open("rb") as data,
        subprocess.Popen(
            [*args[:-1], "-g", str(path), args[-1]],
            stdin=data,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.PIPE,
        ) as proc,
    ):
        try:
            with socket.socket(socket.AF_UNIX) as c:
                c.settimeout(60)
                for _ in range(500):
                    try:
                        c.connect(str(path))
                        break
                    except (FileNotFoundError, ConnectionRefusedError):
                        time.sleep(0.01)
                else:
                    raise TimeoutError("QEMU debugger did not start")
                stop_at(c, CHAT)
                buffers = (
                    (BASE + 0x30000, 8192),
                    (BASE + 0x40000, 524288),
                    (BASE + 0xE0000, 131072),
                )
                for p, n in buffers:
                    for off in (-1, 0, n // 2, n - 1, n):
                        put(c, p + off, b"\xa5")
                enc = stop_at(c, 0xB3C460)
                require(
                    enc[1] == len(prompt) and memory(c, enc[0], enc[1]) == prompt,
                    "different native chat template at " + label,
                )
                require(
                    enc[2:8]
                    == (
                        buffers[0][0],
                        2048,
                        buffers[1][0],
                        131072,
                        buffers[2][0],
                        131072,
                    ),
                    "service buffer descriptor",
                )
                done = stop_at(c, 0xB0B830)
                require(
                    done[19:30] == enc[19:30] and done[31] == enc[31],
                    "encoder ABI restore",
                )
                result = memory(c, enc[8], 16)
                fits = len(ids) <= 2048
                if fits:
                    require(
                        result[0] == 0
                        and struct.unpack_from("<Q", result, 8)[0] == len(ids),
                        "incorrect native token count",
                    )
                    expected = struct.pack(f"<{len(ids)}I", *ids).ljust(8192, b"\x00")
                else:
                    require(result[:2] == b"\x01\x02", "missing public OutputTooSmall")
                    expected = bytes(8192)
                require(
                    memory(c, buffers[0][0], 8192) == expected,
                    "native tokens or cleared suffix differ at " + label,
                )
                for p, n in buffers:
                    require(
                        memory(c, p - 1, 1) == memory(c, p + n, 1) == b"\xa5",
                        "outer canary changed",
                    )
                for p, n in buffers[1:]:
                    require(
                        all(
                            memory(c, p + offset, 1) == b"\x00"
                            for offset in (0, n // 2, n - 1)
                        ),
                        "dirty scratch sentinel",
                    )
                if fits:
                    dispatch = stop_at(c, GEN)
                    require(
                        dispatch[1:3] == (buffers[0][0], len(ids)),
                        "generation saw different tokens",
                    )
                else:
                    stop_at(c, END_ERROR)
                    err = memory(c, BASE + 0x212000, 17)
                    require(
                        err[:2] == bytes([2, 2]) and err[16] == 255,
                        "outer tokenizer error translation",
                    )
                return {
                    "outcome": "generation_call" if fits else "encoding_error",
                    "reference_tokens": len(ids),
                    "native_output_sha256": hashlib.sha256(expected).hexdigest(),
                }
        finally:
            proc.kill()
            proc.wait()


def run(elf, tokenizer_json, clang, lld, qemu):
    import tokenizers

    image = hashlib.sha256(elf.read_bytes()).hexdigest()
    manifest = json.loads((ROOT / "models/tokenizer/manifest.json").read_bytes())
    require(
        image in IMAGES
        and tokenizers.__version__ == manifest["tokenizers_version"]
        and hashlib.sha256(tokenizer_json.read_bytes()).hexdigest()
        == manifest["source_sha256"],
        "different Qwen oracle or ELF",
    )
    oracle = tokenizers.Tokenizer.from_file(str(tokenizer_json))
    rows = fixtures(oracle)
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        meta = json.loads((HERE / "chat-input-layout.json").read_bytes())
        binary = build_linked_runner(
            elf, d, clang, lld, meta, (HERE / "chat_input_fixture.S").read_text(), image
        )
        profiles = {}
        for cpu in ("max", "cortex-a53"):
            profiles[cpu] = {
                row[0]: execute([qemu, "-cpu", cpu, str(binary)], d, row, oracle)
                for row in rows
            }
    return {
        "elf_sha256": image,
        "oracle_sha256": manifest["source_sha256"],
        "tokenizers_version": tokenizers.__version__,
        "profiles": profiles,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("tokenizer_json", type=Path)
    for k, v in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        p.add_argument("--" + k, default=v)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.tokenizer_json, a.clang, a.lld, a.qemu), indent=2))
