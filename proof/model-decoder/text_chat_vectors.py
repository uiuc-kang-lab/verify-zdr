#!/usr/bin/env python3
"""Execute the native chat caller and bounded multi-token decoder on both services."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT
from embedding_breakpoint import command
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require
from norm_call_vectors import case, memory, stop_at
from text_machine import CHAT, DECODE, GEN, layouts
from text_token_vectors import text_oracle, vocabulary

BASE = 0x41000000
OUT = BASE + 0x30000
RES = BASE + 0x32000
TOKENS = BASE + 0x25000
CANARY = b"\xa5"


def examples():
    b = struct.unpack("<256I", (ROOT / "models/tokenizer/byte_tokens.bin").read_bytes())
    # name, caller output length, byte policy, generation outcome, IDs (or error)
    return [
        ("true_empty_budget", 24, 11, "normal", []),
        ("true_cancellation", 24, 16, "cancel", []),
        ("true_input_limit", 24, 9, "input", []),
        ("true_prompt_limit", 24, 9, "prompt", []),
        ("ordinary_text_and_eos", 32, 30, 0, [9707, 0, 151645]),
        ("policy_too_short", 32, 4, 1, [9707]),
        ("exact_physical_capacity", 5, 32, 1, [9707]),
        ("exact_policy_capacity", 32, 5, 1, [9707]),
        ("empty_physical_output", 0, 32, 2, [9707]),
        ("skip_special_at_zero_limit", 12, 0, 0, [151643, 151645]),
        ("last_token_unknown", 24, 24, 1, [9707, 151935]),
        ("spanning_utf8", 32, 4, 2, [b[x] for x in [0xF0, 0x9F, 0x99, 0x82]]),
        ("unfinished_sequence", 24, 3, 1, [b[0xE2], b[0x82]]),
        ("unfinished_short", 24, 2, 2, [b[0xF0]]),
        ("bad_prefix_then_ascii", 24, 12, 1, [b[0xE0], b[0x80], b[65]]),
        ("surrogate_exhausts_before_invalid_id", 24, 3, 1, [b[0xED], b[0xA0], 151935]),
        ("surrogate_fits_before_invalid_id", 24, 6, 1, [b[0xED], b[0xA0], 151935]),
        ("supplied_generation_error", 16, 8, "error", [10]),
    ]


def put(conn, address, data):
    if data:
        require(
            command(conn, f"M{address:x},{len(data):x}:{data.hex()}") == "OK",
            "guest memory write",
        )


def simulated_ret(conn, lr):
    # Change only the next PC at the callee entry. All candidate text bytes and
    # the normal caller, complete tokenizer, zero fills and reset remain live.
    bank = bytearray.fromhex(command(conn, "g"))
    bank[32 * 8 : 33 * 8] = struct.pack("<Q", lr)
    require(
        command(conn, "G" + bank.hex()) == "OK",
        "fixture could not return from generation",
    )


def observe(conn, _, _seq, params):
    row, table = params
    name, n, limit, tag, ids = row
    entry = stop_at(conn, CHAT)
    real = isinstance(tag, str) and tag != "error"
    expected = bytearray(CANARY * 24)
    result = b""
    if real and tag in ("input", "prompt"):
        expected[0] = 0 if tag == "input" else 1
        expected[16] = 255
    else:
        call = stop_at(conn, GEN)
        require(
            call[0] == BASE
            and call[1] == BASE + 0x23000
            and 0 < call[2] <= 64
            and call[3:7] == (TOKENS, 64, BASE + 0x40000, 151936),
            "real generator ABI",
        )
        if not real:
            if tag == "error":
                record = bytes([ids[0]]) + bytes(7) + bytes([255])
            else:
                record = struct.pack("<QB", len(ids), tag)
                put(conn, TOKENS, struct.pack(f"<{len(ids)}I", *ids))
            put(conn, call[8], record)
            simulated_ret(conn, call[30])
        if tag == "cancel":
            expected[:17] = struct.pack("<QQB", 0, 0, 3)
        elif tag == "error":
            expected[0:2] = bytes([3, ids[0]])
            expected[16] = 255
        else:
            tag = 1 if tag == "normal" else tag
            decode = stop_at(conn, DECODE)
            require(
                decode[:5] == (TOKENS, len(ids), OUT, min(n, limit), 1),
                "decode slice or skip_special",
            )
            require(
                memory(conn, TOKENS, 4 * len(ids))
                == struct.pack(f"<{len(ids)}I", *ids),
                "changed accepted token prefix",
            )
            err, result = text_oracle(ids, min(n, limit), table)
            if err:
                expected[:2] = bytes([2, err])
                expected[16] = 255
            else:
                expected[:17] = struct.pack("<QQB", len(result), len(ids), tag)
    end = stop_at(conn, entry[30])
    require(end[19:32] == entry[19:32], "text caller restoration")
    require(memory(conn, RES, 24) == expected, "result count/tag/padding for " + name)
    require(
        memory(conn, OUT - 1, n + 2)
        == b"\xac" + result + bytes(n - len(result)) + b"\xac",
        "retained response/zero tail/canaries for " + name,
    )
    require(memory(conn, TOKENS, 256) == bytes(256), "generated scratch not cleared")


def run(elf, clang, lld, qemu):
    h = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(h in IMAGES, "unknown ELF")
    table = vocabulary()
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile() as request:
        d = Path(tmp)
        runner = build_linked_runner(
            elf, d, clang, lld, layouts(), (HERE / "text_chat_fixture.S").read_text(), h
        )
        for cpu in ("max", "cortex-a53"):
            for row in examples():
                _, n, limit, tag, _ = row
                request.seek(0)
                request.write(
                    struct.pack(
                        "<3Qq2Q",
                        n,
                        limit,
                        0 if tag == "normal" else 32,
                        9000 if tag == "cancel" else -1,
                        0 if tag == "prompt" else 64,
                        0 if tag == "input" else 64,
                    )
                )
                request.flush()
                request.seek(0)
                case(
                    [qemu, "-cpu", cpu, runner],
                    request,
                    0,
                    d,
                    test_length=(row, table),
                    observer=observe,
                )
    return {
        "elf_sha256": h,
        "cpus": ["max", "cortex-a53"],
        "normal_returns": 2 * len(examples()),
        "supplied_generate_returns_per_cpu": len(examples()) - 4,
        "cases": [r[0] for r in examples()],
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for k, v in [("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")]:
        p.add_argument("--" + k, default=v)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
