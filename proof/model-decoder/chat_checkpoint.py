#!/usr/bin/env python3
"""Check a real question, cancellation and reuse through the selected native chat entry."""

import argparse
import hashlib
import json
import re
import struct
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT
from embedding_vectors import MODEL_RECORD, build_linked_runner


def expected():
    session = json.loads(MODEL_RECORD.read_bytes())
    launched = json.loads(
        (ROOT / "validation/linux-aarch64/clean-launch.json").read_bytes()
    )
    (case,) = [c for c in launched["cases"] if c["user"] == session["prompt"]]
    count = re.fullmatch(r"(\d+) tokens; OutputLimit; .+", case["process_summary"])
    if (
        not case["exact"]
        or count is None
        or case["output"] != session["completed_response"]
    ):
        raise ValueError("standalone and encrypted-session references disagree")
    if int(count[1]) != session["token_limit"]:
        raise ValueError("saved reference did not reach its token limit")
    return session, [
        (case["output"].encode(), int(count[1]), 1),
        (b"", 0, 3),
        (b"", 0, 1),
    ]


def run(elf, weights, cpu, clang, lld, qemu):
    session, cases = expected()
    h = hashlib.sha256(elf.read_bytes()).hexdigest()
    if h not in IMAGES:
        raise ValueError("unknown service ELF")
    layout = json.loads((HERE / "layout.json").read_bytes())
    calls = {
        "decoder": layout["decoder"],
        "chat_bounded": json.loads((HERE / "kv-lifetime-layout.json").read_bytes())[
            "chat_bounded"
        ],
    }
    src = (HERE / "chat_checkpoint.S").read_text()
    if f".ascii {json.dumps(session['prompt'])}" not in src:
        raise ValueError("guest prompt differs from the independent reference")
    with weights.open("rb") as model, tempfile.TemporaryDirectory() as tmp:
        record = session["packed_weights"]
        if (
            weights.stat().st_size != record["bytes"]
            or hashlib.file_digest(model, "sha256").hexdigest() != record["sha256"]
        ):
            raise ValueError(
                "model identity differs from the encrypted-session reference"
            )
        runner = build_linked_runner(elf, Path(tmp), clang, lld, calls, src, h)
        result = subprocess.run(
            [qemu, "-cpu", cpu, runner],
            pass_fds=(model.fileno(),),
            input=struct.pack("<Q", model.fileno()),
            capture_output=True,
            check=True,
            timeout=3600,
        )
    raw = result.stdout
    stride = 24 + 34 + 4 + 24
    if len(raw) != len(cases) * stride:
        raise ValueError(
            f"expected three complete native returns; observed {len(raw)} bytes"
        )
    observed = []
    for i, (body, tokens, reason) in enumerate(cases):
        part = raw[stride * i : stride * (i + 1)]
        want = (
            struct.pack("<QQB", len(body), tokens, reason)
            + b"\xa5" * 7
            + b"\xac"
            + body.ljust(32, b"\0")
            + b"\xac"
            + bytes(28)
        )
        if part != want:
            j = next(
                j for j, (v, w) in enumerate(zip(part, want, strict=True)) if v != w
            )
            raise ValueError(
                f"chat return {i}, byte {j}: expected {want.hex()}, observed {part.hex()}"
            )
        observed.append(
            {
                "response": part[25 : 25 + len(body)].decode(),
                "token_count": tokens,
                "stop_byte": reason,
            }
        )
    return {
        "elf_sha256": h,
        "cpu": cpu,
        "weights": session["packed_weights"],
        "prompt": session["prompt"],
        "context_capacity": 64,
        "actual_original_chat_calls": observed,
        "all_work_slices_zero": True,
        "raw_cache_words_per_call": 3670016,
        "activation_words_per_call": 17408,
        "full_return_records_and_guards": True,
        "stdout_sha256": hashlib.sha256(raw).hexdigest(),
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("weights", type=Path)
    p.add_argument("--cpu", choices=("max", "cortex-a53"), default="max")
    for name, executable in (
        ("clang", "clang"),
        ("lld", "ld.lld"),
        ("qemu", "qemu-aarch64"),
    ):
        p.add_argument("--" + name, default=executable)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.weights, a.cpu, a.clang, a.lld, a.qemu), indent=2))
