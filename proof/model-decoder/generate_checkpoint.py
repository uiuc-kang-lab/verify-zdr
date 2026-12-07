#!/usr/bin/env python3
"""Compare calls to the selected linked generation function with a weights-only oracle."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

import numpy as np
from check_decoder import HERE, IMAGES
from decoder_step_reference import decode
from embedding_vectors import MODEL_RECORD, build_linked_runner

VOCAB = 151936
SEED = 0x77777777


def oracle(model):
    # Append the actual finite first maximum to the token iterable consumed by
    # the reference. No guest output enters the reference recurrence.
    tokens = [17]
    decoder = decode(model, tokens)
    trace = []
    for _ in range(3):
        _, logits = next(decoder)
        scores = np.frombuffer(logits, dtype="<f4")
        if not np.isfinite(scores).all():
            raise ValueError("nonfinite checkpoint")
        chosen = int(np.argmax(scores))
        trace.append(
            {
                "input": tokens[-1],
                "selected": chosen,
                "logits_sha256": hashlib.sha256(logits).hexdigest(),
            }
        )
        if chosen in (151643, 151645):
            raise ValueError("fixture cannot exercise three continuation steps")
        tokens.append(chosen)
    return trace


def cases(trace):
    a, b, c = [x["selected"] for x in trace]
    # label, prompt, output extent, logits extent, budget, poll fd,
    # outcome (Ok reason 0..3 or native Err tag 5..9), generated tokens.
    return [
        ("two_predictions", [17], 4, VOCAB, 2, -1, 1, [a, b]),
        ("output_and_context_tie", [17], 4, VOCAB, 3, -1, 1, [a, b, c]),
        ("context_limit", [17, a], 4, VOCAB, 4, -1, 2, [b, c]),
        ("zero_budget_at_full_context", [17, a, b, c], 4, VOCAB, 0, -1, 1, []),
        ("full_context", [17, a, b, c], 4, VOCAB, 2, -1, 2, []),
        ("cancel_before_zero_budget", [17], 4, VOCAB, 0, 9000, 3, []),
        ("empty_prompt", [], 4, VOCAB, 1, -1, 5, []),
        ("overlong_before_bad_token", [VOCAB, 2, 3, 4, 5], 4, VOCAB, 2, -1, 6, []),
        ("bad_prompt_token", [3, VOCAB], 4, VOCAB, 1, -1, 7, []),
        ("small_output", [17], 1, VOCAB, 2, -1, 8, []),
        ("short_logits", [17], 3, VOCAB - 1, 1, -1, 9, []),
    ]


def check(raw, rows):
    if len(raw) != 96 * len(rows):
        raise ValueError("unexpected native response length")
    for i, (label, _, extent, _, _, _, tag, tokens) in enumerate(rows):
        record = raw[96 * i : 96 * (i + 1)]
        if tag <= 3:
            result = struct.pack("<QB", len(tokens), tag) + bytes([0xA5]) * 7
        else:
            result = bytes([tag]) + bytes([0xA5]) * 7 + b"\xff" + bytes([0xA5]) * 7
        output = [*tokens, *([0] * (extent - len(tokens))), *([SEED] * (4 - extent))]
        expected = result + struct.pack(
            "<4I3Q3I5IQ", *output, 0, 0, 0, 0, 0, 0, *([SEED] * 5), 0
        )
        if expected != record:
            raise ValueError(
                f"{label}: byte {next(k for k in range(96) if expected[k] != record[k])} differs"
            )


def run(weights, elfs, clang, lld, qemu):
    model_record = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    with weights.open("rb") as model:
        if (
            weights.stat().st_size != model_record["bytes"]
            or hashlib.file_digest(model, "sha256").hexdigest()
            != model_record["sha256"]
        ):
            raise ValueError("unknown checkpoint")
        events = oracle(model)
        rows = cases(events)
        args = bytearray(struct.pack("<2Q", model.fileno(), len(rows)))
        for _, prompt, extent, logits, budget, fd, _, _ in rows:
            args.extend(
                struct.pack(
                    "<4Qq5I4x",
                    len(prompt),
                    extent,
                    logits,
                    budget,
                    fd,
                    *prompt,
                    *([0] * (5 - len(prompt))),
                )
            )
        entries = json.loads((HERE / "first-max-layout.json").read_text())
        entries["decoder"] = json.loads((HERE / "layout.json").read_text())["decoder"]
        images = {}
        for elf in elfs:
            digest = hashlib.sha256(elf.read_bytes()).hexdigest()
            if digest not in IMAGES or digest in images:
                raise ValueError("unknown or repeated executable")
            profiles = {}
            with tempfile.TemporaryDirectory() as tmp:
                runner = build_linked_runner(
                    elf,
                    Path(tmp),
                    clang,
                    lld,
                    entries,
                    (HERE / "generate_checkpoint.S").read_text(),
                    digest,
                )
                for cpu in ("max", "cortex-a53"):
                    result = subprocess.run(
                        [qemu, "-cpu", cpu, runner],
                        input=bytes(args),
                        pass_fds=(model.fileno(),),
                        capture_output=True,
                        check=True,
                        timeout=900,
                    )
                    check(result.stdout, rows)
                    profiles[cpu] = hashlib.sha256(result.stdout).hexdigest()
            images[digest] = profiles
    return {
        "model": model_record,
        "reference": events,
        "cases": [row[0] for row in rows],
        "images": images,
        "decoder_context_capacity": 4,
        "checks_each_call": {
            "raw_activation_words": 17408,
            "raw_cache_words": 229376,
            "logits_extent_checked": True,
            "result_and_output_bytes": True,
            "outside_logit_and_output_canaries": True,
        },
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("weights", type=Path)
    p.add_argument("elf", type=Path, nargs="+")
    for name, value in [
        ("clang", "clang"),
        ("lld", "ld.lld"),
        ("qemu", "qemu-aarch64"),
    ]:
        p.add_argument("--" + name, default=value)
    a = p.parse_args()
    print(json.dumps(run(a.weights, a.elf, a.clang, a.lld, a.qemu), indent=2))
