#!/usr/bin/env python3
"""Compare every head's linked scores, weights and attention outputs with independent FP32 arithmetic."""

import argparse
import hashlib
import json
import struct
import tempfile
from functools import partial
from pathlib import Path

import numpy as np
from check_decoder import HERE, IMAGES, integration
from check_heads import source_table
from embedding_vectors import MODEL_RECORD, build_linked_runner
from head_vectors import expected
from kv_vectors import write
from norm_call_vectors import OBJ, case, memory, stop_at

CASES = ((0, 0), (17, 8), (151935, 2047))
HEADS = 16
WIDTH = 128


def exp_reference(x):
    f = np.float32
    if not np.isfinite(x):
        raise ValueError("fixture expects finite scores")
    if x < f(-103.97208404541016):
        return f(0)
    if x > f(88.72283935546875):
        return f(np.inf)
    n = min(
        128, max(-150, int(f(f(x * f(1.4426950408889634)) + f(-0.5 if np.signbit(x) else 0.5))))
    )
    r = f(f(x - f(f(n) * f(0.693145751953125))) - f(f(n) * f(0.000001428606765330187)))
    y = f(0)
    for c in (0.0001984127, 0.0013888889, 0.008333334, 0.041666668, 0.16666667, 0.5, 1, 1):
        y = f(f(y * r) + f(c))
    if n > 127:
        return f(f(y * f(2.0**127)) * f(2))
    if n < -126:
        return f(f(y * f(2.0 ** (n + 126))) * f(2.0**-126))
    return f(y * f(2.0**n))


def references(model, table, token, pos):
    heads, last_v = expected(model, table, token, pos)
    query = np.frombuffer(b"".join(v[2] for v in heads[:16]), dtype="<f4").reshape(16, 128)
    # Earlier layer-zero records include four distinct test histories and sparse
    # zero records. Their untouched layers and padding need no resident pages.
    history = {}
    for t in sorted({0, 1, pos // 2, pos - 1}):
        if not 0 <= t < pos:
            continue
        i = np.arange(1024, dtype=np.int32)
        k = ((i * 17 + t * 7) % 31 - 15).astype("<f4") / np.float32(16)
        v = ((i * 11 + t * 3) % 23 - 11).astype("<f4") / np.float32(8)
        history[t] = (k.tobytes(), v.tobytes())
    current = (b"".join(v[2] for v in heads[16:]), last_v)
    records = {**history, pos: current}
    scores = np.zeros((16, pos + 1), dtype="<f4")
    groups = np.arange(16) // 2
    for t, (kb, _) in records.items():
        k = np.frombuffer(kb, dtype="<f4").reshape(8, 128)[groups]
        dot = np.zeros(16, dtype="<f4")
        for i in range(128):
            dot = np.add(dot, np.multiply(query[:, i], k[:, i]))
        scores[:, t] = np.divide(dot, np.sqrt(np.float32(128)))
    probabilities = np.empty_like(scores)
    attention = np.zeros((16, 128), dtype="<f4")
    for h in range(16):
        m = np.max(scores[h])
        # Many of the seeded previous positions are zero; memoize repeated
        # exponential inputs, while summing ALL positions in native order.
        unique, inverse = np.unique(np.subtract(scores[h], m), return_inverse=True)
        terms = np.array([exp_reference(x) for x in unique], dtype="<f4")[inverse]
        total = np.float32(0)
        for x in terms:
            total = np.add(total, x)
        probabilities[h] = np.divide(terms, total)
    zero = np.zeros((8, 128), dtype="<f4")
    for t in range(pos + 1):
        v = np.frombuffer(records[t][1], dtype="<f4").reshape(8, 128) if t in records else zero
        attention = np.add(attention, np.multiply(probabilities[:, t, None], v[groups]))
    if not np.isfinite(attention).all():
        raise ValueError("nonfinite checkpoint fixture")
    return history, current, query, scores, probabilities, attention


def observe(conn, model, token, pos, *, ref):
    history, current, query, scores, probabilities, attention = ref
    start = stop_at(conn, 0xB3DCFC)
    if start[0] != OBJ:
        raise ValueError("invalid decoder")
    if pos:
        for off, num in (
            (32, pos + 1),
            (40, pos),
            (64, 0x50000000),
            (72, (pos + 1) * 57344),
            (80, pos * 57344),
            (96, pos + 1),
        ):
            write(conn, OBJ + off, struct.pack("<Q", num))
        for t, (k, v) in history.items():
            write(conn, 0x50000000 + t * 229376, k + v)
    reg = stop_at(conn, 0xB3ADE0)
    cache = struct.unpack("<Q", memory(conn, OBJ + 64, 8))[0]
    if (
        reg[:8] != (OBJ + 24, 0, pos, OBJ + 8296, 2048, OBJ + 61544, 2048, OBJ + 24680)
        or memory(conn, cache + pos * 229376, 8192) != b"".join(current)
        or memory(conn, reg[3], 8192) != query.tobytes()
    ):
        raise ValueError("incorrect precursor state")
    for h in range(16):
        at = stop_at(conn, 0xB3B07C)
        if at[30] != h + 1 or memory(conn, reg[5], 4 * (pos + 1)) != scores[h].tobytes():
            raise ValueError(f"token {token} pos {pos} head {h} raw scores")
        stop_at(conn, 0xB3B250)
        if memory(conn, reg[5], 4 * (pos + 1)) != probabilities[h].tobytes():
            raise ValueError(f"token {token} pos {pos} head {h} softmax")
        stop_at(conn, 0xB3B4E0)
        if memory(conn, reg[7] + 512 * h, 512) != attention[h].tobytes():
            raise ValueError(f"token {token} pos {pos} head {h} weighted value")
    ret = stop_at(conn, reg[30])
    if (
        ret[0] != 255
        or ret[31] != reg[31]
        or ret[19:31] != reg[19:31]
        or memory(conn, reg[7], 8192) != attention.tobytes()
    ):
        raise ValueError("complete original attention return")


def run(elf, weights, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service ELF")
    layout = {}
    for name in (
        "embedding-layout.json",
        "norm-call-layout.json",
        "norm-sqrt-layout.json",
        "matvec-layout.json",
        "attention-layout.json",
    ):
        layout.update(json.loads((HERE / name).read_text()))
    layout["decoder"] = json.loads((HERE / "layout.json").read_text())["decoder"]
    layout["memcpy"] = json.loads(integration.LAYOUT.read_text())["memcpy"]
    model = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    table = source_table()
    hashes = {}
    with tempfile.TemporaryDirectory() as tmp, weights.open("rb") as f:
        if (
            weights.stat().st_size != model["bytes"]
            or hashlib.file_digest(f, "sha256").hexdigest() != model["sha256"]
        ):
            raise ValueError("wrong checkpoint")
        runner = build_linked_runner(
            elf,
            Path(tmp),
            clang,
            lld,
            layout,
            ".set kv_cache_fixture,1\n" + (HERE / "embedding_fixture.S").read_text(),
            digest,
        )
        for token, pos in CASES:
            r = references(f, table, token, pos)
            for cpu in ("max", "cortex-a53"):
                case([qemu, "-cpu", cpu, runner], f, token, Path(tmp), pos, partial(observe, ref=r))
            hashes[f"{token}/{pos}"] = [hashlib.sha256(x.tobytes()).hexdigest() for x in r[-3:]]
    return {
        "elf_sha256": digest,
        "packed_weights_sha256": model["sha256"],
        "cpus": ["max", "cortex-a53"],
        "token_position": CASES,
        "scores": 2 * 16 * sum(p + 1 for _, p in CASES),
        "probabilities": 2 * 16 * sum(p + 1 for _, p in CASES),
        "attention_words": 2 * len(CASES) * 2048,
        "score_weight_output_sha256": hashes,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("weights", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.weights, a.clang, a.lld, a.qemu), indent=2))
