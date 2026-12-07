#!/usr/bin/env python3
"""Compare all 28 BF16 layer prefixes and cache transitions on a real decoder invocation."""

import argparse
import hashlib
import json
import struct
import tempfile
from functools import partial
from pathlib import Path

import numpy as np
from check_decoder import HERE, IMAGES
from check_heads import source_table
from check_norm_call import LAYER_SIZE, WEIGHTS
from embedding_vectors import MODEL_RECORD, build_linked_runner
from kv_cuts import ATTENTION, BEGIN
from layer_entry import HEADER, require
from matvec_vectors import checkpoint_matrix
from norm_call_vectors import OBJ, case, memory, reference, stop_at


def rotate(model, weights, values, table):
    model.seek(weights)
    scales = model.read(256)
    normalized = b"".join(
        reference(values[start : start + 512], scales)
        for start in range(0, len(values), 512)
    )
    x = np.frombuffer(normalized, dtype="<f4").reshape(-1, 128)
    sin, cos = table[0::2], table[1::2]
    first = np.subtract(np.multiply(x[:, :64], cos), np.multiply(x[:, 64:], sin))
    second = np.add(np.multiply(x[:, 64:], cos), np.multiply(x[:, :64], sin))
    return np.concatenate([first, second], axis=1).astype("<f4", copy=False).tobytes()


def observe(conn, model, token, _, *, table, record):
    conn.settimeout(480)
    model_ptr, cache_ptr = None, None
    digest = hashlib.sha256()
    for idx in range(28):
        e = stop_at(conn, HEADER)
        require(e[17] == idx and e[19] == OBJ and e[27] == 4200, "wrong layer entry")
        if idx == 0:
            model_ptr = struct.unpack("<Q", memory(conn, OBJ + 8, 8))[0]
            cache_ptr = struct.unpack("<Q", memory(conn, OBJ + 64, 8))[0]
        hidden = memory(conn, OBJ + 104, 4096)
        base = WEIGHTS + idx * LAYER_SIZE
        model.seek(base)
        normalized = reference(hidden, model.read(2048))
        q, k, v = [
            checkpoint_matrix(model, base + 2 * off, rows, normalized)
            for off, rows in ((1024, 2048), (2098176, 1024), (3146752, 1024))
        ]
        stop_at(conn, 0xB3E484)
        require(memory(conn, OBJ + 4200, 4096) == normalized, "wrong layer rms")
        require(memory(conn, OBJ + 8296, 16384) == q + k + v, "wrong layer QKV")
        rotated_q = rotate(model, base + 2 * 6292480, q, table)
        rotated_k = rotate(model, base + 2 * 6292608, k, table)
        pre = stop_at(conn, BEGIN)
        require(
            memory(conn, OBJ + 8296, 16384) == rotated_q + rotated_k + v,
            "wrong head normalization or rotation",
        )
        require(
            struct.unpack("<3Q", memory(conn, pre[31] + 224, 24))
            == (2, model_ptr + base + 8390656, 4194304),
            "wrong saved output matrix",
        )
        e = stop_at(conn, ATTENTION)
        require(
            e[:8]
            == (OBJ + 24, idx, 0, OBJ + 8296, 2048, OBJ + 61544, 2048, OBJ + 24680),
            "wrong attention operands",
        )
        require(
            struct.unpack("<8Q", memory(conn, OBJ + 24, 64))
            == (
                28,
                1,
                int(idx == 27),
                (idx + 1) % 28,
                2048,
                cache_ptr,
                57344,
                (idx + 1) * 2048,
            ),
            "wrong layer/cache rollover",
        )
        published = memory(conn, cache_ptr + idx * 8192, 8192)
        require(published == rotated_k + v, "wrong appended K/V words")
        digest.update(normalized + q + k + v + rotated_q + published)
    stop_at(conn, 0xB3F28C)
    record.update(
        token=token,
        layers=28,
        normalized_words=28 * 1024,
        projection_words=28 * 4096,
        rotated_query_key_words=28 * 3072,
        cache_record_words=28 * 2048,
        sha256=digest.hexdigest(),
    )


def run(elf, weights, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unknown ELF")
    expected = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    table = np.frombuffer(source_table(), dtype="<f4")[:128]
    with tempfile.TemporaryDirectory() as tmp, weights.open("rb") as model:
        d = Path(tmp)
        require(
            weights.stat().st_size == expected["bytes"]
            and hashlib.file_digest(model, "sha256").hexdigest() == expected["sha256"],
            "unknown checkpoint",
        )
        entries = json.loads((HERE / "embedding-layout.json").read_text())
        entries["decoder"] = json.loads((HERE / "layout.json").read_text())["decoder"]
        runner = build_linked_runner(
            elf,
            d,
            clang,
            lld,
            entries,
            (HERE / "embedding_fixture.S").read_text(),
            digest,
        )
        outputs = {}
        for cpu, token in (("max", 17), ("cortex-a53", 151935)):
            rec = {}
            case(
                [qemu, "-cpu", cpu, str(runner)],
                model,
                token,
                d,
                observer=partial(observe, table=table, record=rec),
            )
            outputs[cpu] = rec
    return {"elf_sha256": digest, "model": expected, "position": 0, "results": outputs}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("weights", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.weights, a.clang, a.lld, a.qemu), indent=2))
