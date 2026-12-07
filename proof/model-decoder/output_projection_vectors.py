#!/usr/bin/env python3
"""Run the linked output projection, residual and FFN normalization against checkpoint arithmetic."""

import argparse
import hashlib
import json
import struct
import tempfile
from functools import partial
from pathlib import Path

import numpy as np
from attention_vectors import CASES, references
from attention_vectors import observe as attention
from check_decoder import HERE, IMAGES, integration
from check_heads import source_table
from embedding_vectors import MODEL_RECORD, build_linked_runner
from matvec_machine import ENTRY
from matvec_vectors import checkpoint_matrix
from norm_call_path import NORM
from norm_call_vectors import OBJ, case, expanded, memory, reference, stop_at
from output_projection import (
    HIDDEN,
    NEXT_NORM_WEIGHTS,
    NORM_RETURN,
    NORM_SETUP,
    OUT,
    OUTPUT_WEIGHTS,
    PROJECTED,
    PROJECTION_RETURN,
)


def observe(conn, model, token, pos, *, ref, outputs):
    attention(conn, model, token, pos, ref=ref)
    hidden, projected, residual, normalized = outputs
    mat = stop_at(conn, ENTRY)
    sp = mat[31]
    (model_base,) = struct.unpack("<Q", memory(conn, OBJ + 8, 8))
    if (
        mat[:5] != (sp + 224, OBJ + OUT, 2048, OBJ + PROJECTED, 1024)
        or mat[30] != PROJECTION_RETURN
    ):
        raise ValueError("wrong real output projection arguments")
    if memory(conn, mat[0], 24) != struct.pack(
        "<3Q", 2, model_base + OUTPUT_WEIGHTS, 4194304
    ):
        raise ValueError("output weight slice changed")
    if memory(conn, OBJ + HIDDEN, 4096) != hidden:
        raise ValueError("original hidden activation changed before residual")
    stop_at(conn, PROJECTION_RETURN)
    if memory(conn, OBJ + PROJECTED, 4096) != projected:
        raise ValueError("output matrix checkpoint comparison failed")
    stop_at(conn, NORM_SETUP)
    if memory(conn, OBJ + HIDDEN, 4096) != residual:
        raise ValueError("residual checkpoint comparison failed")
    before = stop_at(conn, NORM)
    if (
        before[:5] != (OBJ + HIDDEN, 1024, sp + 272, OBJ + 4200, 1024)
        or before[30] != NORM_RETURN
        or memory(conn, sp + 272, 24)
        != struct.pack("<3Q", 2, model_base + NEXT_NORM_WEIGHTS, 2048)
    ):
        raise ValueError("wrong BF16 post-attention norm call")
    ret = stop_at(conn, NORM_RETURN)
    if (
        ret[31] != sp
        or ret[19:31] != before[19:31]
        or memory(conn, OBJ + 4200, 4096) != normalized
        or memory(conn, OBJ + HIDDEN, 4096) != residual
        or memory(conn, OBJ + PROJECTED, 4096) != projected
    ):
        raise ValueError(
            "FFN RMSNorm did not return the expected checkpoint words and frame"
        )


def output_reference(f, token, prior):
    projected = checkpoint_matrix(f, OUTPUT_WEIGHTS, 1024, prior[-1].tobytes())
    f.seek(token * 2048)
    hidden = expanded(f.read(2048))
    residual = np.add(
        np.frombuffer(hidden, dtype="<f4"),
        np.frombuffer(projected, dtype="<f4"),
    ).tobytes()
    f.seek(NEXT_NORM_WEIGHTS)
    normalized = reference(residual, f.read(2048))
    return hidden, projected, residual, normalized


def run(elf, weights, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unrecognized service image")
    layout = {}
    for fn in ("embedding", "norm-call", "norm-sqrt", "matvec", "attention"):
        layout.update(json.loads((HERE / (fn + "-layout.json")).read_text()))
    layout["decoder"] = json.loads((HERE / "layout.json").read_text())["decoder"]
    layout["memcpy"] = json.loads(integration.LAYOUT.read_text())["memcpy"]
    record = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    table = source_table()
    observations = {}
    with tempfile.TemporaryDirectory() as tmp, weights.open("rb") as f:
        if (
            weights.stat().st_size != record["bytes"]
            or hashlib.file_digest(f, "sha256").hexdigest() != record["sha256"]
        ):
            raise ValueError("wrong packed checkpoint")
        d = Path(tmp)
        runner = build_linked_runner(
            elf,
            d,
            clang,
            lld,
            layout,
            ".set kv_cache_fixture,1\n" + (HERE / "embedding_fixture.S").read_text(),
            digest,
        )
        for token, pos in CASES:
            prior = references(f, table, token, pos)
            outputs = output_reference(f, token, prior)
            for cpu in ("max", "cortex-a53"):
                case(
                    [qemu, "-cpu", cpu, runner],
                    f,
                    token,
                    d,
                    pos,
                    partial(observe, ref=prior, outputs=outputs),
                )
            observations[f"{token}/{pos}"] = [
                hashlib.sha256(b).hexdigest() for b in outputs[1:]
            ]
    return {
        "elf_sha256": digest,
        "packed_weights_sha256": record["sha256"],
        "token_position": CASES,
        "cpus": ["max", "cortex-a53"],
        "projection_words": 6144,
        "residual_words": 6144,
        "normalized_words": 6144,
        "output_hashes": observations,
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
