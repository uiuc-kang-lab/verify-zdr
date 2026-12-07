#!/usr/bin/env python3
"""Compare the complete native FFN with the selected checkpoint through the layer backedge."""

import argparse
import hashlib
import json
import struct
import tempfile
from functools import partial
from pathlib import Path

import numpy as np
from attention_vectors import CASES, exp_reference, references
from check_decoder import HERE, IMAGES, integration
from check_heads import source_table
from embedding_vectors import MODEL_RECORD, build_linked_runner
from ffn_caller import BACK, GATE, LAYER_DONE, MATRICES, SILU, UP
from matvec_machine import ENTRY
from matvec_vectors import checkpoint_matrix
from norm_call_vectors import OBJ, case, memory, stop_at
from output_projection import HIDDEN, PROJECTED, WEIGHTS
from output_projection_vectors import observe as norm_call
from output_projection_vectors import output_reference


def ffn_reference(f, norm, base=WEIGHTS):
    gate, up = [
        checkpoint_matrix(f, base + 2 * start, 3072, norm[3])
        for _, start, *_ in MATRICES[:2]
    ]
    g = np.frombuffer(gate, dtype="<f4")
    u = np.frombuffer(up, dtype="<f4")
    weights = np.array([exp_reference(-v) for v in g], dtype="<f4")
    act = np.multiply(np.divide(g, np.add(weights, np.float32(1))), u).tobytes()
    down = checkpoint_matrix(f, base + 2 * MATRICES[2][1], 1024, act)
    hidden = np.add(
        np.frombuffer(norm[2], dtype="<f4"), np.frombuffer(down, dtype="<f4")
    ).tobytes()
    return gate, up, act, down, hidden


def observe(conn, model, token, pos, *, ref, norm, outputs):
    norm_call(conn, model, token, pos, ref=ref, outputs=norm)
    (base,) = struct.unpack("<Q", memory(conn, OBJ + 8, 8))
    gate, up, act, down, hidden = outputs
    for (name, start, n, m, src, dst, link), expect in zip(
        MATRICES, (gate, up, down), strict=True
    ):
        if name == "down":
            s = stop_at(conn, SILU)
            if s[:4] != (OBJ + GATE, 3072, OBJ + UP, 3072) or s[30] != 0xB3F214:
                raise ValueError("wrong SiLU ABI")
            t = stop_at(conn, s[30])
            if (
                t[31] != s[31]
                or t[19:31] != s[19:31]
                or memory(conn, OBJ + GATE, 12288) != act
                or memory(conn, OBJ + UP, 12288) != up
            ):
                raise ValueError("SiLU activation, up preservation or caller frame")
        s = stop_at(conn, ENTRY)
        if (
            s[:5] != (s[31] + 272, OBJ + src, n, OBJ + dst, m)
            or s[30] != link + 4
            or memory(conn, s[0], 24)
            != struct.pack("<3Q", 2, base + WEIGHTS + 2 * start, 2 * n * m)
        ):
            raise ValueError(f"wrong {name} matrix ABI")
        stop_at(conn, link + 4)
        if memory(conn, OBJ + dst, 4 * m) != expect:
            raise ValueError(f"wrong {name} words")
    stop_at(conn, LAYER_DONE)
    t = stop_at(conn, BACK)
    if (
        t[17] != 1
        or t[19] != OBJ
        or memory(conn, OBJ + HIDDEN, 4096) != hidden
        or memory(conn, OBJ + PROJECTED, 4096) != down
    ):
        raise ValueError("wrong residual or next-layer transition")


def run(elf, weights, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service image")
    layout = {}
    for n in ("embedding", "norm-call", "norm-sqrt", "matvec", "attention", "ffn"):
        layout.update(json.loads((HERE / (n + "-layout.json")).read_text()))
    layout["decoder"] = json.loads((HERE / "layout.json").read_text())["decoder"]
    layout["memcpy"] = json.loads(integration.LAYOUT.read_text())["memcpy"]
    record = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    table = source_table()
    observed = {}
    with tempfile.TemporaryDirectory() as tmp, weights.open("rb") as f:
        if (
            weights.stat().st_size != record["bytes"]
            or hashlib.file_digest(f, "sha256").hexdigest() != record["sha256"]
        ):
            raise ValueError("wrong checkpoint")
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
            ref = references(f, table, token, pos)
            norm = output_reference(f, token, ref)
            outputs = ffn_reference(f, norm)
            for cpu in ("max", "cortex-a53"):
                case(
                    [qemu, "-cpu", cpu, runner],
                    f,
                    token,
                    d,
                    pos,
                    partial(observe, ref=ref, norm=norm, outputs=outputs),
                )
            observed[f"{token}/{pos}"] = [
                hashlib.sha256(a).hexdigest() for a in outputs
            ]
    return {
        "elf_sha256": digest,
        "model_sha256": record["sha256"],
        "layer": 0,
        "positions": CASES,
        "cpus": ["max", "cortex-a53"],
        "new_result_words": len(CASES) * 2 * (3 * 3072 + 2 * 1024),
        "gate_up_act_down_hidden": observed,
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
