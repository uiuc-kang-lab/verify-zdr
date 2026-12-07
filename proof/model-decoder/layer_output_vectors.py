#!/usr/bin/env python3
"""Execute every real decoder layer suffix and compare independent checkpoint arithmetic."""

import argparse
import hashlib
import json
import struct
import tempfile
from functools import partial
from pathlib import Path

import numpy as np
from check_decoder import HERE, IMAGES
from check_norm_call import LAYER_SIZE, WEIGHTS
from embedding_vectors import MODEL_RECORD, build_linked_runner
from ffn_caller import BACK, FINAL_NORM, GATE, MATRICES, SILU, UP
from ffn_vectors import ffn_reference
from kv_cuts import BEGIN
from layer_entry import require
from layer_output import PERSISTENT
from matvec_machine import ENTRY
from matvec_vectors import checkpoint_matrix
from norm_call_path import NORM
from norm_call_vectors import OBJ, case, memory, reference, stop_at
from output_projection import (
    ATTENTION_RETURN,
    HIDDEN,
    NORM_RETURN,
    NORM_SETUP,
    OUT,
    PROJECTED,
    PROJECTION_RETURN,
)


def snapshot(conn, sp):
    a = memory(conn, sp + 16, 208)
    b = memory(conn, sp + 8480, 96)
    return tuple(
        (b[i - 8480 : i - 8472] if i >= 8480 else a[i - 16 : i - 8]) for i in PERSISTENT
    )


def observe(conn, model, token, _, *, record):
    conn.settimeout(480)
    out = hashlib.sha256()
    for l in range(28):
        start = stop_at(conn, BEGIN)
        sp = start[31]
        initial = snapshot(conn, sp)
        base = WEIGHTS + l * LAYER_SIZE
        ptr = struct.unpack("<Q", memory(conn, OBJ + 8, 8))[0]

        def frame(r, sp=sp, start=start, initial=initial, layer=l):
            require(
                r[31] == sp
                and all(r[i] == start[i] for i in (21, 25, 29))
                and snapshot(conn, sp) == initial,
                f"changed linked live frame at {r[32]:#x}, layer {layer}",
            )

        a = stop_at(conn, ATTENTION_RETURN)
        frame(a)
        hidden = memory(conn, OBJ + HIDDEN, 4096)
        att = memory(conn, OBJ + OUT, 8192)
        mat = stop_at(conn, ENTRY)
        require(
            mat[:5] == (sp + 224, OBJ + OUT, 2048, OBJ + PROJECTED, 1024)
            and mat[30] == PROJECTION_RETURN
            and struct.unpack("<3Q", memory(conn, mat[0], 24))
            == (2, ptr + base + 8390656, 4194304),
            "output matrix ABI",
        )
        val = checkpoint_matrix(model, base + 8390656, 1024, att)
        frame(stop_at(conn, PROJECTION_RETURN))
        require(
            memory(conn, OBJ + PROJECTED, 4096) == val, f"layer {l} output projection"
        )
        res = np.add(
            np.frombuffer(hidden, dtype="<f4"), np.frombuffer(val, dtype="<f4")
        ).tobytes()
        stop_at(conn, NORM_SETUP)
        require(memory(conn, OBJ + HIDDEN, 4096) == res, "residual value")
        nr = stop_at(conn, NORM)
        require(
            nr[:5] == (OBJ + HIDDEN, 1024, sp + 272, OBJ + 4200, 1024)
            and nr[30] == NORM_RETURN
            and struct.unpack("<3Q", memory(conn, nr[2], 24))
            == (2, ptr + base + 12585472, 2048),
            "post-attention norm ABI",
        )
        model.seek(base + 12585472)
        n = reference(res, model.read(2048))
        frame(stop_at(conn, NORM_RETURN))
        require(memory(conn, OBJ + 4200, 4096) == n, "post-attention normalization")
        gate, up, act, down, h = ffn_reference(model, (hidden, val, res, n), base=base)
        for (name, offset, cols, rows, src, dst, callsite), want in zip(
            MATRICES, [gate, up, down], strict=True
        ):
            if name == "down":
                s = stop_at(conn, SILU)
                require(
                    s[:4] == (OBJ + GATE, 3072, OBJ + UP, 3072) and s[30] == 0xB3F214,
                    "SiLU ABI",
                )
                frame(stop_at(conn, s[30]))
                require(
                    memory(conn, OBJ + GATE, 12288) == act
                    and memory(conn, OBJ + UP, 12288) == up,
                    "SiLU value and input frame",
                )
            mat = stop_at(conn, ENTRY)
            require(
                mat[:5] == (sp + 272, OBJ + src, cols, OBJ + dst, rows)
                and mat[30] == callsite + 4
                and struct.unpack("<3Q", memory(conn, mat[0], 24))
                == (2, ptr + base + 2 * offset, 2 * rows * cols),
                "FFN matrix ABI",
            )
            frame(stop_at(conn, callsite + 4))
            require(
                memory(conn, OBJ + dst, 4 * rows) == want,
                f"layer {l} {name} matrix output",
            )
        edge = stop_at(conn, FINAL_NORM if l == 27 else BACK)
        frame(edge)
        require(
            edge[17] == l + 1
            and edge[19] == OBJ
            and edge[20] == edge[22] == sp + 272
            and edge[27] == 4200
            and edge[28] == 262144
            and memory(conn, OBJ + HIDDEN, 4096) == h,
            "second residual or next-layer edge",
        )
        out.update(val + res + n + gate + up + act + down + h)
    record.update(
        token=token,
        layers=28,
        words=28 * (5 * 1024 + 3 * 3072),
        per_layer_frames=8,
        sha256=out.hexdigest(),
    )


def run(elf, weights, clang, lld, qemu):
    with elf.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    require(digest in IMAGES, "wrong ELF")
    expected = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    records = {}
    with tempfile.TemporaryDirectory() as tmp, weights.open("rb") as f:
        require(
            weights.stat().st_size == expected["bytes"]
            and hashlib.file_digest(f, "sha256").hexdigest() == expected["sha256"],
            "unexpected model",
        )
        entries = json.loads((HERE / "embedding-layout.json").read_text())
        entries["decoder"] = json.loads((HERE / "layout.json").read_text())["decoder"]
        d = Path(tmp)
        runner = build_linked_runner(
            elf,
            d,
            clang,
            lld,
            entries,
            (HERE / "embedding_fixture.S").read_text(),
            digest,
        )
        for cpu, token in (("max", 17), ("cortex-a53", 151935)):
            records[cpu] = {}
            case(
                [qemu, "-cpu", cpu, str(runner)],
                f,
                token,
                d,
                observer=partial(observe, record=records[cpu]),
            )
    return {"elf_sha256": digest, "model": expected, "position": 0, "results": records}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("weights", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.weights, a.clang, a.lld, a.qemu), indent=2))
