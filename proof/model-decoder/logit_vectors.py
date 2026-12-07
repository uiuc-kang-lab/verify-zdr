#!/usr/bin/env python3
"""Compare all terminal output words of a normally entered checkpoint Decoder::step."""

import argparse
import hashlib
import json
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES
from embedding_vectors import MODEL_RECORD, build_linked_runner
from logit_calls import LAYER_EXIT, NORM_RETURN, WEIGHT_END
from logit_return import RET, START, require
from matvec_vectors import checkpoint_matrix
from norm_call_vectors import OBJ, VOCAB, WIDTH, case, memory, reference, stop_at


def observe(conn, model, token, _):
    conn.settimeout(480)
    initial = stop_at(conn, 0xB3DCFC)
    exit_state = stop_at(conn, LAYER_EXIT)
    require(
        exit_state[17] == 28 and exit_state[19] == OBJ, "did not complete all 28 layers"
    )
    require(exit_state[27] == 4200, "wrong final norm destination")
    hidden = memory(conn, OBJ + 104, 4 * WIDTH)
    model.seek(WEIGHT_END)
    normalized = reference(hidden, model.read(2 * WIDTH))
    stop_at(conn, NORM_RETURN)
    require(memory(conn, OBJ + 4200, 4 * WIDTH) == normalized, "wrong terminal RMSNorm")
    before = stop_at(conn, START)
    require(before[20] == initial[2], "wrong raw logit pointer")
    wanted = checkpoint_matrix(model, 0, VOCAB, normalized)
    actual = memory(conn, before[20], 4 * VOCAB)
    require(actual == wanted, "terminal matvec differs from tied BF16 rows")
    end = stop_at(conn, RET)
    require(
        end[0] == 255 and end[19:32] == initial[19:32], "wrong success or return state"
    )
    public = memory(conn, before[20], 4 * VOCAB)
    require(public == wanted, "public finite logit changed")
    return {
        "token": token,
        "hidden_sha256": hashlib.sha256(hidden).hexdigest(),
        "normalized_sha256": hashlib.sha256(normalized).hexdigest(),
        "logits_sha256": hashlib.sha256(public).hexdigest(),
        "normalized_words": WIDTH,
        "raw_matrix_words": VOCAB,
        "public_logit_words": VOCAB,
    }


def run(elf, weights, clang, lld, qemu):
    elf_hash = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(elf_hash in IMAGES, "unrecognized service image")
    expected = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    with tempfile.TemporaryDirectory() as d, weights.open("rb") as model:
        d = Path(d)
        require(
            weights.stat().st_size == expected["bytes"]
            and hashlib.file_digest(model, "sha256").hexdigest() == expected["sha256"],
            "unrecognized checkpoint",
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
            elf_hash,
        )
        results = {}
        for cpu, token in (("max", 17), ("cortex-a53", 151935)):

            def record(conn, file, token, mode, cpu=cpu):
                results[cpu] = observe(conn, file, token, mode)

            case([qemu, "-cpu", cpu, str(runner)], model, token, d, observer=record)
    return {"elf_sha256": elf_hash, "model": expected, "results": results}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("weights", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.weights, a.clang, a.lld, a.qemu), indent=2))
