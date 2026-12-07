#!/usr/bin/env python3
"""Compare two consecutive native decoder steps against a weights-only calculation."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES
from decoder_step_reference import decode
from embedding_vectors import MODEL_RECORD, build_linked_runner

TOKENS = (17, 151935)


def check(data, outputs):
    cursor = 0
    records = []
    for i, (cache, logits) in enumerate([*outputs, outputs[-1]]):
        pos = min(i + 1, 2)
        if struct.unpack_from("<3Q", data, cursor) != (pos, 0, 57344 * pos):
            raise ValueError(
                f"incorrect position, pending layer or cache length after call {i + 1}"
            )
        cursor += 24
        for name, expected in (("KV cache", cache), ("public logits", logits)):
            if data[cursor : cursor + len(expected)] != expected:
                raise ValueError(f"{name} differs after call {i + 1}")
            cursor += len(expected)
        records.append(
            {
                "completed_positions": pos,
                "cache_words": len(cache) // 4,
                "logit_words": len(logits) // 4,
                "cache_sha256": hashlib.sha256(cache).hexdigest(),
                "logits_sha256": hashlib.sha256(logits).hexdigest(),
            }
        )
    if cursor != len(data):
        raise ValueError("unexpected output extent")
    return records


def run(elfs, weight_file, clang, lld, qemu):
    model_manifest = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    with weight_file.open("rb") as model:
        if (
            weight_file.stat().st_size != model_manifest["bytes"]
            or hashlib.file_digest(model, "sha256").hexdigest()
            != model_manifest["sha256"]
        ):
            raise ValueError("unknown packed checkpoint")
        outputs = list(decode(model, TOKENS))
        images = {}
        entries = json.loads((HERE / "embedding-layout.json").read_text())
        entries["decoder"] = json.loads((HERE / "layout.json").read_text())["decoder"]
        for elf in elfs:
            digest = hashlib.sha256(elf.read_bytes()).hexdigest()
            if digest not in IMAGES or digest in images:
                raise ValueError("unrecognized or repeated service ELF")
            with tempfile.TemporaryDirectory() as tmp:
                runner = build_linked_runner(
                    elf,
                    Path(tmp),
                    clang,
                    lld,
                    entries,
                    (HERE / "decoder_two_steps.S").read_text(),
                    digest,
                )
                profiles = {}
                for cpu in ("max", "cortex-a53"):
                    result = subprocess.run(
                        [qemu, "-cpu", cpu, runner],
                        input=struct.pack("<3Q", model.fileno(), *TOKENS),
                        capture_output=True,
                        pass_fds=(model.fileno(),),
                        check=True,
                        timeout=480,
                    )
                    profiles[cpu] = check(result.stdout, outputs)
                images[digest] = profiles
    return {
        "model": model_manifest,
        "tokens": TOKENS,
        "images": images,
        "context_full_keeps_last_cache_and_logits": True,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("weights", type=Path)
    p.add_argument("elf", type=Path, nargs="+")
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.weights, a.clang, a.lld, a.qemu), indent=2))
