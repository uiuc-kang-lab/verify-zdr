#!/usr/bin/env python3
"""Compare two public decoder calls on the opt-in ELF to a fresh weights-only calculation."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from check_numerical import HERE, DECODER, require
from decoder_step_reference import decode
from decoder_step_vectors import TOKENS, check
from embedding_vectors import MODEL_RECORD, build_linked_runner


def run(elf, weights, clang, lld, qemu, cpus):
    layout = json.loads((HERE / "layout.json").read_text())
    manifest = json.loads(MODEL_RECORD.read_text())["packed_weights"]
    profiles = {}
    with weights.open("rb") as model, tempfile.TemporaryDirectory() as work:
        require(
            weights.stat().st_size == manifest["bytes"]
            and hashlib.file_digest(model, "sha256").hexdigest() == manifest["sha256"],
            "different checkpoint",
        )
        expected = list(decode(model, TOKENS))
        d = Path(work)
        runner = build_linked_runner(
            elf,
            d,
            clang,
            lld,
            layout["entries"],
            (DECODER / "decoder_two_steps.S").read_text(),
            layout["sha256"],
        )
        for cpu in cpus:
            result = subprocess.run(
                [qemu, "-cpu", cpu, runner],
                input=struct.pack("<3Q", model.fileno(), *TOKENS),
                pass_fds=(model.fileno(),),
                capture_output=True,
                check=True,
                timeout=900,
            )
            profiles[cpu] = check(result.stdout, expected)
    return {
        "elf_sha256": layout["sha256"],
        "weights": manifest,
        "tokens": TOKENS,
        "cpu": profiles,
        "third_full_context_result_kept": True,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("weights", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    p.add_argument(
        "--cpu", nargs="+", choices=["max", "cortex-a53"], default=["max", "cortex-a53"]
    )
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.weights, a.clang, a.lld, a.qemu, a.cpu), indent=2))
