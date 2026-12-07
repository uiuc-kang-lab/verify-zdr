#!/usr/bin/env python3
"""Exercise the original Linux harden function in disposable QEMU guest processes."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "model-decoder"))
from check_decoder import IMAGES
from embedding_vectors import build_linked_runner
from owned_loader_vectors import LAYOUT as LOADER


def run(elf, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service ELF")
    layout = {
        "harden": json.loads((HERE / "harden-layout.json").read_bytes())["harden"],
        "libc_start_main": LOADER["libc_start_main"],
    }
    with tempfile.TemporaryDirectory() as t:
        guest = build_linked_runner(
            elf,
            Path(t),
            clang,
            lld,
            layout,
            (HERE / "harden_fixture.S").read_text(),
            digest,
        )
        for case in "0123456789a":
            result = subprocess.run(
                [qemu, "-cpu", "max", guest, case],
                capture_output=True,
                input=b"private fixture",
                timeout=8,
                check=False,
            )
            if result.returncode != 0 or result.stdout or result.stderr:
                raise ValueError(
                    f"guest case {case}, status {result.returncode}, output {result.stdout!r} {result.stderr!r}"
                )
    return {
        "elf_sha256": digest,
        "cpu": "max",
        "initially_closed_stdio_masks": list(range(8)),
        "EMFILE_failed_closed": True,
        "EBADF_dup_targets": [1, 2],
        "inherited_high_descriptors": [47, 48],
        "external_output_bytes": 0,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path, nargs="+")
    for key, value in (("qemu", "qemu-aarch64"), ("clang", "clang"), ("lld", "ld.lld")):
        p.add_argument("--" + key, default=value)
    a = p.parse_args()
    print(json.dumps([run(f, a.clang, a.lld, a.qemu) for f in a.elf], indent=2))
