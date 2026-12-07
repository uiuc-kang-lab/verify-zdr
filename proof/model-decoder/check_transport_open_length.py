#!/usr/bin/env python3
"""Bind the variable-length matching-tag Snow execution to either service ELF."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path

import check_transport_open32 as fixed
from check_snow_transport_length import MACHINE, VALUES, model


def run(elf, transcript):
    baseline = fixed.run(elf, fixed.HERE / "snow-open32-kernel.log.gz")
    raw = transcript.read_bytes()
    if raw.startswith(b"\x1f\x8b"):
        raw = gzip.decompress(raw)
    statements = fixed.integration.native.validate_log(raw.decode(), MACHINE + VALUES)
    for name, claim in statements.items():
        fixed.require(claim.count("ensures arm") == (1 if name in MACHINE else 0),
                      "unexpected machine judgment in " + name)
    return {
        "elf_sha256": baseline["elf_sha256"],
        "native_symbols": baseline["native_symbols"],
        "six_class_lock_sha256": fixed.digest(model.arm_model.LOCK.read_bytes()),
        "stream_supplement_lock_sha256": fixed.digest(model.LOCK.read_bytes()),
        "kernel_log_sha256": fixed.digest(raw),
        "statements_sha256": {n: hashlib.sha256(t.encode()).hexdigest() for n, t in statements.items()},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--kernel-log", type=Path, default=fixed.HERE / "snow-open-length-kernel.log.gz")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.kernel_log), indent=2))
