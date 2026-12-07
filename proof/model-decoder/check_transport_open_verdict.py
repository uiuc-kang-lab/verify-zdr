#!/usr/bin/env python3
"""Verify the arbitrary-tag Snow verdict certificate and its two-image native binding."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path

import check_transport_open_length as matching
from check_snow_transport_verdict import MACHINE, VALUES


def run(elf, transcript):
    earlier = matching.run(elf, matching.fixed.HERE / "snow-open-length-kernel.log.gz")
    raw = transcript.read_bytes()
    if raw.startswith(b"\x1f\x8b"):
        raw = gzip.decompress(raw)
    proofs = matching.fixed.integration.native.validate_log(raw.decode(), MACHINE + VALUES)
    for name, statement in proofs.items():
        matching.fixed.require(statement.count("ensures arm") == (1 if name in MACHINE else 0),
                               "unexpected machine claim in " + name)
    return {
        "elf_sha256": earlier["elf_sha256"], "native_symbols": earlier["native_symbols"],
        "extension_lock_sha256": earlier["stream_supplement_lock_sha256"],
        "six_class_lock_sha256": earlier["six_class_lock_sha256"],
        "matching_log_sha256": earlier["kernel_log_sha256"],
        "kernel_log_sha256": hashlib.sha256(raw).hexdigest(),
        "statements_sha256": {n: hashlib.sha256(t.encode()).hexdigest() for n, t in proofs.items()},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--kernel-log", type=Path, default=matching.fixed.HERE / "snow-open-verdict-kernel.log.gz")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.kernel_log), indent=2))
