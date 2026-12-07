#!/usr/bin/env python3
"""Bind the single-execution 32-byte matching-tag theorem to either selected service."""

import argparse
import gzip
import hashlib
import json
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from kv_lifetime_machine import require
from check_snow_transport_accept import MACHINE, VALUES


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(elf, transcript):
    raw = transcript.read_bytes()
    if raw.startswith(b"\x1f\x8b"):
        raw = gzip.decompress(raw)
    statements = integration.native.validate_log(raw.decode(), MACHINE + VALUES)
    for name in MACHINE:
        require(statements[name].count("ensures arm") == 1, "conditional native export " + name)
    require("ensures arm" not in statements[VALUES[0]], "unexpected geometry statement")

    image = digest(elf.read_bytes())
    require(image in IMAGES, "unrecognized service image")
    group = ROOT / "experiments/static-sha256"
    layout = json.loads((group / "primitive-layout.json").read_bytes())
    libc = json.loads((group / "integration-layout.json").read_bytes())
    entries = {n: layout[n] for n in (
        "aead_noise_decrypt", "aead_detached_decrypt", "aead_stream_apply",
        "aead_stream_drop", "chacha_block", "chacha_apply", "poly_block",
        "poly_proc", "poly_finalize", "poly_final", "dalek_black_box",
    )}
    entries.update({n: libc[n] for n in ("memcpy", "memset")})
    with tempfile.TemporaryDirectory() as tmp:
        integration.bind_code(elf, Path(tmp), image, entries)

    return {
        "elf_sha256": image,
        "native_symbols": {n: {"pc": v["pc"], "bytes": v["bytes"], "sha256": v["sha256"]}
                           for n, v in entries.items()},
        "kernel_log_sha256": digest(raw),
        "statements_sha256": {n: digest(t.encode()) for n, t in statements.items()},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--kernel-log", type=Path, default=HERE / "snow-open32-kernel.log.gz")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.kernel_log), indent=2))
