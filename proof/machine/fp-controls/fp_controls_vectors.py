#!/usr/bin/env python3
"""Exercise the original readback and setup instructions at their linked addresses."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from check_fp_controls import ESTABLISH, HERE, IMAGES, ROOT, VALID, machine, require

sys.path.insert(0, str(ROOT / "experiments/static-sha256"))
from check_primitive_vectors import build_linked_runner


def run(elf, clang, lld, qemu):
    digest = machine.sha(elf)
    require(digest in IMAGES, "unrecognized service ELF")
    entries = {}
    symbols, _ = machine.symbols(elf.read_bytes())
    for name, pc, words in [
        ("fp_valid", VALID, [0xD53B4408, 0xF100011F, 0x1A9F17E0, 0xD65F03C0]),
        ("fp_establish", ESTABLISH, [0xD51B441F, 0xD51B443F, 0xD5033FDF, 0x17FFFFF9]),
    ]:
        (symbol,) = [
            s["symbol"] for s in symbols if s["address"] == pc and s["size"] == 16
        ]
        entries[name] = dict(
            pc=hex(pc),
            bytes=16,
            symbol=symbol,
            sha256=sha256(struct.pack("<4I", *words)).hexdigest(),
        )
    with tempfile.TemporaryDirectory() as tmp:
        runner = build_linked_runner(
            elf,
            Path(tmp),
            clang,
            lld,
            entries,
            (HERE / "fp_controls_fixture.S").read_text(),
            digest,
        )
        results = {}
        for cpu in ("max", "cortex-a53"):
            count = 0
            for fpcr in (
                0,
                1 << 22,
                2 << 22,
                3 << 22,
                1 << 24,
                1 << 25,
                (3 << 22) | (1 << 24) | (1 << 25),
            ):
                for fpsr in (0, 0x1F):
                    call = subprocess.run(
                        [qemu, "-cpu", cpu, runner],
                        input=struct.pack("<2Q", fpcr, fpsr),
                        capture_output=True,
                        check=True,
                        timeout=10,
                    )
                    require(
                        struct.unpack("<7Q", call.stdout)
                        == (fpcr, fpsr, int(fpcr == 0), 1, 0, 0, 1),
                        f"{cpu} readback/setup differs for FPCR={fpcr:#x}, FPSR={fpsr:#x}",
                    )
                    count += 1
            results[cpu] = count
    return dict(elf_sha256=digest, cases_per_cpu=results)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
