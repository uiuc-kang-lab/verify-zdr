#!/usr/bin/env python3
"""Check that even a rehashed input cannot silently substitute a linked call."""
import argparse
import json
from pathlib import Path
import struct
import tempfile

from check import PROFILE, digest, headers, inspect


def check(artifact):
    data = artifact.read_bytes()
    profiles = json.loads(PROFILE.read_text())["builds"]
    profile = next((p["elf"] for p in profiles if p["elf"]["sha256"] == digest(data)), None)
    if profile is None or inspect(artifact, data) != profile:
        raise ValueError("a recorded, valid client is required")

    with tempfile.TemporaryDirectory() as temporary:
        mutated = Path(temporary) / "client"
        for edge in profile["direct_branches"]:
            changed = bytearray(data)
            for site in edge["sites"]:
                pc = int(site["pc"], 16)
                offset, = (off + pc - va for kind, flags, off, va, _, size, _, _ in headers(data)
                           if kind == 1 and flags & 1 and va <= pc and pc + 4 <= va + size)
                struct.pack_into("<I", changed, offset, 0xd503201f)  # AArch64 NOP
            mutated.write_bytes(changed)
            try:
                inspect(mutated, changed)
            except ValueError as exc:
                if str(exc) != f"missing direct branch from {edge['caller']} to {edge['callee']}":
                    raise
            else:
                raise AssertionError(f"accepted removal of {edge['caller']} to {edge['callee']}")

        changed = bytearray(data)
        struct.pack_into("<H", changed, 18, 62)  # ELF e_machine for x86-64
        mutated.write_bytes(changed)
        try:
            inspect(mutated, changed)
        except ValueError as exc:
            if str(exc) != "expected a little-endian AArch64 executable":
                raise
        else:
            raise AssertionError("accepted x86-64 ELF machine type")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    check(parser.parse_args().elf)
    print("Rejected each missing call edge and the wrong ELF machine.")
