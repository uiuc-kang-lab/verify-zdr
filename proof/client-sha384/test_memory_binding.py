#!/usr/bin/env python3
"""Reject modified libc code even when the caller supplies the modified image hash."""
import argparse
import hashlib
from pathlib import Path
import tempfile

import check_memory as profile
from test_binding import file_offset, headers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    args = parser.parse_args()
    original = args.elf.read_bytes()
    segments = headers(original)
    cases = {"memcpy": [0, 164, 216, 248], "memset": [12, 148, 220, 252]}
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        profile.integration.bind_code(args.elf, work, profile.CLIENT, profile.LAYOUT)
        for name, offsets in cases.items():
            base = int(profile.LAYOUT[name]["pc"], 16)
            for offset in offsets:
                address = base + offset
                changed = bytearray(original)
                changed[file_offset(segments, address)] ^= 1
                image = work / "changed.elf"
                image.write_bytes(changed)
                try:
                    profile.integration.bind_code(image, work, hashlib.sha256(changed).hexdigest(), profile.LAYOUT)
                except ValueError as error:
                    if str(error) != f"unexpected linked instructions for {name}":
                        raise
                    print(f"Rejected {address:#x} {error}")
                else:
                    raise AssertionError(f"Accepted modified {name} at {address:#x}")


if __name__ == "__main__":
    main()
