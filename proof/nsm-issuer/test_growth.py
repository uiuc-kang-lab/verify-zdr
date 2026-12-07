#!/usr/bin/env python3
"""Rehash mutated ELF images and confirm each specific growth binding fails."""
import argparse
import hashlib
from pathlib import Path
import tempfile

import check_growth as profile
from test_binding import file_offset


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    args = parser.parse_args()
    data = args.elf.read_bytes()
    layout = profile.growth_layout()
    cases = [
        ("writer growth decision", "nsm_write_all", 48),
        ("doubled capacity", "nsm_reserve", 60),
        ("new Vec pointer", "nsm_reserve", 120),
        ("allocation size", "nsm_finish_grow", 100),
        ("null return", "nsm_finish_grow", 108),
        ("Rust allocator dispatch", "rust_realloc", 0),
        ("low-alignment realloc", "rust_global_realloc", 12),
        ("musl entry dispatch", "libc_realloc", 0),
        ("allocator error destination", "rust_handle_alloc_error", 0),
        ("committed data", "memcpy", 44),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp)
        profile.bind_growth(args.elf, dest, hashlib.sha256(data).hexdigest(), layout)
        for name, symbol, offset in cases:
            changed = bytearray(data)
            address = int(layout[symbol]["pc"], 16) + offset
            changed[file_offset(data, address)] ^= 1
            path = dest / "changed.elf"
            path.write_bytes(changed)
            try:
                profile.bind_growth(path, dest, hashlib.sha256(changed).hexdigest(), layout)
            except ValueError as error:
                if f"unexpected linked instructions for {symbol}" not in str(error):
                    raise
            else:
                raise AssertionError(f"Missing rejection of {name}")
            print(f"Rejected {name}", flush=True)
    print(f"{len(cases)} native growth binding controls rejected")


if __name__ == "__main__":
    main()
