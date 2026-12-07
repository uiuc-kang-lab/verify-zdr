#!/usr/bin/env python3
"""Test instruction and data bindings for native CBOR field appends."""
import argparse
import hashlib
from pathlib import Path
import tempfile

import check_writer as profile
from test_binding import file_offset


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    args = parser.parse_args()
    data = args.elf.read_bytes()
    layout = profile.writer_layout()
    instructions = [
        ("capacity decision", "nsm_write_all", 48),
        ("append size", "nsm_write_all", 80),
        ("grow arguments", "nsm_write_all", 124),
        ("grow helper", "nsm_reserve", 0),
        ("libc copy", "memcpy", 0),
        ("binding header", "nsm_cbor_integer", 300),
        ("binding write", "nsm_field", 568),
        ("absent field", "nsm_field", 420),
    ]
    cases = [
        (name, int(layout[symbol]["pc"], 16) + offset,
         f"unexpected linked instructions for {symbol}")
        for name, symbol, offset in instructions
    ]
    cases.append(("null literal", profile.NULL_LITERAL, "Wrong linked CBOR null literal"))
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp)
        profile.bind_writer(args.elf, dest, hashlib.sha256(data).hexdigest(), layout)
        for name, address, expected_error in cases:
            changed = bytearray(data)
            changed[file_offset(data, address)] ^= 1
            path = dest / "changed.elf"
            path.write_bytes(changed)
            try:
                profile.bind_writer(path, dest, hashlib.sha256(changed).hexdigest(), layout)
            except ValueError as error:
                if expected_error not in str(error):
                    raise
            else:
                raise AssertionError(f"Missing rejection of {name}")
            print(f"Rejected {name}", flush=True)
    print(f"{len(cases)} writer binding controls rejected")


if __name__ == "__main__":
    main()
