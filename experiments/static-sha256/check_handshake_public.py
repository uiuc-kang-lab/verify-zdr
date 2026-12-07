#!/usr/bin/env python3
"""Bind the linked Noise public-key adapter, Snow getter and its RELRO dispatch slot."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import tempfile

import check_integration as integration

LAYOUT = Path(__file__).with_name("handshake-public-layout.json")


def linked_constants(data, layout):
    address = 0xbae428
    expected = struct.pack("<Q", int(layout["snow_pubkey"]["pc"], 16))
    blob = integration.native.elf._linked_data(data, address, len(expected), 6, relro=True)
    # A file-backed slot also has to fit in the RELRO mapping at run time.
    phoff = struct.unpack_from("<Q", data, 32)[0]
    stride, count = struct.unpack_from("<HH", data, 54)
    for i in range(count):
        header = struct.unpack_from("<II6Q", data, phoff + stride * i)
        kind, _, _, start, _, file_size, memory_size, _ = header
        if kind in (1, 0x6474e552) and start <= address < start + file_size:
            if address + len(expected) > start + memory_size:
                raise ValueError("Snow getter slot extends beyond the mapped ELF memory range")
    if blob != expected:
        raise ValueError(f"wrong linked Snow public-key getter at {address:#x}")
    return {"snow_pubkey_slot": {"address": hex(address), "bytes": len(blob),
                                 "sha256": hashlib.sha256(blob).hexdigest(), "relro": True}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--sha256", required=True, help="expected hash of the complete candidate ELF")
    args = parser.parse_args()
    layout = json.loads(LAYOUT.read_text())
    with tempfile.TemporaryDirectory() as work:
        data = integration.bind_code(args.artifact, Path(work), args.sha256, layout)
    print(json.dumps({"code": layout, "constants": linked_constants(data, layout)}, indent=2))


if __name__ == "__main__":
    main()
