#!/usr/bin/env python3
"""Mutate the code and data separately after recomputing the overall image digest."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile

spec = importlib.util.spec_from_file_location("client_sha384_profile", Path(__file__).with_name("check.py"))
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)
from check_service_profile import headers


def file_offset(table, address):
    offsets = [offset + address - base for kind, _, offset, base, _, size, _, _ in table
               if kind == 1 and base <= address < base + size]
    if len(offsets) != 1:
        raise ValueError(f"Expected one mapping at {address:#x}")
    return offsets[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    args = parser.parse_args()
    data = args.elf.read_bytes()
    layout = json.loads(check.LAYOUT.read_text())
    table = headers(data)
    cases = [(address, f"Wrong read-only SHA-384 value at {address:#x}") for address in check.CONSTANTS]
    cases += [(0x45cf44, "unexpected linked instructions for init"),
              (0x45cf74, "unexpected linked instructions for init"),
              (0x45d274, "unexpected linked instructions for final"),
              (0x45d234, "unexpected linked instructions for sha512_final"),
              (0x45d044, "unexpected linked instructions for sha512_final"),
              (0x45cff4, "unexpected linked instructions for sha512_final"),
              (0x45d030, "unexpected linked instructions for sha512_final"),
              (0x45d488, "unexpected linked instructions for dispatcher"),
              (0x45e2c0, "unexpected linked instructions for hardware"),
              (0x45d394, "unexpected linked instructions for update"),
              (0x45d3ac, "unexpected linked instructions for update"),
              (0x45d40c, "unexpected linked instructions for update"),
              (0x45d414, "unexpected linked instructions for update"),
              (0x4a2684, "unexpected linked instructions for provider_final"),
              (0x46ea48, "unexpected linked instructions for provider_running"),
              (0x5cc260 + 136, "Wrong SHA-384 provider method 2"),
              (0x5cc260 + 24, "Wrong SHA-384 provider method 3"),
              (0x5cc260 + 40, "Wrong SHA-384 provider method 4"),
              (0x5cc260 + 144, "Invalid SHA-384 provider table terminator"),
              (0x2ff200, "Wrong SHA-512 compression round constants"),
              (0x2ff480, "Wrong SHA-512 scalar round terminator"),
              (0x45e23c, "unexpected linked instructions for dispatcher"),
              (0x2ff200 + 639, "Wrong SHA-512 compression round constants"),
              (0x45e2c0 + 128, "unexpected linked instructions for hardware"),
              (0x45e2c0 + 1940, "unexpected linked instructions for hardware"),
              (0x45e2c0 + 2004, "unexpected linked instructions for hardware")]
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary)
        check.bind(args.elf, work, check.CLIENT, layout)
        image = work / "changed.elf"
        for address, diagnosis in cases:
            changed = bytearray(data)
            changed[file_offset(table, address)] ^= 1
            image.write_bytes(changed)
            try:
                check.bind(image, work, hashlib.sha256(changed).hexdigest(), layout)
            except ValueError as error:
                if str(error) != diagnosis:
                    raise
            else:
                raise ValueError(f"Accepted changed input at {address:#x}")
            print(f"Rejected {address:#x}: {diagnosis}")


if __name__ == "__main__":
    main()
