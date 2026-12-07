#!/usr/bin/env python3
"""Run the real guest with altered read-only fields and require incorrect wire bytes."""
import argparse
import hashlib
from pathlib import Path
import tempfile

from test_binding import file_offset
from wire_vectors import proof, run


def verify(elf, clang, lld, qemu):
    image = elf.read_bytes()
    if hashlib.sha256(image).hexdigest() != proof.prepare_reset.RECORDED:
        raise ValueError("unexpected original candidate digest")
    # Each change preserves the native symbol bindings. The replay must reach
    # the affected Vec writer and reject the observed bytes at that offset.
    cases = (("variant name", 0x5ef691, ord("A"), ord("B"), 2),
             ("first field", 0x5ef69c, ord("u"), ord("v"), 15),
             ("absent field", 0x5ef84d, 0xf6, 0xf7, 64),
             ("public key field", 0x5ef6aa, ord("p"), ord("q"), 66))
    with tempfile.TemporaryDirectory() as folder:
        for name, address, old, new, used in cases:
            data = bytearray(image)
            offset = file_offset(data, address)
            if data[offset] != old:
                raise ValueError(f"wrong original {name} byte")
            data[offset] = new
            candidate = Path(folder) / "changed.elf"
            candidate.write_bytes(data)
            try:
                run(candidate, clang, lld, qemu, hashlib.sha256(data).hexdigest())
            except ValueError as exc:
                if str(exc) != f"case 0, after {used} bytes: wrong existing prefix or new bytes":
                    raise
                print(f"Rejected executed {name} mutation at encoded offset {used}")
            else:
                raise ValueError(f"accepted executed {name} mutation")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("elf", type=Path)
    cli.add_argument("--clang", default="clang")
    cli.add_argument("--lld", default="ld.lld")
    cli.add_argument("--qemu", default="qemu-aarch64")
    args = cli.parse_args()
    verify(args.elf, args.clang, args.lld, args.qemu)
