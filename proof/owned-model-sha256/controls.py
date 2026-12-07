"""Probe each inner image/constant binding after rehashing a one-byte mutant."""
import argparse
import hashlib
import struct
import tempfile
from pathlib import Path
from unittest.mock import patch

import vectors


def file_offset(data, address):
    header, = struct.unpack_from("<Q", data, 32)
    size, count = struct.unpack_from("<HH", data, 54)
    for index in range(count):
        kind, _, offset, va, _, length, _, _ = struct.unpack_from("<II6Q", data, header + index*size)
        if kind == 1 and va <= address < va + length:
            return offset + address - va
    raise ValueError("address outside load image")


def controls(artifact, role):
    image = bytearray(artifact.read_bytes())
    if hashlib.sha256(image).hexdigest() != vectors.IMAGES[role]:
        raise ValueError("wrong positive control")
    sites = {
        "loader": 0xB0BB88, "owned_digest": 0xB07E10+320, "compress256": 0xB4787C+280,
        "memcpy": 0xB8D220+112, "memset": 0xB8D3B0+80, "IV": 0x202D18+31,
    }
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        vectors.bind(artifact, role, work)
        for name, address in sites.items():
            idx = file_offset(image, address)
            image[idx] ^= 1
            mutant = work / "mutant.elf"
            mutant.write_bytes(image)
            with patch.dict(vectors.IMAGES, {role: hashlib.sha256(image).hexdigest()}):
                try:
                    vectors.bind(mutant, role, work)
                except ValueError as exc:
                    if name not in str(exc):
                        raise AssertionError(f"wrong failure for {name}: {exc}") from exc
                else:
                    raise AssertionError(f"{role} accepted the {name} mutation")
            image[idx] ^= 1
    return list(sites)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("candidate", type=Path)
    p.add_argument("framed", type=Path)
    a = p.parse_args()
    for role in vectors.IMAGES:
        print(role, *controls(getattr(a, role), role))
