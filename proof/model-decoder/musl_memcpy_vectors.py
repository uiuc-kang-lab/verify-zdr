#!/usr/bin/env python3
"""Check the complete linked memcpy on every destination nibble and a removed final store."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from snow_open32_vectors import IMAGES, PRIM, build_linked_runner, require
from check_decoder import integration


def corpus(cases):
    commands, expected = bytearray(), bytearray()
    for n, dest, source in cases:
        header = struct.pack("<QQQ", n, dest, source)
        raw = hashlib.shake_256(header).digest(n)
        commands.extend(header + raw)
        expected.extend(b"\xa5" * (16 + dest) + raw + b"\xa5" * (32 - dest) + raw)
    commands.extend(struct.pack("<QQQ", 2**64 - 1, 0, 0))
    return bytes(commands), bytes(expected)


def run(artifact, clang, lld, qemu):
    data = artifact.read_bytes()
    image = hashlib.sha256(data).hexdigest()
    require(image in IMAGES, "unknown service image")
    copy = json.loads(integration.LAYOUT.read_bytes())["memcpy"]
    fixture = (PRIM / "musl_memcpy_vectors.S").read_text()
    sizes = (0, 1, 8, 16, 32, 63, 64, 65, 95, 96, 97, 127, 128, 129, 143, 144,
             145, 191, 192, 193, 207, 208, 209, 255, 256, 257, 16401, 65519, 65535)
    cases = [(n, d, (d * 7 + n) % 16) for n in sizes for d in range(16)]
    commands, expected = corpus(cases)
    with tempfile.TemporaryDirectory() as tmp:
        runner = build_linked_runner(artifact, Path(tmp), clang, lld, {"memcpy": copy}, fixture, image)
        for cpu in ("max", "cortex-a53"):
            actual = subprocess.run([qemu, "-cpu", cpu, runner], input=commands, check=True,
                                    capture_output=True, timeout=120).stdout
            require(actual == expected, "wrong return, source or guarded destination on " + cpu)

    # Rebuild an otherwise byte-identical fixture with its third final STP elided.
    # Pin the altered four bytes, and admit the new hash only in this negative run.
    raw = integration.native.elf._linked_data(data, int(copy["pc"], 16), copy["bytes"], 5)
    require(data.count(raw) == 1, "ambiguous memcpy file offset")
    offset = 384
    require(raw[offset:offset + 4].hex() == "a8243ea9", "unexpected original final store")
    nop = bytes.fromhex("1f2003d5")
    changed = raw[:offset] + nop + raw[offset + 4:]
    modified = data.replace(raw, changed, 1)
    sample, answer = corpus([(257, 0, 7)])
    with tempfile.TemporaryDirectory() as tmp:
        mutant = Path(tmp) / "counterexample.elf"
        mutant.write_bytes(modified)
        entry = copy | {"sha256": hashlib.sha256(changed).hexdigest()}
        runner = build_linked_runner(mutant, Path(tmp), clang, lld, {"memcpy": entry}, fixture,
                                     hashlib.sha256(modified).hexdigest())
        output = subprocess.run([qemu, "-cpu", "max", runner], input=sample, check=True,
                                capture_output=True, timeout=30).stdout
        first_omitted = 16 + 257 - 32
        missing_store = answer[:first_omitted] + b"\xa5" * 16 + answer[first_omitted + 16:]
        require(output == missing_store and output != answer, "wrong bytes after removing the final paired store")
    return {"elf_sha256": image, "cases_per_cpu": len(cases), "cpus": ["max", "cortex-a53"],
            "destination_nibbles": list(range(16)), "lengths": list(sizes),
            "expected_output_sha256": hashlib.sha256(expected).hexdigest(),
            "removed_store_offset": offset, "mutated_output_sha256": hashlib.sha256(output).hexdigest()}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for name, default in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        p.add_argument("--" + name, default=default)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
