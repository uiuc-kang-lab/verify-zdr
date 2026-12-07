#!/usr/bin/env python3
"""Check the linked proof ELF and a rebuilt release service against one stripped executable."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

HERE = Path(__file__).resolve().parent
PROFILE = HERE / "service-profile.json"
FRAMED_SHA256 = "bc5501603489a5a48edd4fdd35f311cba4daddb3b575761260cb615e80343b3c"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def headers(data):
    if len(data) < 64 or data[:7] != b"\x7fELF\x02\x01\x01" or struct.unpack_from("<HH", data, 16) != (2, 183):
        raise ValueError("expected a little-endian AArch64 executable")
    offset, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    if stride != 56 or not count or offset + stride * count > len(data):
        raise ValueError("invalid program header table")
    return list(struct.iter_unpack("<IIQQQQQQ", data[offset:offset + stride * count]))


def loaded_images(linked, stripped):
    table = headers(linked)
    if table != headers(stripped):
        raise ValueError("stripping changed the program headers")
    ranges = []
    for kind, flags, offset, address, _, length, memory, _ in table:
        if kind != 1:
            continue
        if length > memory or offset + length > min(len(linked), len(stripped)):
            raise ValueError("invalid file-backed load range")
        a = bytearray(linked[offset:offset + length])
        b = stripped[offset:offset + length]
        if offset == 0:
            # ELF64 e_shoff, e_shnum and e_shstrndx describe the discarded symbol tables.
            for lo, hi in ((40, 48), (60, 64)):
                a[lo:hi] = b[lo:hi]
        if a != b:
            raise ValueError(f"stripping changed loaded bytes at {address:#x}")
        ranges.append(dict(address=hex(address), flags=flags, file_bytes=length, memory_bytes=memory,
                           stripped_sha256=digest(b)))
    return ranges


def check_framing_locations(original, candidate):
    source = b"boundary/src/effects.rs"
    table = headers(original)
    expected = bytearray(original)
    records = []
    for offset, old, new, column in ((0x98bcc0, 255, 321, 59), (0x98bcd8, 224, 290, 81),
                                     (0x98bcf0, 213, 279, 50)):
        address, length, line, col = struct.unpack_from("<QQII", original, offset)
        files = [file + address - va for kind, flags, file, va, _, size, _, _ in table
                 if kind == 1 and flags == 4 and va <= address and address + length <= va + size]
        in_data = any(kind == 1 and flags == 6 and file <= offset and offset + 24 <= file + size
                      for kind, flags, file, _, _, size, _, _ in table)
        if (not in_data or len(files) != 1 or length != len(source) or
                original[files[0]:files[0] + length] != source or (line, col) != (old, column)):
            raise ValueError("original Rust location does not match the framed revision")
        struct.pack_into("<I", expected, offset + 16, new)
        records.append(dict(file_offset=hex(offset), source=source.decode(), column=column,
                            original_line=old, candidate_line=new))
    if expected != candidate:
        raise ValueError("framed ELF differs outside the three recorded line substitutions")
    return records


def check(reference, candidate, objcopy, output, framing_revision=False):
    profile = json.loads(PROFILE.read_text())
    reference_bytes = reference.read_bytes()
    if digest(reference_bytes) != profile["reference_elf_sha256"]:
        raise ValueError("wrong original proof ELF")
    reports = {}
    for label, path in (("reference", reference), ("candidate", candidate)):
        linked = reference_bytes if label == "reference" else path.read_bytes()
        dest = output / (label + "-stripped.elf")
        subprocess.run([objcopy, "--strip-all", path, dest], check=True)
        stripped = dest.read_bytes()
        expected = FRAMED_SHA256 if framing_revision and label == "candidate" else profile["stripped_elf_sha256"]
        if digest(stripped) != expected:
            raise ValueError(f"{label} stripped ELF differs from the pinned release profile")
        reports[label] = dict(linked_sha256=digest(linked), loads=loaded_images(linked, stripped))
    original = (output / "reference-stripped.elf").read_bytes()
    rebuilt = (output / "candidate-stripped.elf").read_bytes()
    if framing_revision:
        return dict(reference=reports["reference"], candidate=reports["candidate"],
                    stripped_sha256=FRAMED_SHA256, reference_stripped_sha256=digest(original),
                    locations=check_framing_locations(original, rebuilt), whole_application_proved=False)
    if original != rebuilt:
        raise ValueError("stripped executables differ")
    return dict(reference=reports["reference"], candidate=reports["candidate"],
                stripped_sha256=profile["stripped_elf_sha256"], whole_application_proved=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--objcopy", required=True)
    parser.add_argument("--output", type=Path, required=True, help="new directory for stripped ELFs and receipt")
    parser.add_argument("--framing-revision", action="store_true", help="check the separately pinned received-frame build")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    report = check(args.reference, args.candidate, args.objcopy, args.output, args.framing_revision)
    (args.output / "binding.json").write_text(json.dumps(report, indent=2) + "\n")
    print(report["stripped_sha256"])


if __name__ == "__main__":
    main()
