"""Replace only the customer ramdisk of the pinned Nitro bootstrap image."""
import argparse
import struct
import sys
import zlib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from image import BASE, a, eif, recipe


def build(reference, probe, output):
    if a.record(reference)["sha256"] != BASE:
        raise ValueError("wrong reference image")
    with reference.open("rb") as stream:
        header = bytearray(stream.read(eif.HEADER_SIZE))
        pos = eif.HEADER_PREFIX.size
        offsets = eif.SECTION_TABLE.unpack_from(header, pos)
        sizes = list(eif.SECTION_TABLE.unpack_from(header, pos+eif.SECTION_TABLE.size))
        prefix = stream.read(offsets[4]-len(header))
    entries = [("rootfs", 0o040755, b"")]
    entries.extend(("rootfs/"+name, 0o040755, b"") for name in recipe["MOUNTS"])
    entries.extend([("rootfs/service", 0o100755, probe.read_bytes()),
                    ("cmd", 0o100644, a.eif_payloads.COMMAND), ("env", 0o100644, b"")])
    archive = b"".join(a.newc(entries))
    sizes[4] = len(archive)
    eif.SECTION_TABLE.pack_into(header, pos+eif.SECTION_TABLE.size, *sizes)
    payload = prefix + eif.SECTION.pack(eif.RAMDISK, 0, len(archive)) + archive
    struct.pack_into(">I", header, len(header)-4, zlib.crc32(payload, zlib.crc32(header[:-4])))
    output.write_bytes(header+payload)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("reference", "probe", "output"):
        cli.add_argument(name, type=Path)
    args = cli.parse_args()
    build(args.reference, args.probe, args.output)
