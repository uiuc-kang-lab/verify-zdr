"""Restore the retained unsigned service ELF on any platform with Python and XZ support."""
import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "nitro-service.xz"
ARCHIVE_SHA256 = "c302cfb1e1a812fa687d94e3f4dfb7c1df6307fe993e6a00a38deedf2bce16f3"
RECEIPT = HERE.parent / "padded-cancellation-observer/rebuilt-machine-evidence.json"
RECEIPT_SHA256 = "ab40b981d77a91235653ea80169cecc0daad0704446ff9685ce6c1ae4b742ea2"


def restore(output, archive=ARCHIVE):
    receipt = RECEIPT.read_bytes()
    if hashlib.sha256(receipt).hexdigest() != RECEIPT_SHA256:
        raise ValueError("successor selection receipt digest mismatch")
    expected = json.loads(receipt)["observed_elf"]
    compressed = archive.read_bytes()
    if hashlib.sha256(compressed).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("successor archive digest mismatch")
    data = lzma.decompress(compressed, format=lzma.FORMAT_XZ)
    if len(data) != expected["bytes"] or hashlib.sha256(data).hexdigest() != expected["sha256"]:
        raise ValueError("restored ELF differs from the selected successor")
    # Hard-link a complete file into place, including if two restores race.
    with tempfile.NamedTemporaryFile(dir=output.parent) as staged:
        staged.write(data)
        staged.flush()
        os.fchmod(staged.fileno(), 0o755)
        os.link(staged.name, output)
    return expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new ELF path in an existing directory")
    args = parser.parse_args()
    try:
        identity = restore(args.output)
    except (ValueError, OSError, lzma.LZMAError) as error:
        sys.exit(str(error))
    print(f"{identity['sha256']}  {args.output}")
