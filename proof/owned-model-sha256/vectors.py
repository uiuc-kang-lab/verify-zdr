"""Execute the original digest wrapper at its linked address on both selected images."""
import argparse
import hashlib
import json
import os
import random
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "experiments/static-sha256"))
from check_primitive_vectors import build_linked_runner
from check_integration import bind_code, native

IMAGES = {
    "candidate": "dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d",
    "framed": "d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded",
}
IV = bytes.fromhex("67e6096a85ae67bb72f36e3c3af54fa57f520e518c68059babd9831f19cde05b")


def bind(elf, role, work):
    entries = json.loads((HERE / "layout.json").read_text())
    entries["owned_digest"]["symbol"] = entries["owned_digest"].pop("symbols")[role]
    data = bind_code(elf, work, IMAGES[role], entries)
    if native.elf._linked_data(data, 0x202D18, 32, 4) != IV:
        raise ValueError("wrong SHA-256 IV at the wrapper's ADRP/ADD target")
    if native.elf._linked_data(data, 0xB0BB88, 4, 5) != struct.pack("<I", 0x97FFF0A2):
        raise ValueError("wrong loader BL to the digest wrapper")
    return entries


def execute(qemu, runner, stream, offset, size):
    return subprocess.run(
        [qemu, "-cpu", "cortex-a53", runner], pass_fds=(stream.fileno(),),
        input=struct.pack("<3Q", stream.fileno(), offset, size),
        capture_output=True, check=True, timeout=300,
    ).stdout


def check(args):
    rng = random.Random(0x256)
    data = rng.randbytes(8192)
    cases = [(n % 17, n) for n in range(193)] + [(11, 4095), (12, 4096), (13, 4097)]
    rows = {}
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        fixture = work / "input"
        fixture.write_bytes(data)
        with fixture.open("rb") as sample, args.weights.open("rb") as weights:
            expected = json.loads((ROOT / "assurance/evidence/encrypted-model-linux-2026-11-28.json").read_text())["packed_weights"]
            if os.fstat(weights.fileno()).st_size != expected["bytes"] or hashlib.file_digest(weights, "sha256").hexdigest() != expected["sha256"]:
                raise ValueError("wrong production weights")
            for role, digest in IMAGES.items():
                dest = work / role
                dest.mkdir()
                elf = getattr(args, role)
                entries = bind(elf, role, dest)
                runner = build_linked_runner(elf, dest, args.clang, args.lld, entries, (HERE / "vectors.S").read_text(), digest)
                for offset, n in cases:
                    if execute(args.qemu, runner, sample, offset, n) != hashlib.sha256(data[offset:offset+n]).digest():
                        raise ValueError(f"{role} failed offset {offset}, length {n}")
                actual = execute(args.qemu, runner, weights, 0, expected["bytes"]).hex()
                if actual != expected["sha256"]:
                    raise ValueError(f"{role} returned incorrect production digest")
                rows[role] = {"elf_sha256": digest, "short_cases": len(cases), "production_sha256": actual,
                              "production_bytes": expected["bytes"]}
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("candidate", "framed", "weights"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    print(json.dumps(check(parser.parse_args()), indent=2))
