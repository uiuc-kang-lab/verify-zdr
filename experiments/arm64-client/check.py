#!/usr/bin/env python3
"""Check the static ARM64 Nitro client and the linked OpenSSL call sites in its profile."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "static-sha256"))
from check_service_profile import headers

PROFILE = Path(__file__).with_name("profiles.json")
NATIVE = (
    "BN_bin2bn", "EC_GROUP_new_by_curve_name", "EC_POINT_oct2point", "EC_POINT_is_on_curve",
    "EC_KEY_check_key", "ECDSA_do_verify", "ossl_ecdsa_simple_verify_sig", "EC_POINT_mul",
    "SHA384_Init", "SHA384_Update", "SHA512_Update", "SHA384_Final", "SHA512_Final", "sha512_block_data_order",
    "sha512_block_armv8",
)
RUST = {
    "nitro_verify_signature": ("NativeVerifier", "16verify_signature"),
    "nitro_hash384": ("NativeVerifier", "7hash384"),
    "openssl_verify": ("openssl5ecdsa", "EcdsaSigRef6verify"),
}
CALLS = (("nitro_verify_signature", "openssl_verify"), ("openssl_verify", "ECDSA_do_verify"),
         ("SHA384_Update", "sha512_block_data_order"), ("SHA512_Update", "sha512_block_data_order"), ("SHA384_Final", "SHA512_Final"))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inspect(artifact, data):
    table = headers(data)
    if any(kind == 3 for kind, *_ in table):
        raise ValueError("external ELF interpreter")
    dynamic = subprocess.check_output(["readelf", "-dW", artifact], text=True)
    if "(NEEDED)" in dynamic:
        raise ValueError("external shared library")
    executable = []
    for kind, flags, offset, address, _, size, memory, _ in table:
        if kind == 1 and flags & 1:
            if size > memory or offset + size > len(data):
                raise ValueError("invalid executable segment")
            executable.append((address, data[offset:offset + size]))
    output = subprocess.check_output(["readelf", "-Ws", artifact], text=True)
    found = {}
    for line in output.splitlines():
        fields = line.split()
        if len(fields) != 8 or fields[3] != "FUNC" or fields[6] == "UND":
            continue
        name = fields[7]
        labels = [label for label, parts in RUST.items() if all(part in name for part in parts)]
        if name in NATIVE:
            labels.append(name)
        for label in labels:
            if label in found:
                raise ValueError(f"ambiguous symbol {label}")
            address, size = int(fields[1], 16), int(fields[2], 0)
            pieces = [image[address-base:address-base+size] for base, image in executable
                      if size and base <= address and address + size <= base + len(image)]
            if len(pieces) != 1 or address % 4 or size % 4:
                raise ValueError(f"invalid instruction range for {label}")
            found[label] = (name, address, pieces[0])
    missing = (set(NATIVE) | set(RUST)) - found.keys()
    if missing:
        raise ValueError(f"missing function symbols {sorted(missing)}")
    edges = []
    for caller, callee in CALLS:
        _, pc, code = found[caller]
        target = found[callee][1]
        sites = []
        for offset, (word,) in enumerate(struct.iter_unpack("<I", code)):
            if word >> 26 not in (0b000101, 0b100101):
                continue
            immediate = word & 0x3ffffff
            if immediate & 0x2000000:
                immediate -= 0x4000000
            site = pc + 4 * offset
            if site + 4 * immediate == target:
                sites.append({"pc": hex(site), "opcode": "BL" if word >> 31 else "B"})
        if not sites:
            raise ValueError(f"missing direct branch from {caller} to {callee}")
        edges.append(dict(caller=caller, callee=callee, sites=sites))
    return dict(sha256=digest(data), bytes=len(data), entry=hex(struct.unpack_from("<Q", data, 24)[0]),
                executable=[dict(address=hex(a), bytes=len(b), sha256=digest(b)) for a,b in executable],
                functions={label:dict(symbol=n, pc=hex(a), bytes=len(b), sha256=digest(b))
                           for label,(n,a,b) in sorted(found.items())}, direct_branches=edges)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--qemu", help="also run the client with no arguments under this qemu-aarch64")
    args = parser.parse_args()
    profiles = json.loads(PROFILE.read_text())["builds"]
    data = args.elf.read_bytes()
    expected = next((p for p in profiles if p["elf"]["sha256"] == digest(data)), None)
    if expected is None or inspect(args.elf, data) != expected["elf"]:
        raise SystemExit("Client bytes or linked call sites differ from the recorded profile")
    if args.qemu:
        result = subprocess.run([args.qemu, str(args.elf.resolve())], capture_output=True)
        if (result.returncode, result.stdout, result.stderr) != (1, b"", b"nitro-client: request failed\n"):
            raise SystemExit("Unexpected client command-line result")
    print(expected["source_revision"], expected["elf"]["sha256"])


if __name__ == "__main__":
    main()
