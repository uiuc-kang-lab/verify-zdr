"""Execute the linked service worker's post-read receipt decision on selected images."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from check_decoder import HERE, IMAGES, ROOT, integration
from embedding_vectors import build_linked_runner

OWNED_LAYOUT = ROOT / "proof/owned-model-sha256/layout.json"
SAME = {"pc": "0xb07f74", "bytes": 40, "symbol": "_RNvCsbx7qpnpzxB3_17confined_boundary11same_digest",
        "sha256": "cb1097e06bc2d22cae7dffc86efb5b115ee8b1a1d60b7240f6bf6fa240c6584c"}
# The original exit instructions are included in these image bindings.
SUFFIX = {0xb05d78: (52, "5d6db32a40859a5ad4ced076a6313457be241bf998289fe88477ba37f7416da3"),
          0xb05de8: (8, "107bb1475e172f3280ba68aa72c5b3997a16a3c7bc5f316da4445efb884f87ff")}
EXITS = {0xb05da8: (0x9400012c, 4), 0xb05dec: (0x17ffffd3, 8)}
MIN_BODY, MAX_BODY = 26, 61466


def executable_offset(image, address):
    phoff, = struct.unpack_from("<Q", image, 32)
    size, count = struct.unpack_from("<HH", image, 54)
    for i in range(count):
        kind, flags, off, va, _, length, _, _ = struct.unpack_from("<II6Q", image, phoff + i * size)
        if kind == 1 and flags == 5 and va <= address <= va + length - 4:
            return off + address - va
    raise ValueError(f"no executable file-backed instruction at {address:#x}")


def observe_exits(guest):
    # build_linked_runner first verifies every loaded service byte. Change
    # exactly two transfers in its temporary copy, both after the decision.
    data = bytearray(guest.read_bytes())
    entry, = struct.unpack_from("<Q", data, 24)
    for pc, (original, stub_offset) in EXITS.items():
        off = executable_offset(data, pc)
        if struct.unpack_from("<I", data, off)[0] != original:
            raise ValueError(f"unexpected original cleanup transfer at {pc:#x}")
        stub = entry + stub_offset
        stub_insn, = struct.unpack_from("<I", data, executable_offset(data, stub))
        distance = stub - pc
        if stub_insn >> 26 != 0b000101 or distance % 4 or not -(1 << 27) <= distance < 1 << 27:
            raise ValueError(f"invalid fixture observation branch at {stub:#x}")
        struct.pack_into("<I", data, off, 0x14000000 | ((distance // 4) & 0x3ffffff))
    guest.write_bytes(data)
    return {hex(pc): hex(entry + offset) for pc, (_, offset) in EXITS.items()}


def cases():
    # Both short and near-capacity families exercise every SHA-256 tail residue.
    lengths = sorted({*range(MIN_BODY, MIN_BODY + 64), *range(MAX_BODY - 63, MAX_BODY + 1),
                      127, 128, 129, 4095, 4096, 4097})
    samples = [(n, 32, None) for n in lengths]
    samples.extend((MAX_BODY - i, 32, i) for i in range(32))
    samples.extend((65, n, None) for n in (0, 1, 31, 33, 2**64 - 1))
    wire = bytearray(struct.pack("<Q", len(samples)))
    expected = bytearray()
    for i, (n, reported, mismatch) in enumerate(samples):
        body = hashlib.shake_256(b"service receipt" + struct.pack("<II", i, n)).digest(n)
        digest = hashlib.sha256(body).digest()
        supplied = bytearray(digest)
        if mismatch is not None:
            supplied[mismatch] ^= 1 << (mismatch % 8)
        wire.extend(struct.pack("<QQ", n, reported) + supplied + body)
        expected.extend(digest)
        expected.append(255 if reported == 32 and mismatch is None else 4)
    coverage = {"worker_cases": len(samples), "accepted": len(lengths),
                "short_and_near_capacity_residues_each": 64, "mismatching_receipt_byte_positions": 32,
                "invalid_reported_lengths": 5, "input_sha256": hashlib.sha256(wire).hexdigest()}
    return wire, expected, coverage


def run(elf, clang, lld, qemu):
    elf = Path(elf)
    image = elf.read_bytes()
    digest = hashlib.sha256(image).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service ELF")
    for pc, (size, expected) in SUFFIX.items():
        actual = integration.native.elf._linked_data(image, pc, size, 5)
        if hashlib.sha256(actual).hexdigest() != expected:
            raise ValueError(f"worker suffix differs at {pc:#x}")
    entries = json.loads(OWNED_LAYOUT.read_text())
    owned = entries["owned_digest"]
    owned["symbol"] = owned.pop("symbols")["candidate" if digest == IMAGES[0] else "framed"]
    with tempfile.TemporaryDirectory() as tmp:
        guest = build_linked_runner(elf, Path(tmp), clang, lld, {"owned_digest": owned, "same_digest": SAME},
                                    (HERE / "service_receipt_vectors.S").read_text(), digest)
        exits = observe_exits(guest)
        data, expected, coverage = cases()
        profiles = {}
        for cpu in ("max", "cortex-a53"):
            result = subprocess.run([qemu, "-cpu", cpu, guest], input=data, capture_output=True, timeout=120)
            if result.returncode or result.stdout != expected:
                differing = next((i // 33 for i, (a, b) in enumerate(zip(result.stdout, expected)) if a != b), None)
                raise ValueError(f"{cpu}: exit {result.returncode}, got {len(result.stdout)} bytes, "
                                 f"expected {len(expected)}, first differing case {differing}, {result.stderr!r}")
            profiles[cpu] = {**coverage, "native_results_sha256": hashlib.sha256(result.stdout).hexdigest()}
    return {"elf_sha256": digest, "entry": "0xb05d78", "observed_exit_redirections": exits, "profiles": profiles}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    for flag, tool in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        parser.add_argument("--" + flag, default=tool)
    args = parser.parse_args()
    print(json.dumps(run(args.elf, args.clang, args.lld, args.qemu), indent=2, sort_keys=True))
