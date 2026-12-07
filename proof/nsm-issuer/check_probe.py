#!/usr/bin/env python3
"""Check both linked service device opens and the attestation descriptor handoff."""

import argparse
import hashlib
import json
import struct
from pathlib import Path

from check_request import HERE, IMAGES, bind, file_offset, issuer
from probe_execution import Probe, reply_guard
from probe_handoff import RequestAtWorker, handoff

ROOT = HERE.parents[1]
PREDECESSORS = {
    "proof/native-lifecycle/bootstrap-evidence.json": "d1ea7c4a54bd17c5f38a54866dc41ab9636756c1c2b88900a03994713167157b",
    "proof/machine/lifecycle/receipt.json": "eda0e21ed91290c9bc506e1e89fa58273541ac0bb395fff8f152aa1045c7a3da",
    "proof/nsm-issuer/request-evidence.json": "a7098e7532d2c25354bc7ad78078b98a7d891a9074d38fc8ec65c2233c4663cd",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    old = {}
    for path, expected in PREDECESSORS.items():
        if digest(ROOT / path) != expected:
            raise ValueError("unexpected predecessor: " + path)
        old[path] = json.loads((ROOT / path).read_bytes())
    boot, controller, request = old.values()
    for label, identity in zip(("original", "framed"), IMAGES, strict=True):
        if (
            boot["images"][label]["elf_sha256"],
            controller["elf_sha256"][label],
            request["profiles"][label]["elf_sha256"],
        ) != (identity,) * 3:
            raise ValueError("different predecessor ELF")
    bound = {
        **controller["sources"],
        **{
            str((HERE / k).relative_to(ROOT)): v
            for k, v in request["inputs_sha256"].items()
        },
    }
    bound["tee/vendor/aws-nitro-enclaves-nsm-api/src/driver/mod.rs"] = (
        "5ae78019f309b0ca7c1472d12f21943271a6caad91f5e8ddc8e4c4e40dcdbaa6"
    )
    bound["proof/model-decoder/accepted_socket_machine.py"] = (
        "e165b641f4ab49ee427c1c78ecc8088c2ca7150ab610257487b20ad07b8a22f2"
    )
    for path, expected in bound.items():
        if digest(ROOT / path) != expected:
            raise ValueError("changed checked dependency: " + path)
    return bound


# Mutate the in-memory executable after binding. Require the indicated semantic
# diagnostic from the proof rather than rejection by the ELF identity check.
MUTATIONS = [
    (
        "strictly-more-than-three-PCRs",
        0xB13788,
        0x71000D1F,
        0x7100111F,
        "wrong Describe reply decision",
        "guard",
    ),
    # The concrete descriptor witness 37 fits in a byte. Only the solver can
    # reject this truncation for another valid Linux descriptor.
    (
        "truncate-fd-to-eight-bits",
        0xB137AC,
        0x2A1403F3,
        0x12001E93,
        "unproved Nsm::open unpoisoned returned fd",
        False,
    ),
    ("device-path", 0x202DEB, b"v", b"x", "device path byte", False),
    ("wrong-open-mode", 0xB143CC, 0x52802029, 0x52800029, "openat flags", False),
    (
        "fcntl-replaces-fd",
        0xB86B40,
        0xAA0303E0,
        0x2A1F03E0,
        "nsm_init returns openat fd",
        False,
    ),
    ("wrong-Describe-wire", 0x5EF686, b"D", b"d", "DescribeNSM wire byte", False),
    ("ioctl-code", 0xB14030, 0x72B80401, 0x72B80421, "ioctl command", False),
    (
        "zero-returned-fd",
        0xB137AC,
        0x2A1403F3,
        0x2A1F03F3,
        "Nsm::open unpoisoned returned fd",
        False,
    ),
    (
        "wrong-worker-fd",
        0xB0CAA8,
        0xB9004BE9,
        0xB9004BEA,
        "worker saved descriptor",
        False,
    ),
    ("worker-poisoned", 0xB0CAAC, 0x390133E8, 0x390133EA, "worker saved poison", False),
    ("worker-wrong-borrow", 0xB0D374, 0x910123E2, 0x910133E2, "incorrect x2", True),
    (
        "protocol-swaps-borrow",
        0xB057CC,
        0xA90423F4,
        0xA90423E9,
        "wrong handle stored",
        True,
    ),
    ("server-reads-noise-slot", 0xB0E770, 0xF94002A0, 0xF94006A0, "incorrect x0", True),
    (
        "overlap-binding-with-output",
        0xB0E774,
        0x910883E1,
        0x911023E1,
        "incorrect x1",
        True,
    ),
    (
        "primitive-overwrites-borrow",
        0xB08100,
        0xF900041F,
        0xF900001F,
        "Noise adapter damages",
        True,
    ),
]


def controls(image):
    out = {}
    for name, pc, before, after, reason, caller in MUTATIONS:
        if isinstance(before, int):
            before, after = struct.pack("<I", before), struct.pack("<I", after)
        offset = file_offset(image, pc)
        if image[offset : offset + len(before)] != before:
            raise ValueError("mutation baseline differs: " + name)
        changed = bytearray(image)
        changed[offset : offset + len(after)] = after
        try:
            if caller == "guard":
                reply_guard(bytes(changed), 4)
            elif caller:
                handoff(bytes(changed), issuer.integration.native.elf)
            else:
                Probe(bytes(changed)).run_probe()
        except ValueError as exc:
            if reason not in str(exc):
                raise ValueError(f"{name} rejected by unrelated check: {exc}") from exc
            out[name] = {"pc": hex(pc), "failed_obligation": reason}
        else:
            raise ValueError("mutation survived: " + name)
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("original", type=Path)
    p.add_argument("framed", type=Path)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    bound = sources()
    results = []
    for path, expected in zip((args.original, args.framed), IMAGES, strict=True):
        image, identity = bind(path)
        if identity != expected:
            raise ValueError("wrong service ELF")
        rows = {
            f"{route}.{'debug' if debug else 'quiet'}": Probe(image).run_probe(i, debug)
            for i, route in enumerate(("direct", "cancellable", "other-cancellable"))
            for debug in (False, True)
        }
        attestation = RequestAtWorker(image).run()
        results.append(
            {
                "device_open": rows,
                "describe_return_guards": [reply_guard(image, i) for i in range(5)],
                "caller_handoff": handoff(image, issuer.integration.native.elf),
                "attestation_at_worker": attestation,
                "controls": controls(image),
            }
        )
    if results[0] != results[1]:
        raise ValueError("two ELF results disagree")
    receipt = {
        "schema": 1,
        "elf_sha256": dict(zip(("original", "framed"), IMAGES, strict=True)),
        "predecessors": PREDECESSORS,
        "checked_sources": bound,
        "each_image": results[0],
    }
    receipt["checker_sha256"] = {
        p: digest(HERE / p)
        for p in ("check_probe.py", "probe_execution.py", "probe_handoff.py")
    }
    payload = json.dumps(receipt, sort_keys=True, indent=2) + "\n"
    if args.output:
        args.output.write_text(payload)
    else:
        print(payload, end="")


if __name__ == "__main__":
    main()
