#!/usr/bin/env python3
"""Verify raw first-ioctl DescribeNSM responses on both selected service ELFs."""

import argparse
import json
import shutil
import struct
import sys
from importlib.metadata import version
from itertools import product
from pathlib import Path

import check_probe
import describe_vectors
from describe_reply import Describe
from request_execution import Counterexample
from response_loops import WIPE_HEADS, errno_returns, wipe_step

HERE = check_probe.HERE
ROOT = check_probe.ROOT
RECEIPTS = {
    "probe-evidence.json": "5f37f2f6fe7aef12620e7cba98a326a54343edaf13cc0a074a1442c7d572573c",
    "response-evidence.json": "c23628f6a5f230d59ec3d0e31c1e59c373f47f128a536999a6372224d4069802",
}
ARTICLES = (
    "check_describe.py",
    "describe_reply.py",
    "describe_vectors.py",
    "describe_fixture.S",
)


def sources():
    bound = check_probe.sources()
    for path, identity in RECEIPTS.items():
        if check_probe.digest(HERE / path) != identity:
            raise ValueError("changed pre-existing evidence: " + path)
    probe, response = (json.loads((HERE / path).read_bytes()) for path in RECEIPTS)
    bound.update(
        {
            str((HERE / p).relative_to(ROOT)): d
            for p, d in probe["checker_sha256"].items()
        }
    )
    bound.update(response["source_inputs_sha256"])
    for p, d in bound.items():
        if check_probe.digest(ROOT / p) != d:
            raise ValueError("source differs from its accepted record: " + p)
    return response["tools_sha256"]


def profiles():
    rows = {}
    for n in (8, 39):
        for maximum in (3, 32, 256):
            for keys in ((), (0, 1, 2)):
                rows[f"ascii{n}.max{maximum}.keys{len(keys)}"] = (
                    {"module_length": n, "max_pcrs": maximum, "locked": keys},
                    0,
                    False,
                )
    common = {"module_length": 39, "max_pcrs": 32, "locked": (0, 1, 2)}
    rows["ascii36.max32.keys3"] = (common | {"module_length": 36}, 0, False)
    rows["sample-length.full-leaf"] = (common | {"locked": tuple(range(11))}, 0, False)
    for mode in range(3):
        for debug in (False, True):
            if mode or debug:
                rows[f"ordinary.open-path{mode}.debug{int(debug)}"] = (
                    common,
                    mode,
                    debug,
                )
    for widths in product(range(3), repeat=3):
        if widths == (0, 0, 0):
            continue  # Covered by the ordinary inline-version profile.
        witnesses = tuple((1, 32, 256)[width] for width in widths)
        label = "versions-" + "".join(map(str, widths))
        rows[label] = (common | {"versions": witnesses}, 0, False)
    for label, options in (
        ("too-few-pcrs", {"max_pcrs": 2}),
        ("empty-module", {"module_length": 0, "locked": ()}),
        ("sha256", {"digest": "SHA256"}),
        ("sha512", {"digest": "SHA512"}),
    ):
        rows["reject-" + label] = (common | options, 0, False)
    return rows


# After the ELF is bound, alter one word and require its intended semantic failure.
# Mutating the whole final version/max word also changes ignored padding, but it
# must already fail the live (and independently symbolic) version projection.
MUTATIONS = (
    (
        "lose-owned-module-pointer",
        0xB14140,
        0xA90062BB,
        0xA9007EBB,
        "actual owned String header",
    ),
    ("lose-owned-set-root", 0xB14144, 0xA90172B7, 0xA9017EB7, "PCR set root"),
    ("erase-returned-fields", 0xB14150, 0xF9001EA8, 0xF9001EBF, "returned version"),
    ("free-request-as-response", 0xB14184, 0xAA1603E0, 0xAA1403E0, "released buffer"),
    (
        "exclude-three-pcrs",
        0xB13788,
        0x71000D1F,
        0x7100111F,
        "valid decoded fields rejected",
    ),
    ("permit-only-four-or-more", 0xB13788, 0x71000D1F, 0x7100111F, "unproved next PC"),
    ("close-descriptor-zero", 0xB13828, 0x2A1403E0, 0x2A1F03E0, "close opened fd"),
    (
        "return-success-on-rejection",
        0xB13830,
        0xAA1303E0,
        0xAA1F03E0,
        "returned rejection error",
    ),
    ("write-loop-counter", 0xB14164, 0x38296ADF, 0x38296AC8, "wipe value"),
)


def controls(image):
    results = {}
    for name, pc, before, after, reason in MUTATIONS:
        offset = check_probe.file_offset(image, pc)
        if struct.unpack_from("<I", image, offset)[0] != before:
            raise ValueError("unexpected native mutation baseline: " + name)
        changed = bytearray(image)
        struct.pack_into("<I", changed, offset, after)
        try:
            if name == "write-loop-counter":
                wipe_step(bytes(changed), WIPE_HEADS[0])
            else:
                # The 17-PCR witness follows the unchanged success path. The
                # solver can select three to disprove its branch obligation.
                maximum = 17 if name == "permit-only-four-or-more" else 3
                if name in ("close-descriptor-zero", "return-success-on-rejection"):
                    maximum = 2
                Describe(
                    bytes(changed), max_pcrs=maximum, locked=(0, 1, 2)
                ).run_describe()
        except Counterexample as exc:
            if reason not in str(exc):
                raise ValueError(f"{name}: unexpected failure {exc}") from exc
        else:
            raise ValueError("accepted semantic mutation: " + name)
        results[name] = {"pc": hex(pc), "failed_obligation": reason}
    return results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("original", type=Path)
    p.add_argument("framed", type=Path)
    p.add_argument("--output", type=Path)
    for flag, default in (
        ("clang", "clang"),
        ("lld", "ld.lld"),
        ("qemu", "qemu-aarch64"),
    ):
        p.add_argument("--" + flag, default=default)
    args = p.parse_args()
    expected_tools = sources()
    versions = {k: version(k) for k in ("triton-library", "capstone")}
    if versions != {"triton-library": "1.0.0rc4", "capstone": "5.0.6"}:
        raise ValueError("different machine check runtime")
    paths = {"clang": args.clang, "rust-lld": args.lld, "qemu-aarch64": args.qemu}
    tools = {
        k: check_probe.digest(Path(shutil.which(path) or path))
        for k, path in paths.items()
    }
    if tools != expected_tools:
        raise ValueError("different native fixture toolchain")
    rows = []
    for path, expected in zip(
        (args.original, args.framed), check_probe.IMAGES, strict=True
    ):
        image, identity = check_probe.bind(path)
        if identity != expected:
            raise ValueError("wrong service role")
        for head in WIPE_HEADS:
            wipe_step(image, head)
        errno_returns(image)
        machine = {}
        for label, (fields, mode, debug) in profiles().items():
            machine[label] = Describe(image, **fields).run_describe(mode, debug)
            print(identity[:12], label, file=sys.stderr, flush=True)
        rows.append(
            {
                "machine": machine,
                "controls": controls(image),
                "qemu": describe_vectors.run(
                    path, identity, args.clang, args.lld, args.qemu
                ),
            }
        )
    if rows[0] != rows[1]:
        raise ValueError("service profiles disagree")
    data = {
        "schema": 1,
        "elf_sha256": dict(
            zip(("original", "framed"), check_probe.IMAGES, strict=True)
        ),
        "predecessor_receipts": RECEIPTS,
        "checker_sha256": {p: check_probe.digest(HERE / p) for p in ARTICLES},
        "versions": versions,
        "tools_sha256": tools,
        "each_image": rows[0],
    }
    payload = json.dumps(data, sort_keys=True, indent=2) + "\n"
    if args.output:
        args.output.write_text(payload)
    else:
        print(payload, end="")


if __name__ == "__main__":
    main()
