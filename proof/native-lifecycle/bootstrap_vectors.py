#!/usr/bin/env python3
"""Run the original controller and hardening function together in Linux guests."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from check_bootstrap import HERE, ROOT, LIFECYCLE_RECEIPT
from embedding_vectors import build_linked_runner
from owned_loader_vectors import LAYOUT as LOADER


def run(elf, clang, lld, qemu):
    record = json.loads((ROOT / LIFECYCLE_RECEIPT).read_bytes())
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in record["elf_sha256"].values():
        raise ValueError("unrecognized service")
    if Path("/dev/nsm").exists():
        raise ValueError("fixture requires a Linux guest without an NSM device")

    def exercise(argv, expected_status):
        got = subprocess.run(
            [qemu, "-cpu", "max", *argv], input=b"", capture_output=True, timeout=8
        )
        if got.returncode != expected_status or got.stdout or got.stderr:
            raise ValueError(
                f"{argv} returned {got.returncode}, expected {expected_status} and empty output"
            )

    exercise([elf], 1)
    spec = dict(record["each_image"]["symbols"]["controller"])
    spec["bytes"] = spec.pop("size")
    prefix, sep, _ = (HERE / "harden_fixture.S").read_text().partition("fixture_main:")
    if not sep:
        raise ValueError("missing shared musl bootstrap")
    with tempfile.TemporaryDirectory() as d:
        runner = build_linked_runner(
            elf,
            Path(d),
            clang,
            lld,
            {"controller": spec, "libc_start_main": LOADER["libc_start_main"]},
            prefix + (HERE / "bootstrap_fixture.S").read_text(),
            digest,
        )
        for mode in range(4):
            exercise([runner, str(mode)], 0)
    return {
        "elf_sha256": digest,
        "whole_service_exit": 1,
        "successful_harden_failed_nsm": 19,
        "failure_before_nsm": ["open_EMFILE", "dup1_EBADF", "dup2_EBADF"],
        "external_output_bytes": 0,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path, nargs="+")
    for n, default in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        p.add_argument("--" + n, default=default)
    a = p.parse_args()
    print(json.dumps([run(f, a.clang, a.lld, a.qemu) for f in a.elf], indent=2))
