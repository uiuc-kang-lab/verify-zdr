#!/usr/bin/env python3
"""Check the linked client open receipt, image, native RFC 8439 outcomes and caller binding."""

import argparse
import gzip
import hashlib
import importlib
import json
import re
import sys
import tempfile
from pathlib import Path

from check_decoder import HERE, ROOT
from client_open_vectors import run as vectors
from kv_lifetime_machine import require
from responder_owner_vectors import STATIC

# This directory and the native HOL suite both contain independent checkers.
sys.path.insert(0, str(STATIC))
check = importlib.import_module("check_client_open_crypto")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_receipt(selected, kernel, clang, lld, qemu):
    blob = (
        gzip.decompress(kernel.read_bytes())
        if kernel.suffix == ".gz"
        else kernel.read_bytes()
    )
    text = blob.decode()
    require(text.endswith("SELECTED CLIENT OPEN VERIFIED\n"), "incomplete native proof")
    rows = re.findall(r"^BEGIN (\w+)\n(.*?)\nEND \1$", text, re.MULTILINE | re.DOTALL)
    require(
        [name for name, _ in rows] == [*check.MACHINE, *check.VALUES]
        and all(s.startswith("|- ") for _, s in rows),
        "expected unique closed theorems in order",
    )
    check.validate(dict(rows))
    layout = {
        k: v for f in check.LAYOUTS for k, v in json.loads(f.read_bytes()).items()
    }
    group = check.WRITER
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        image = group.integration.bind_code(
            selected, work, group.initial.client.IMAGE, layout
        )
        const = check.constants(image, layout)
        # The decoder, caller continuation and exact prior QEMU pairs are pinned in #229.
        second = json.loads((HERE / "client-second-evidence.json").read_bytes())
        require(
            second["client_elf"] == digest(image),
            "the prior caller used another selected client",
        )
        files = {
            p.resolve()
            for p in (
                *check.inputs(),
                *check.LAYOUTS,
                *(STATIC / n for n in check.LOCAL),
                HERE / "client-open-kernel.log.gz",
                HERE / "client-second-evidence.json",
                HERE / "client_second_machine.py",
                HERE / "client_open_vectors.S",
                HERE / "client_open_vectors.py",
                Path(__file__),
            )
        }
        all_sources = [STATIC / p for p in check.sources(work)]
        files.update(p.resolve() for p in all_sources if p.is_relative_to(ROOT))
        generated = {
            p.name: digest(p.read_bytes()) for p in all_sources if p.parent == work
        }
        runtime = work / "runtime"
        runtime.mkdir()
        runs = vectors(selected, runtime, clang, lld, qemu)
        return {
            "selected_elf_sha256": digest(image),
            "verified_symbols": layout,
            "verified_constants": const,
            "kernel_transcript_sha256": digest(blob),
            "theorem_statement_sha256": {n: digest(s.encode()) for n, s in rows},
            "source_sha256": {
                str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in sorted(files)
            },
            "generated_articles_sha256": generated,
            "vectors_by_qemu_profile": runs,
        }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("selected_client", type=Path)
    parser.add_argument(
        "--kernel", type=Path, default=HERE / "client-open-kernel.log.gz"
    )
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    print(
        json.dumps(
            check_receipt(
                args.selected_client.resolve(),
                args.kernel,
                args.clang,
                args.lld,
                args.qemu,
            ),
            indent=2,
        )
    )
