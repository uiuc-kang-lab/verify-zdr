#!/usr/bin/env python3
"""Run the public checkpoint chat and its post-return owned-buffer checks on the cleared ELF."""

import argparse
import hashlib
import json
import tempfile
from pathlib import Path
from types import FunctionType

from check_writes import HERE, require

# isort: split
import chat_checkpoint
from check_numerical import DECODER


def run(elf, weights, cpu, clang, lld, qemu):
    layout = json.loads((HERE / "layout.json").read_text())
    current = json.loads((HERE / "session-layout.json").read_text())
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest == layout["sha256"], "different scratch-clear image")
    with tempfile.TemporaryDirectory() as directory:
        d = Path(directory)
        (d / "layout.json").write_text(
            json.dumps({"decoder": layout["entries"]["decoder"]})
        )
        (d / "kv-lifetime-layout.json").write_text(
            json.dumps({"chat_bounded": current["chat_bounded"]})
        )
        original = (DECODER / "chat_checkpoint.S").read_text()
        cut = "    bl chat_bounded\n"
        require(original.count(cut) == 1, "missing public chat continuation")
        (d / "chat_checkpoint.S").write_text(
            original.replace(cut, cut + (HERE / "session_scratch_check.S").read_text())
        )
        # Reuse the complete fixture and its independent expected results.
        # The guest also checks the scoped scratch at the original chat LR.
        fn = chat_checkpoint.run
        bound = FunctionType(
            fn.__code__, {**fn.__globals__, "HERE": d, "IMAGES": {digest}}, fn.__name__
        )
        result = bound(elf, weights, cpu, clang, lld, qemu)
        result["first_chat_return_checked_zero_bytes"] = 344
        result["first_chat_return_checked_public_constant_words"] = 2
        return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("weights", type=Path)
    p.add_argument("--cpu", default="max", choices=("max", "cortex-a53"))
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.weights, a.cpu, a.clang, a.lld, a.qemu), indent=2))
