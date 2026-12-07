#!/usr/bin/env python3
"""Run the published two-token fixture on the independently bound scratch-clear image."""

import argparse
import json
from pathlib import Path
import sys
from importlib.util import module_from_spec, spec_from_file_location


HERE = Path(__file__).resolve().parent
DIRECT = HERE.parent / "direct-kv"
sys.path.insert(0, str(DIRECT))


def run(elf, weights, clang, lld, qemu, cpus):
    spec = spec_from_file_location("scratch_clear_fixture", DIRECT / "step_vectors.py")
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    # The private fixture instance reads this candidate's ELF binding.
    module.HERE = HERE
    return module.run(elf, weights, clang, lld, qemu, cpus)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("weights", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    parser.add_argument(
        "--cpu", nargs="+", choices=["max", "cortex-a53"], default=["max", "cortex-a53"]
    )
    args = parser.parse_args()
    print(
        json.dumps(
            run(args.elf, args.weights, args.clang, args.lld, args.qemu, args.cpu),
            indent=2,
        )
    )
