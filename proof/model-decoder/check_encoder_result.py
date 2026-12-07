#!/usr/bin/env python3
"""Replay the original chat and encoder callers, including the workspace memcpy's exact value and frame."""

import argparse
import json
from pathlib import Path

from check_decoder import ROOT
from encoder_result_machine import run as caller_checks
from encoder_workspace_copy import run as copy_check
from kv_lifetime_machine import require


def combine(caller, copy):
    require(
        caller["elf_sha256"] == copy["elf_sha256"],
        "workspace copy and caller use different images",
    )
    machine = caller["common_machine_results"]
    transfer = copy["common_copy_results"]
    require(
        machine["workspace"]["workspace_copy"] == "unsat"
        and transfer["symbol"]["pc"] == "0xb8d220"
        and (transfer["dst_offset"], transfer["src_offset"], transfer["bytes"])
        == (0x10368, 0x21458, 0x11050),
        "different constructor and workspace copy",
    )
    return {
        "elf_sha256": caller["elf_sha256"],
        "common_machine_results": machine | {"workspace_memcpy": transfer},
    }


def run(elf, solver):
    return combine(caller_checks(elf, solver), copy_check(elf))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("elf", type=Path)
    ap.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    o = ap.parse_args()
    print(json.dumps(run(o.elf, o.solver.resolve()), indent=2))
