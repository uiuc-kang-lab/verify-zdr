#!/usr/bin/env python3
"""Replay the linked large memset SIMD iteration and final stores in stock ARM HOL."""
import sys
from pathlib import Path

from check_decoder import HERE, ROOT, bound, integration

NAMES = ("CANDIDATE_LARGE_ZERO_SIMD_ITERATION", "CANDIDATE_LARGE_ZERO_TAIL")


def replay(artifact, tools, work, expected, fetch, timeout):
    digest, _, _ = bound(artifact, work)
    if digest != expected:
        raise ValueError("unexpected service ELF")
    code = (work / "memset.bin").read_bytes()
    if code[208:220] != code[248:260]:
        raise ValueError("ZVA and SIMD tail stores differ")
    native = integration.native
    files = [artifact, Path(sys.executable).resolve(), Path(__file__), HERE / "check_decoder.py",
             HERE / "layout.json", HERE / "large_zero.ml", work / "memset.bin", integration.LAYOUT,
             Path(integration.__file__), Path(integration.prepare_reset.__file__), Path(native.__file__),
             Path(native.elf.__file__), Path(native.elf.machine.__file__),
             Path(native.elf.machine.pilot.__file__), Path(native.reuse.__file__),
             ROOT / "proof/crypto-reuse/curves/lock.json"]
    hashes = {str(p): native.sha(p) for p in files}
    result = integration.replay_kernel(tools, work, fetch, timeout, hashes,
                                      [HERE / "large_zero.ml"], NAMES, {"memset": "ZDR_LARGE_MEMSET_BIN"})
    if any(th.count("ensures arm") != 1 for th in result["theorems"].values()):
        raise ValueError("expected a native judgment at each SIMD cutpoint")
    result.update(elf_sha256=digest, selected_memset_pc="0xb8d3b0")
    return result


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, ROOT / "target/model-large-zero"))
