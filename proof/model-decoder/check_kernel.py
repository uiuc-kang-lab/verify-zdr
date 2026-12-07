#!/usr/bin/env python3
"""Replay the native ARM judgments for the selected BF16 decoder constructor."""
import sys
from pathlib import Path

from check_decoder import HERE, ROOT, bound, integration

NAMES = (
    "CANDIDATE_BF16_WEIGHT_ERROR", "CANDIDATE_BF16_CONTEXT_ERROR",
    "CANDIDATE_BF16_CACHE_ERROR", "CANDIDATE_BF16_VALIDATED",
    "CANDIDATE_BF16_CACHE_CLEAR_CALL", "CANDIDATE_BF16_ACTIVATION_CLEAR_CALL",
    "CANDIDATE_BF16_DESCRIPTOR_RETURN", "CANDIDATE_BF16_SERVICE_CALL",
)


def replay(artifact, tools, work, expected, fetch, timeout):
    digest, _, literal = bound(artifact, work)
    if digest != expected:
        raise ValueError("selected ELF and requested hash differ")
    native = integration.native
    files = [artifact, Path(sys.executable).resolve(), Path(__file__), HERE / "check_decoder.py",
             HERE / "layout.json", HERE / "decoder.ml", HERE / "caller.ml",
             work / "decoder.bin", work / "decoder_call.bin", work / "session.bin",
             work / "memset.bin", integration.LAYOUT, Path(integration.__file__),
             Path(integration.prepare_reset.__file__), Path(native.__file__),
             Path(native.elf.__file__), Path(native.elf.machine.__file__),
             Path(native.elf.machine.pilot.__file__), Path(native.reuse.__file__),
             ROOT / "proof/crypto-reuse/curves/lock.json"]
    hashes = {str(p): native.sha(p) for p in files}
    result = integration.replay_kernel(tools, work, fetch, timeout, hashes,
                                      [HERE / "decoder.ml", HERE / "caller.ml"], NAMES,
                                      {"decoder": "ZDR_DECODER_BIN", "decoder_call": "ZDR_DECODER_CALL_BIN"})
    if any(th.count("ensures arm") != 1 for th in result["theorems"].values()):
        raise ValueError("expected one native judgment for every constructor cut")
    result.update(elf_sha256=digest, literal=literal.hex(), memset_body_proved=False)
    return result


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, ROOT / "target/model-decoder-proof"))
