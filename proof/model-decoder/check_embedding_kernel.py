#!/usr/bin/env python3
"""Replay the native Decoder::step call and BF16 conversion cuts in stock HOL Light."""
import sys
from pathlib import Path

from check_decoder import HERE, ROOT, integration
from check_embedding import bind

NAMES = ("CANDIDATE_BF16_STEP_EMBEDDING_CALL", "CANDIDATE_BF16_EMBED_LANE",
         "CANDIDATE_BF16_EMBED_LOOP_1024","CANDIDATE_BF16_EMBED_RETURN",
         "CANDIDATE_BF16_INITIAL_ACTIVATION")


def replay(artifact, tools, work, expected, fetch, timeout):
    digest, _ = bind(artifact, work)
    if digest != expected:
        raise ValueError("selected ELF and requested hash differ")
    native = integration.native
    sources = [HERE / "embedding_call.ml", HERE / "embedding.ml", HERE / "embedding_row.ml", HERE / "embedding_return.ml",
               HERE / "embedding_activation.ml"]
    files = [artifact, Path(sys.executable).resolve(), Path(__file__), HERE / "check_embedding.py",
             HERE / "embedding-layout.json", HERE / "check_decoder.py", HERE / "embedding_paths.py",
             HERE / "check_large_zero.py", HERE / "large_zero.py", HERE / "transition.py", *sources,
             work / "model_step.bin",work / "step_entry.bin",work / "embedding.bin",
             Path(integration.__file__),Path(integration.prepare_reset.__file__),
             Path(native.__file__),Path(native.elf.__file__),Path(native.elf.machine.__file__),
             Path(native.elf.machine.pilot.__file__),Path(native.reuse.__file__),
             ROOT / "proof/crypto-reuse/curves/lock.json"]
    hashes = {str(p): native.sha(p) for p in files}
    result = integration.replay_kernel(tools,work,fetch,timeout,hashes,sources,NAMES,
                                       {"embedding":"ZDR_EMBED_BIN","step_entry":"ZDR_EMBED_STEP_BIN"})
    if any(th.count("ensures arm") != 1 for th in result["theorems"].values()):
        raise ValueError("expected native embedding judgments")
    return {**result,"elf_sha256":digest}


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay,__doc__,ROOT / "target/model-embedding-proof"))
