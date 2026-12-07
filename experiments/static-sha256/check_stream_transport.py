#!/usr/bin/env python3
"""Replay the linked ChaCha20 wrapper's cache and partial-block transport proofs."""
from pathlib import Path
import sys

import check_stream_model as model


SOURCES = (*model.SOURCES, *(model.HERE / name for name in (
    "stream_bytes.ml", "stream_cached_prefix.ml", "chacha_stream_tail.ml",
)))
MACHINE = (*model.MACHINE, "CANDIDATE_CHACHA20_STREAM_CACHE_ENTRY_BOUNDED",
           "CANDIDATE_CHACHA20_CACHED_TO_BULK", "CANDIDATE_CHACHA20_CACHED_TO_CURSOR",
           "CANDIDATE_CHACHA20_STREAM_TAIL")


def replay(artifact, tools, work, expected, fetch, timeout):
    return model.replay_suite(artifact, tools, work, expected, fetch, timeout,
                              sources=SOURCES, machine=MACHINE, values=model.VALUES,
                              extra_inputs=(Path(__file__),))


if __name__ == "__main__":
    sys.exit(model.primitives.integration.run_cli(
        replay, __doc__, model.primitives.ROOT / "target/static-stream-transport"))
