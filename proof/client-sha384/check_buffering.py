#!/usr/bin/env python3
"""Replay the pinned ARM64 SHA384_Update byte-buffer contracts and its linked memcpy."""
import json
from pathlib import Path
import sys

import check_memory as memory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
integration = memory.integration
native = integration.native
PROFILE = HERE / "layout.json"
MACHINE = (
    "CANDIDATE_MEMCPY_BOUNDED_COPY", "CLIENT_MEMCPY_BOUNDED_COPY", "CLIENT_SHA384_UPDATE_LENGTH_BUFFER",
    "SHA384_UPDATE_BUFFER_COPY_CALL", "SHA384_UPDATE_BUFFER_COUNT_RETURN", "CLIENT_SHA384_UPDATE_FITS",
    "CLIENT_SHA384_UPDATE_FILL_BLOCK", "CLIENT_SHA384_UPDATE_AFTER_BULK",
)


def replay(artifact, tools, work, expected, fetch, timeout):
    layout = {**memory.LAYOUT, "update": json.loads(PROFILE.read_text())["update"]}
    integration.bind_code(artifact, work, expected, layout)
    proofs = [HERE / "memory_entry.ml", HERE / "update.ml", HERE / "update_buffer.ml",
              HERE / "memcpy_value.ml", HERE / "memory_copy.ml",
              HERE / "stream_fit.ml", HERE / "stream_append.ml", HERE / "stream_fill.ml", HERE / "stream_tail.ml"]
    inputs = [artifact, Path(sys.executable).resolve(), Path(__file__), Path(memory.__file__), PROFILE,
              *proofs, *work.glob("*.bin"), Path(integration.__file__), Path(integration.prepare_reset.__file__),
              Path(native.__file__), Path(native.elf.__file__), Path(native.elf.machine.__file__),
              Path(native.elf.machine.pilot.__file__), Path(native.reuse.__file__),
              ROOT / "proof/crypto-reuse/curves/lock.json"]
    files = {str(path): native.sha(path) for path in inputs}
    variables = {"update": "ZDR_CLIENT_SHA384_UPDATE", "memcpy": "ZDR_CLIENT_MEMCPY", "memset": "ZDR_CLIENT_MEMSET"}
    result = integration.replay_kernel(tools, work, fetch, timeout, files, proofs,
                                       MACHINE + ("SHA384_UPDATE_APPEND_BYTES",), variables)
    for name, statement in result["theorems"].items():
        if statement.count("ensures arm") != int(name in MACHINE):
            raise ValueError(f"Unexpected machine judgment count for {name}")
    result.update(elf_sha256=expected, layout=layout, noncompressing_update_proved=True,
                  completed_pending_input_proved=True, residual_copy_proved=True,
                  arbitrary_update_proved=False, streaming_digest_proved=False)
    return result


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, ROOT / "target/client-sha384-buffering", memory.CLIENT))
