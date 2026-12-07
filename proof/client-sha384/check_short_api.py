#!/usr/bin/env python3
"""Replay the linked SHA-384 API contracts for messages shorter than one block."""
import json
from pathlib import Path
import sys

import check_final as final

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCES = final.SOURCES + (
    "memcpy_value.ml", "memory_copy.ml", "update.ml", "update_buffer.ml",
    "stream_fit.ml", "stream_append.ml", "short_api.ml",
)
MACHINE = (
    "CLIENT_SHA384_INIT", "CLIENT_SHA384_UPDATE_FITS", "CLIENT_SHA384_FINAL_FIPS_SUFFIX",
    "CLIENT_SHA384_INIT_SHORT_CONTEXT", "CLIENT_SHA384_UPDATE_SHORT_CONTEXT",
    "CLIENT_SHA384_UPDATE_SHORT_CHUNK", "CLIENT_SHA384_FINAL_SHORT_DIGEST",
)
PURE = (
    "SHA384_SHORT_APPEND", "SHA384_CHUNK_JOIN", "SHA384_SHORT_CHUNK_BOUND",
    "SHA384_DIGEST_WORD_OCTETS", "SHA384_DIGEST_OCTETS", "SHA384_READ_OCTETS", "SHA384_DIGEST_BUFFER",
)


def replay(artifact, tools, work, expected, fetch, timeout):
    client, memory, integration, native = final.client, final.memory, final.integration, final.native
    layout = json.loads(client.LAYOUT.read_text())
    client.bind(artifact, work, expected, layout)
    integration.bind_code(artifact, work, expected, memory.LAYOUT)
    proofs = [HERE / name for name in SOURCES]
    inputs = [artifact, Path(sys.executable).resolve(), Path(__file__), Path(final.__file__),
              Path(client.__file__), Path(memory.__file__), client.LAYOUT, *proofs, *work.glob("*.bin"),
              Path(integration.__file__), Path(integration.prepare_reset.__file__), Path(native.__file__),
              Path(native.elf.__file__), Path(native.elf.machine.__file__), Path(native.elf.machine.pilot.__file__),
              Path(native.reuse.__file__), ROOT / "proof/crypto-reuse/curves/lock.json"]
    files = {str(path): native.sha(path) for path in inputs}
    variables = {**client.VARIABLES, "memcpy": "ZDR_CLIENT_MEMCPY", "memset": "ZDR_CLIENT_MEMSET"}
    result = integration.replay_kernel(tools, work, fetch, timeout, files, proofs, MACHINE + PURE, variables)
    for name, statement in result["theorems"].items():
        if statement.count("ensures arm") != int(name in MACHINE):
            raise ValueError(f"Unexpected machine judgment count for {name}")
    result.update(elf_sha256=expected, layout=layout, libc=memory.LAYOUT, maximum_total_bytes=127,
                  shared_entry_return_contracts=True, evp_caller_proved=False,
                  arbitrary_multiblock_proved=False)
    return result


if __name__ == "__main__":
    sys.exit(final.integration.run_cli(replay, __doc__, ROOT / "target/client-sha384-short-api", final.client.CLIENT))
