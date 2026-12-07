#!/usr/bin/env python3
"""Replay the native SHA-384 Init, single Update and Final contracts for every AArch64 input length."""
import json
from pathlib import Path
import sys

import check_bulk as bulk
import check_short_api as short

final = short.final

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCES = tuple(dict.fromkeys(short.SOURCES + bulk.SOURCES + (
    "stream_tail.ml", "message_value.ml", "update_aligned.ml", "message_api.ml",
)))
MACHINE = (
    "CLIENT_SHA384_INIT_SHORT_CONTEXT", "CLIENT_SHA384_UPDATE_FITS", "CLIENT_SHA384_UPDATE_AFTER_BULK",
    "CLIENT_SHA512_HW_BLOCKS", "CLIENT_SHA512_SCALAR_BLOCKS", "CLIENT_SHA512_PUBLIC_BLOCKS",
    "CLIENT_SHA384_FINAL_FIPS_SUFFIX", "CLIENT_SHA384_UPDATE_ALIGNED_BULK",
    "CLIENT_SHA384_INIT_MESSAGE_CONTEXT", "CLIENT_SHA384_UPDATE_ONE_MESSAGE", "CLIENT_SHA384_FINAL_MESSAGE_DIGEST",
)
PURE = (
    "SHA384_UPDATE_SPLIT_INPUT", "SHA384_UPDATE_BLOCK_COUNT", "SHA384_UPDATE_NONOVERLAPPING_SLICE",
    "SHA384_MESSAGE_PARTS", "SHA384_MESSAGE_SPLIT", "SHA384_SHORT_MESSAGE_CONTEXT", "SHA384_READ_MESSAGE_PARTS",
    "SHA384_PADDED_BYTES", "SHA384_DIGEST_BUFFER",
)


def replay(artifact, tools, work, expected, fetch, timeout):
    client, memory, integration, native = final.client, final.memory, final.integration, final.native
    layout = json.loads(client.LAYOUT.read_text())
    client.bind(artifact, work, expected, layout)
    integration.bind_code(artifact, work, expected, memory.LAYOUT)
    proofs = [HERE / name for name in SOURCES]
    inputs = [artifact, Path(sys.executable).resolve(), Path(__file__), Path(short.__file__), Path(final.__file__),
              Path(bulk.__file__), Path(bulk.hardware.__file__),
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
    expected_contexts = {
        "CLIENT_SHA384_INIT_MESSAGE_CONTEXT": (1, 0),
        "CLIENT_SHA384_UPDATE_ONE_MESSAGE": (2, 0),
        "CLIENT_SHA384_FINAL_MESSAGE_DIGEST": (1, 1),
    }
    for name, (contexts, digests) in expected_contexts.items():
        statement = result["theorems"][name]
        if statement.count("sha384_message_context") != contexts or statement.count("sha384_message_digest") != digests:
            raise ValueError(f"Missing shared native context or digest in {name}")
    result.update(elf_sha256=expected, layout=layout, libc=memory.LAYOUT, maximum_single_update_bytes=2**64 - 1,
                  shared_entry_return_contracts=True, evp_caller_proved=False,
                  native_one_update_digest_proved=True, arbitrary_chunking_proved=False)
    return result


if __name__ == "__main__":
    sys.exit(final.integration.run_cli(replay, __doc__, ROOT / "target/client-sha384-one-update", final.client.CLIENT))
