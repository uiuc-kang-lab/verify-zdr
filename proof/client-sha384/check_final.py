#!/usr/bin/env python3
"""Replay the linked Linux ARM64 client's complete SHA384_Final theorem."""
import importlib.util
import json
from pathlib import Path
import sys

import check_memory as memory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
spec = importlib.util.spec_from_file_location("client_sha384_profile", HERE / "check.py")
client = importlib.util.module_from_spec(spec)
spec.loader.exec_module(client)
integration = client.integration
native = integration.native

SOURCES = (
    "sha384.ml", "hardware.ml", "compression.ml", "block.ml", "constants.ml",
    "scalar.ml", "scalar_exit.ml", "scalar_entry.ml", "scalar_spills.ml", "scalar_abi.ml",
    "scalar_body.ml", "scalar_block.ml", "dispatch_block.ml", "padding.ml",
    "memory_entry.ml", "memory_zero.ml", "memory_zero_medium.ml",
    "final_value.ml", "final_padding.ml", "final_output.ml", "final_bytes.ml", "final_complete.ml",
)
PURE = (
    "SHA512_FIPS_ROUND_CONSTANTS", "SHA512_PACKED_INPUT", "SHA384_PAD_MARKED_VALUE",
    "SHA384_FINAL_BLOCK_VALUE", "SHA384_PUBLIC_TABLE", "SHA384_PADDING_LENGTH",
    "SHA384_PADDED_BYTES", "SHA384_REFERENCE_FINAL",
)
MACHINE = (
    "CLIENT_MEMSET_BOUNDED_ZERO", "CLIENT_SHA512_HW_ONE_BLOCK", "CLIENT_SHA512_SCALAR_ONE_BLOCK",
    "CLIENT_SHA512_PUBLIC_ONE_BLOCK", "SHA384_FINAL_MARKED_PREFIX", "SHA384_FINAL_SECOND_ZERO",
    "SHA384_FINAL_TRAILER_BLOCK", "SHA384_FINAL_FIRST_COMPRESS", "SHA384_FINAL_HASH_RETURN",
    "CLIENT_SHA384_FINAL_BUFFERED", "CLIENT_SHA384_FINAL", "CLIENT_SHA384_FINAL_FIPS_SUFFIX",
)


def replay(artifact, tools, work, expected, fetch, timeout):
    layout = json.loads(client.LAYOUT.read_text())
    client.bind(artifact, work, expected, layout)
    integration.bind_code(artifact, work, expected, memory.LAYOUT)
    proofs = [HERE / name for name in SOURCES]
    inputs = [artifact, Path(sys.executable).resolve(), Path(__file__), Path(client.__file__),
              Path(memory.__file__), client.LAYOUT, *proofs, *work.glob("*.bin"),
              Path(integration.__file__), Path(integration.prepare_reset.__file__), Path(native.__file__),
              Path(native.elf.__file__), Path(native.elf.machine.__file__), Path(native.elf.machine.pilot.__file__),
              Path(native.reuse.__file__), ROOT / "proof/crypto-reuse/curves/lock.json"]
    files = {str(path): native.sha(path) for path in inputs}
    variables = {**client.VARIABLES, "memcpy": "ZDR_CLIENT_MEMCPY", "memset": "ZDR_CLIENT_MEMSET"}
    record = integration.replay_kernel(tools, work, fetch, timeout, files, proofs, PURE + MACHINE, variables)
    for name, statement in record["theorems"].items():
        if statement.count("ensures arm") != int(name in MACHINE):
            raise ValueError(f"Unexpected machine judgment count for {name}")
    record.update(elf_sha256=expected, layout=layout, libc=memory.LAYOUT,
                  native_sha384_final_proved=True, fips_pending_suffix_proved=True,
                  streaming_update_proved=False, bulk_multiblock_proved=False)
    return record


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, ROOT / "target/client-sha384-final", client.CLIENT))
