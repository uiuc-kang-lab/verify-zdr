#!/usr/bin/env python3
"""Replay the full linked multi-block SHA-512 dispatcher on both the scalar and hardware paths."""
import json
from pathlib import Path
import sys

import check_hardware_bulk as hardware

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCES = (
    "sha384.ml", "hardware.ml", "compression.ml", "block.ml", "constants.ml",
    "scalar.ml", "scalar_exit.ml", "scalar_entry.ml", "scalar_spills.ml", "scalar_abi.ml",
    "scalar_body.ml", "scalar_block.ml", "dispatch_block.ml", "final_value.ml",
    "bulk_value.ml", "hardware_prefetch.ml", "hardware_loop_edges.ml", "hardware_bulk.ml",
    "scalar_loop_edges.ml", "scalar_bulk.ml", "dispatch_bulk.ml",
)
MACHINE = hardware.MACHINE + (
    "SHA512_SCALAR_OPEN_SAVED", "SHA512_SCALAR_RELOAD", "CLIENT_SHA512_SCALAR_80_ROUNDS",
    "SHA512_SCALAR_FEED_STEP", "SHA512_SCALAR_ITERATION", "SHA512_SCALAR_INDEXED_BODY",
    "SHA512_SCALAR_BACK", "SHA512_SCALAR_CLOSE_RESTORED", "SHA512_SCALAR_BLOCK_LOOP",
    "CLIENT_SHA512_SCALAR_BLOCKS", "CLIENT_SHA512_PUBLIC_BLOCKS",
)
PURE = hardware.PURE + ("SHA512_BULK_ADDRESS_EQ", "SHA512_SCALAR_STREAM_LIMIT")


def replay(artifact, tools, work, expected, fetch, timeout):
    client = hardware.client
    integration, native = client.integration, client.native
    layout = json.loads(client.LAYOUT.read_text())
    client.bind(artifact, work, expected, layout)
    proofs = [HERE / name for name in SOURCES]
    inputs = [artifact, Path(sys.executable).resolve(), Path(__file__), Path(hardware.__file__), Path(client.__file__),
              client.LAYOUT, *proofs, *work.glob("*.bin"), Path(integration.__file__),
              Path(integration.prepare_reset.__file__), Path(native.__file__), Path(native.elf.__file__),
              Path(native.elf.machine.__file__), Path(native.elf.machine.pilot.__file__),
              Path(native.reuse.__file__), ROOT / "proof/crypto-reuse/curves/lock.json"]
    files = {str(p): native.sha(p) for p in inputs}
    result = integration.replay_kernel(tools, work, fetch, timeout, files, proofs, MACHINE + PURE, client.VARIABLES)
    for name, statement in result["theorems"].items():
        if statement.count("ensures arm") != int(name in MACHINE):
            raise ValueError(f"Unexpected machine judgment count for {name}")
    result.update(elf_sha256=expected, layout=layout, native_hardware_multiblock_proved=True,
                  native_scalar_multiblock_proved=True, public_multiblock_proved=True, streaming_digest_proved=False)
    return result


if __name__ == "__main__":
    sys.exit(hardware.client.integration.run_cli(replay, __doc__, ROOT / "target/client-sha384-public-bulk", hardware.client.CLIENT))
