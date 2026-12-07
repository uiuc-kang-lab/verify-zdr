#!/usr/bin/env python3
"""Replay multi-block FIPS compression at the selected ARMv8 SHA-512 function's real entry."""
import importlib.util
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
spec = importlib.util.spec_from_file_location("client_sha384_hardware_profile", HERE / "check.py")
client = importlib.util.module_from_spec(spec)
spec.loader.exec_module(client)
MACHINE = (
    "SHA512_HW_OPEN", "SHA512_HW_LOOP_SETUP", "SHA512_HW_PIPELINED_ROUNDS", "SHA512_HW_FEED_STEP",
    "SHA512_HW_PIPELINED_BODY", "SHA512_HW_INDEXED_BODY", "SHA512_HW_BRANCH", "SHA512_HW_CLOSE",
    "SHA512_HW_PIPELINED_LOOP", "CLIENT_SHA512_HW_BLOCKS",
)
PURE = (
    "SHA512_FIPS_ROUND_CONSTANTS", "SHA512_PACKED_INPUT", "SHA512_BULK_BLOCK_READ",
    "SHA512_BULK_READ_INPUT", "SHA512_FIPS_TABLE_UNCHANGED", "SHA512_PREFETCH_INDEX",
)


def read_word_proofs(source, output):
    # These two pure declarations are shared with the full scalar proof. A
    # hardware-only replay needs their memory semantics without the scalar
    # instruction decoder, 32 round bodies, or 80-round composition.
    text = source.read_text()
    begin = "let sha512_word_at ="
    end = "let SHA512_SCALAR_REGISTER_READS ="
    if text.count(begin) != 1 or text.count(end) != 1:
        raise ValueError("The shared word extraction declarations changed")
    span = text[text.index(begin):text.index(end)]
    if [line.split()[1] for line in span.splitlines() if line.startswith("let ")] != [
        "sha512_word_at", "SHA512_READ_WORD_SLICE",
    ]:
        raise ValueError("Unexpected declarations in the shared word extraction source")
    output.write_text(span)


def replay(artifact, tools, work, expected, fetch, timeout):
    integration, native = client.integration, client.native
    layout = json.loads(client.LAYOUT.read_text())
    client.bind(artifact, work, expected, layout)
    original = HERE / "scalar_body.ml"
    selected = work / "read_word_slice.ml"
    read_word_proofs(original, selected)
    proofs = [HERE / name for name in ("sha384.ml", "hardware.ml", "compression.ml", "block.ml", "constants.ml")]
    proofs.extend([selected, HERE / "final_value.ml", HERE / "bulk_value.ml", HERE / "hardware_prefetch.ml",
                   HERE / "hardware_loop_edges.ml", HERE / "hardware_bulk.ml"])
    inputs = [artifact, Path(sys.executable).resolve(), Path(__file__), Path(client.__file__), client.LAYOUT,
              original, *proofs, *work.glob("*.bin"), Path(integration.__file__),
              Path(integration.prepare_reset.__file__), Path(native.__file__), Path(native.elf.__file__),
              Path(native.elf.machine.__file__), Path(native.elf.machine.pilot.__file__),
              Path(native.reuse.__file__), ROOT / "proof/crypto-reuse/curves/lock.json"]
    files = {str(p): native.sha(p) for p in inputs}
    result = integration.replay_kernel(tools, work, fetch, timeout, files, proofs, MACHINE + PURE, client.VARIABLES)
    for name, statement in result["theorems"].items():
        if statement.count("ensures arm") != int(name in MACHINE):
            raise ValueError(f"Unexpected machine judgment count for {name}")
    result.update(elf_sha256=expected, layout=layout, native_hardware_multiblock_proved=True,
                  native_scalar_multiblock_proved=False, streaming_digest_proved=False,
                  shared_word_projection_sha256=native.sha(selected))
    return result


if __name__ == "__main__":
    sys.exit(client.integration.run_cli(replay, __doc__, ROOT / "target/client-sha384-hardware-bulk", client.CLIENT))
