#!/usr/bin/env python3
"""Prove the native CBOR payload writer's 32-to-64-byte allocation path."""
import json
from pathlib import Path
import sys

import check_writer as writer

HERE, ROOT = writer.HERE, writer.ROOT
integration, native = writer.integration, writer.native
NAMES = (
    "CANDIDATE_NSM_PAYLOAD_GROW_REQUEST", "CANDIDATE_NSM_REALLOC_DISPATCH",
    "CANDIDATE_NSM_PAYLOAD_GROW_TO_LIBC", "CANDIDATE_NSM_GROW_COMMIT",
    "CANDIDATE_NSM_GROWN_PAYLOAD_COMMITTED", "CANDIDATE_NSM_GROW_FAILURE",
)


def growth_layout():
    existing = writer.writer_layout()
    layout = {name: existing[name] for name in ("nsm_write_all", "memcpy", "nsm_reserve")}
    layout.update(json.loads((HERE / "growth-layout.json").read_text()))
    return layout


def bind_growth(artifact, work, expected, layout):
    integration.bind_code(artifact, work, expected, layout)
    reserve = layout["nsm_reserve"]
    finish = layout["nsm_finish_grow"]
    if int(reserve["pc"], 16) + reserve["bytes"] != int(finish["pc"], 16):
        raise ValueError("The reserve and finish_grow code regions must be adjacent")
    combined = (work / "nsm_reserve.bin").read_bytes() + (work / "nsm_finish_grow.bin").read_bytes()
    (work / "nsm_reserve_finish.bin").write_bytes(combined)


def replay(artifact, tools, work, expected, fetch, timeout):
    layout = growth_layout()
    proof = HERE / "growth.ml"
    files = [
        artifact, Path(sys.executable).resolve(), Path(__file__), Path(writer.__file__),
        HERE / "growth-layout.json", HERE / "writer-layout.json", HERE / "layout.json",
        integration.LAYOUT, proof, Path(integration.__file__),
        Path(integration.prepare_reset.__file__), Path(native.__file__),
        Path(native.elf.__file__), Path(native.elf.machine.__file__),
        Path(native.elf.machine.pilot.__file__), Path(native.reuse.__file__),
        ROOT / "proof/crypto-reuse/curves/lock.json",
    ]
    digests = {str(path): native.sha(path) for path in files}
    bind_growth(artifact, work, expected, layout)
    digests.update({str(path): native.sha(path) for path in work.glob("*.bin")})
    inputs = ("nsm_reserve_finish", "nsm_write_all", "memcpy",
              "rust_realloc", "rust_global_realloc", "libc_realloc")
    variables = {name: "ZDR_GROW_" + name.upper() + "_BIN" for name in inputs}
    result = integration.replay_kernel(tools, work, fetch, timeout, digests, [proof], NAMES, variables)
    if any(th.count("ensures arm") != 1 for th in result["theorems"].values()):
        raise ValueError("Expected one machine judgment per theorem")
    result.update(elf_sha256=expected, layout=layout,
                  used_before=26, append_bytes=32, old_capacity=32, new_capacity=64,
                  allocator_refinement_proved=False)
    return result


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, ROOT / "target/nsm-growth"))
