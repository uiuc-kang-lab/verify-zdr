#!/usr/bin/env python3
"""Replay EVP_DigestUpdate through its genuine terminal register-indirect branch."""
import importlib.util
import hashlib
import json
import struct
from pathlib import Path
import sys

import check_evp_edges as edges

HERE, ROOT = edges.HERE, edges.ROOT
spec = importlib.util.spec_from_file_location("sha384_br_only_model", ROOT / "experiments/static-sha256/arm_model.py")
model = importlib.util.module_from_spec(spec)
spec.loader.exec_module(model)
model.PATCH = HERE / "branch-model/register-branch.patch"
model.LOCK = HERE / "branch-model/lock.json"
MACHINE = ("CLIENT_SHA384_EVP_UPDATE_PROVIDER_TARGET", "CLIENT_SHA384_EVP_BR", "CLIENT_SHA384_EVP_UPDATE_PROVIDER_CALL",
           "SHA384_PROVIDER_REGISTRATION")
PURE = ("SHA384_BR_DECODINGS", "SHA384_BR_DECODE_BOUNDARIES")


def replay(artifact, tools, work, expected, fetch, timeout):
    client = edges.client
    integration, native = client.integration, client.native
    selection = HERE / "evidence-adapter.json"
    historical = json.loads(selection.read_text())
    if historical["elf_sha256"] != expected:
        raise ValueError("The recorded adapter and supplied artifact use different ELF identities")
    entries = {key: historical["native_entrypoints"][value] for key, value in edges.NAMES.items()}
    entries["construct"] = historical["native_entrypoints"]["evp_md_from_algorithm"]
    data = integration.bind_code(artifact, work, expected, entries)
    descriptor = edges.bind_descriptor(data)
    constructor = (work / "construct.bin").read_bytes()
    selected = constructor[0x94:0x218]
    if len(selected) != 388 or selected[0x44:0x48] != struct.pack("<I", 0xD61F0180):
        raise ValueError("Unexpected provider selector and register-indirect jump")
    (work / "construct_callbacks.bin").write_bytes(selected)
    layout = json.loads(client.LAYOUT.read_text())
    callbacks = client.check_provider(data, native.elf._symbol_locations(data), layout)
    expected_rows = [(1,0x4A2628),(3,0x45D360),(4,0x4A265C),(6,0x4A26C0),(7,0x4A26D4),
                (15,0x4A2758),(8,0x4A279C),(11,0x512114),(2,0x4A27AC),(0,0)]
    table = native.elf._linked_data(data, 0x5CC260, 160, 6, relro=True)
    jumps = native.elf._linked_data(data, 0x2F2358, 16, 4)
    if list(struct.iter_unpack("<QQ", table)) != expected_rows or jumps.hex() != "7b0a20361a462b31264115104b3c0050":
        raise ValueError("Unexpected provider registration, terminator or read-only jump table")
    proofs = [HERE / filename for filename in ("adapter_images.ml", "evp_edges.ml", "evp_branch.ml",
                                               "registration_images.ml", "registration.ml")]
    inputs = [artifact, Path(sys.executable).resolve(), Path(__file__), Path(edges.__file__), Path(client.__file__),
              selection, client.LAYOUT, *proofs, *work.glob("*.bin"), model.PATCH, model.LOCK, Path(model.__file__),
              Path(integration.__file__), Path(integration.prepare_reset.__file__), Path(native.__file__),
              Path(native.elf.__file__), Path(native.elf.machine.__file__), Path(native.elf.machine.pilot.__file__),
              Path(native.reuse.__file__), ROOT / "proof/crypto-reuse/curves/lock.json"]
    files = {str(path): native.sha(path) for path in inputs}
    variables = {name: "ZDR_CLIENT_" + name.upper() for name in entries}
    variables["construct_callbacks"] = "ZDR_CLIENT_CONSTRUCT_CALLBACKS"
    result = integration.replay_kernel(tools, work, fetch, timeout, files, proofs, MACHINE + PURE, variables, model=model)
    for name, statement in result["theorems"].items():
        if statement.count("ensures arm") != int(name in MACHINE):
            raise ValueError(f"Unexpected machine judgment count for {name}")
    result.update(elf_sha256=expected, legacy_descriptor=descriptor, arm_model=json.loads(model.LOCK.read_text()),
                  provider_table=callbacks, jump_table_sha256=hashlib.sha256(jumps).hexdigest(),
                  registration_loop_proved=True, indirect_branch_executed_in_model=True, dynamic_provider_lookup_proved=False)
    return result


if __name__ == "__main__":
    sys.exit(edges.client.integration.run_cli(replay, __doc__, ROOT / "target/client-sha384-evp-branch", edges.client.CLIENT))
