#!/usr/bin/env python3
"""Replay the linked Rust SHA-384 adapter and the stock-model EVP method and update edges."""
import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
spec = importlib.util.spec_from_file_location("client_sha384_evp_profile", HERE / "check.py")
client = importlib.util.module_from_spec(spec)
spec.loader.exec_module(client)
NAMES = {"nitro": "nitro_hash384", "rust_md": "rust_sha384", "md": "EVP_sha384",
         "evp_init": "EVP_DigestInit_ex", "evp_update": "EVP_DigestUpdate"}
THEOREMS = (
    "CLIENT_SHA384_RUST_METHOD", "CLIENT_SHA384_EVP_METHOD", "CLIENT_SHA384_EVP_DIGEST_INIT",
    "CLIENT_SHA384_EVP_UPDATE_EMPTY", "CLIENT_SHA384_EVP_UPDATE_PROVIDER_TARGET",
    "CLIENT_NITRO_HASH_METHOD_CALL", "CLIENT_NITRO_HASH_ROUTINE_CALL",
    "CLIENT_NITRO_HASH_ACCEPT", "CLIENT_NITRO_HASH_WRONG_LENGTH",
)


def bind_descriptor(data):
    address, size = 0x598570, 248
    symbols = [s for s in client.native.elf._symbol_locations(data) if s["symbol"] == "sha384_md"]
    if len(symbols) != 1 or (symbols[0]["address"], symbols[0]["size"]) != (address, size):
        raise ValueError("Unexpected linked sha384_md symbol")
    descriptor = client.native.elf._linked_data(data, address, size, 6, relro=True)
    digest = hashlib.sha256(descriptor).hexdigest()
    if digest != "4bf9803e072d154e7399ca877988b927a8867bb85d92fd8d53fc712cb396981b":
        raise ValueError("Unexpected linked SHA-384 EVP_MD descriptor")
    nid, key_nid, output = struct.unpack_from("<III", descriptor)
    block = struct.unpack_from("<I", descriptor, 72)[0]
    if (nid, key_nid, output, block) != (673, 669, 48, 128):
        raise ValueError("Unexpected digest identity, output or block length")
    return dict(sha256=digest, address=hex(address), bytes=size, digest_nid=nid,
                associated_key_nid=key_nid, digest_bytes=output, block_bytes=block)


def replay(artifact, tools, work, expected, fetch, timeout):
    integration, native = client.integration, client.native
    selection = HERE / "evidence-adapter.json"
    historical = json.loads(selection.read_text())
    if historical["elf_sha256"] != expected:
        raise ValueError("The recorded adapter and supplied artifact use different ELF identities")
    entries = {name: historical["native_entrypoints"][key] for name, key in NAMES.items()}
    data = integration.bind_code(artifact, work, expected, entries)
    descriptor = bind_descriptor(data)
    if int.from_bytes((work / "evp_update.bin").read_bytes()[64:68], "little") != 0xD61F0060:
        raise ValueError("Unexpected indirect EVP_DigestUpdate BR X3")
    proofs = [HERE / name for name in ("adapter_images.ml", "evp_edges.ml", "adapter_result.ml")]
    inputs = [artifact, Path(sys.executable).resolve(), Path(__file__), Path(client.__file__), selection,
              *proofs, *work.glob("*.bin"), Path(integration.__file__), Path(integration.prepare_reset.__file__),
              Path(native.__file__), Path(native.elf.__file__), Path(native.elf.machine.__file__),
              Path(native.elf.machine.pilot.__file__), Path(native.reuse.__file__), ROOT / "proof/crypto-reuse/curves/lock.json"]
    files = {str(path): native.sha(path) for path in inputs}
    variables = {name: "ZDR_CLIENT_" + name.upper() for name in entries}
    result = integration.replay_kernel(tools, work, fetch, timeout, files, proofs, THEOREMS, variables)
    if any(statement.count("ensures arm") != 1 for statement in result["theorems"].values()):
        raise ValueError("Expected a single machine execution judgment per root")
    result.update(elf_sha256=expected, selected_entries=entries, legacy_descriptor=descriptor,
                  rust_success_result_proved=True, update_provider_target_proved=True,
                  indirect_branch_executed_in_model=False, dynamic_provider_lookup_proved=False)
    return result


if __name__ == "__main__":
    sys.exit(client.integration.run_cli(replay, __doc__, ROOT / "target/client-sha384-evp-edges", client.CLIENT))
