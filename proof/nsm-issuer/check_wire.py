#!/usr/bin/env python3
"""Replay the native CBOR header, field-routing and ioctl wire judgments."""
import json
from pathlib import Path
import sys

import importlib.util

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("nsm_wire_issuer", HERE / "check.py")
issuer = importlib.util.module_from_spec(spec)
spec.loader.exec_module(issuer)
NATIVE = issuer.native
THEOREMS = (
    "CANDIDATE_NSM_WIRE_OUTER_MAP", "CANDIDATE_NSM_WIRE_VARIANT_NAME_HEADER",
    "CANDIDATE_NSM_WIRE_VARIANT_NAME_BYTES", "CANDIDATE_NSM_WIRE_INNER_MAP",
    "CANDIDATE_NSM_WIRE_FIELD_HEADER", "CANDIDATE_NSM_WIRE_FIELD_NAME_BYTES",
    "CANDIDATE_NSM_WIRE_ATTESTATION_HEADER", "CANDIDATE_NSM_WIRE_THREE_FIELDS",
    "CANDIDATE_NSM_WIRE_USER_DATA_HEADER", "CANDIDATE_NSM_WIRE_NONCE_HEADER",
    "CANDIDATE_NSM_WIRE_PUBLIC_KEY_HEADER", "CANDIDATE_NSM_SERIALIZED_BINDING_DROP",
    "CANDIDATE_NSM_WIRE_RESPONSE_SHIM", "CANDIDATE_NSM_WIRE_ALLOC_ZEROED",
    "CANDIDATE_NSM_WIRE_AT_SVC",
)


def replay(artifact, tools, work, expected, fetch, timeout):
    layout = json.loads(issuer.LAYOUT.read_text())
    wire_layout = HERE / "wire-layout.json"
    layout.update(json.loads(wire_layout.read_text()))
    sources = [HERE / name for name in ("issuer.ml", "wire_headers.ml", "wire.ml")]
    integration = issuer.integration
    files = [artifact, Path(sys.executable).resolve(), Path(__file__), Path(issuer.__file__),
             issuer.LAYOUT, wire_layout, *sources, Path(integration.__file__),
             Path(integration.prepare_reset.__file__), Path(NATIVE.__file__),
             Path(NATIVE.elf.__file__), Path(NATIVE.elf.machine.__file__),
             Path(NATIVE.elf.machine.pilot.__file__), Path(NATIVE.reuse.__file__),
             issuer.ROOT / "proof/crypto-reuse/curves/lock.json"]
    digests = {str(path): NATIVE.sha(path) for path in files}
    data = integration.bind_code(artifact, work, expected, layout)
    issuer.constants(data)
    digests.update({str(path): NATIVE.sha(path) for path in work.glob("*.bin")})
    variables = {name: "ZDR_" + name.upper() + "_BIN" for name in layout}
    result = integration.replay_kernel(tools, work, fetch, timeout, digests, sources, THEOREMS, variables)
    if any(stmt.count("ensures arm") != 1 for stmt in result["theorems"].values()):
        raise ValueError("expected one machine judgment per native wire theorem")
    result.update(elf_sha256=expected, layout=layout, binding_bytes=32, request_bytes=77,
                  serializer_composed_from_entry=False, device_behavior_proved=False)
    return result


if __name__ == "__main__":
    sys.exit(issuer.integration.run_cli(replay, __doc__, issuer.ROOT / "target/nsm-wire"))
