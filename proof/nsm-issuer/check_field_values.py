#!/usr/bin/env python3
"""Replay full native compact CBOR writes, the last request field, and its return to the driver."""
import json
from pathlib import Path
import sys

import check_wire as wire
import check_writer as writer

HERE = wire.HERE
THEOREMS = (
    "CANDIDATE_NSM_ATTESTATION_HEADER_COMMITTED", "CANDIDATE_NSM_THREE_FIELDS_COMMITTED",
    "CANDIDATE_NSM_USER_DATA_NAME_HEADER_COMMITTED", "CANDIDATE_NSM_NONCE_NAME_HEADER_COMMITTED",
    "CANDIDATE_NSM_PUBLIC_KEY_NAME_HEADER_COMMITTED", "CANDIDATE_NSM_PUBLIC_KEY_FIELD_COMMITTED",
    "CANDIDATE_NSM_CANONICAL_PUBLIC_KEY_FIELD", "CANDIDATE_NSM_FINAL_FIELD_TO_BINDING_DROP",
)


def replay(artifact, tools, work, expected, fetch, timeout):
    issuer = wire.issuer
    native = issuer.native
    integration = issuer.integration
    extra_layout = HERE / "wire-layout.json"
    writer_layout = writer.writer_layout()
    layout = json.loads(issuer.LAYOUT.read_text())
    layout.update(json.loads(extra_layout.read_text()))
    layout.update(writer_layout)
    sources = [
        HERE / "issuer.ml", HERE / "wire_headers.ml", writer.STATIC / "bounded_memory.ml", writer.STATIC / "memcpy_value.ml",
        HERE / "writer.ml", HERE / "writer_fields.ml", HERE / "wire.ml",
        HERE / "header_values.ml", HERE / "public_key_field.ml", HERE / "canonical_field.ml", HERE / "field_return.ml",
    ]
    files = [artifact, Path(sys.executable).resolve(), Path(__file__), Path(wire.__file__),
             Path(issuer.__file__), Path(writer.__file__), issuer.LAYOUT, extra_layout,
             HERE / "writer-layout.json", integration.LAYOUT, *sources, Path(integration.__file__),
             Path(integration.prepare_reset.__file__), Path(native.__file__),
             Path(native.elf.__file__), Path(native.elf.machine.__file__), Path(native.elf.machine.pilot.__file__),
             Path(native.reuse.__file__), issuer.ROOT / "proof/crypto-reuse/curves/lock.json"]
    digests = {str(path): native.sha(path) for path in files}
    data = integration.bind_code(artifact, work, expected, layout)
    issuer.constants(data)
    digests.update({str(path): native.sha(path) for path in work.glob("*.bin")})
    variables = {name: ("ZDR_CAND_" if name in ("memcpy", "memset") else "ZDR_")
                 + name.upper() + "_BIN" for name in layout}
    result = integration.replay_kernel(tools, work, fetch, timeout, digests, sources, THEOREMS, variables)
    if any(statement.count("ensures arm") != 1 for statement in result["theorems"].values()):
        raise ValueError("expected one machine judgment per field theorem")
    canonical = " ".join(result["theorems"]["CANDIDATE_NSM_CANONICAL_PUBLIC_KEY_FIELD"].split())
    for claim in ("bytelist (buf,65)", "nsm_request_through_nonce binding", "bytelist (buf,77)", "nsm_request_wire binding"):
        if claim not in canonical:
            raise ValueError(f"missing canonical field claim: {claim}")
    result.update(elf_sha256=expected, layout=layout, last_field_bytes=12, request_bytes=77,
                  full_request_composition_proved=False)
    return result


if __name__ == "__main__":
    sys.exit(wire.issuer.integration.run_cli(replay, __doc__, wire.issuer.ROOT / "target/nsm-field-values"))
