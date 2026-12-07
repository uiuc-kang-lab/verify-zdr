#!/usr/bin/env python3
"""Replay the selected client or server's linked Noise handshake initializer."""
import json
from pathlib import Path
import sys

import check_boundaries as boundaries
import check_client_initial_vectors as client
import check_integration as integration
import check_primitives as primitives
import check_responder_initial_vectors as responder

HERE = Path(__file__).resolve().parent
PROTOCOL = "noise_initial_protocol.ml"
SERVER_LAYOUT = HERE / "responder-initial-layout.json"
CLIENT_LAYOUT = HERE / "client-initial-layout.json"
SERVER = ("CANDIDATE_RESPONDER_NAME_HASH_CALL", "CANDIDATE_RESPONDER_PUBLIC_HASH_CALL",
          "CANDIDATE_RESPONDER_PUBLIC_KEY_CALL", "CANDIDATE_RESPONDER_INITIAL_RETURN",
          "CANDIDATE_RESPONDER_INITIAL_HASHES", "CANDIDATE_RESPONDER_INITIAL_STATE")
CLIENT = ("CANDIDATE_CLIENT_NAME_HASH_CALL", "CANDIDATE_CLIENT_PEER_HASH_CALL",
          "CANDIDATE_CLIENT_INITIAL_STATE_TO_WRITER")
SERVER_SOURCES = (*integration.SOURCES, "hash_native_short.ml", "hash_transcript_words.ml",
                  "hash_public_key.ml", PROTOCOL, "noise_responder_initialize.ml", "noise_responder_finish.ml",
                  "noise_responder_hash.ml", "noise_responder_state.ml")
CLIENT_SOURCES = (PROTOCOL, "noise_client_initial_calls.ml")


def server_constants(data, layout):
    spec = layout["build_responder"]
    responder.check_literals(data, spec)
    return {k: spec[k] for k in ("protocol_name_low", "protocol_name_high")}


def validate(role, statements):
    if role == "server":
        name = "CANDIDATE_RESPONDER_INITIAL_STATE"
        required = ["noise_nk_protocol_name", "noise_handshake_public_hash",
                    "word 56", "word 88", "word 120", "word 152", "word 184",
                    "word 336", "word 368", "word 400", "read PC s = lr"]
    else:
        name = "CANDIDATE_CLIENT_INITIAL_STATE_TO_WRITER"
        required = ["word 3688868", "word 448", "word 416", "word 344", "word 880"]
    statement = " ".join(statements[name].split())
    if statement.count("ensures arm") != 1 or any(t not in statement for t in required):
        raise ValueError(f"incorrect original initializer export {name}")


def run(role, artifact, tools, work, expected, fetch, timeout):
    server = role == "server"
    model = boundaries.arm_model
    result = primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout,
        sources=SERVER_SOURCES if server else CLIENT_SOURCES,
        machine=SERVER if server else CLIENT, conditional={}, tables={}, values=(),
        shared_symbols=json.loads(integration.LAYOUT.read_text()) if server else (),
        manifests=[SERVER_LAYOUT if server else CLIENT_LAYOUT],
        constants=server_constants if server else client.linked_constants,
        inputs=[Path(__file__), Path(client.__file__), Path(responder.__file__),
                Path(model.__file__), model.PATCH, model.LOCK], model=model, include_sha=server)
    validate(role, result["theorems"])
    return result


if __name__ == "__main__":
    if len(sys.argv) < 2 or sys.argv[1] not in ("client", "server"):
        raise SystemExit("usage: check_handshake_initial.py {client,server} ELF --tools TOOLS")
    role = sys.argv.pop(1)
    sys.exit(integration.run_cli(
        lambda *args: run(role, *args), __doc__, primitives.ROOT / f"target/native-initial-{role}",
        integration.prepare_reset.RECORDED if role == "server" else client.IMAGE))
