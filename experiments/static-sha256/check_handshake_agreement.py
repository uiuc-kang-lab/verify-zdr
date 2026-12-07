#!/usr/bin/env python3
"""Check native X25519 for all peer encodings and an honest two-party Noise handshake."""
from pathlib import Path
import sys

import check_handshake_verified as endpoints


SAMPLING = "../../proof/public-key-sampling/"
SOURCES = (*(SAMPLING + name for name in (
    "rfc7748_canonical_peer.ml", "rfc7748_all_peers.ml",
    "rfc7748_honest_shared.ml", "rfc7748_native_shared.ml",
)), "noise_handshake_honest.ml")
PAIR = "CANDIDATE_NOISE_HONEST_HANDSHAKE"
MACHINE = ("CANDIDATE_X25519_STANDARD_RFC7748", "CANDIDATE_SNOW_DH_STANDARD_RFC7748")
VALUES = ("DALEK_RFC7748_CANONICAL_PEER", "DALEK_RFC7748_ALL_PEERS",
          "RFC7748_PEER_NUMERICAL_ACTION", "RFC7748_HONEST_SHARED",
          "DALEK_HONEST_SHARED", PAIR)


def validate_observations(statements):
    for name in MACHINE:
        if "rfcx25519 " not in statements[name] or "x25519_rfc7748_value" in statements[name]:
            raise ValueError(f"{name} must return the standard RFC value")
    pair = " ".join(statements[PAIR].split())
    if pair.count("eventually arm") != 2 or "ensures arm" in pair or "==>" in pair:
        raise ValueError("the honest pair must exhibit two actual executions without callee or agreement premises")
    required = ("noise_handshake_wire", "snow_handshake_tag", "noise_hkdf_sha256",
                "bytes256 (word 1610617872)", "bytes8 (word 1610618128)",
                "bytelist (word 1610618128,48)", "bytelist (word 1610618064,48)")
    if not all(observation in pair for observation in required):
        raise ValueError("missing packet, tag, success or final-state observation")
    general = " ".join(statements["DALEK_RFC7748_ALL_PEERS"].split())
    if "==>" in general or "rfcx25519 (val raw,val peer)" not in general:
        raise ValueError("expected standard X25519 for every raw private and peer encoding")


def replay(artifact, tools, work, expected, fetch, timeout):
    result = endpoints.replay(
        artifact, tools, work, expected, fetch, timeout,
        additional_sources=SOURCES, additional_machine=MACHINE,
        additional_values=VALUES, additional_inputs=(Path(__file__),))
    validate_observations(result["theorems"])
    return result


if __name__ == "__main__":
    sys.exit(endpoints.writer.integration.run_cli(
        replay, __doc__, endpoints.primitives.ROOT / "target/native-handshake-agreement"))
