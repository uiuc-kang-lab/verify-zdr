#!/usr/bin/env python3
"""Verify the original selected-client writer with standard RFC 7748 public and shared keys."""

from pathlib import Path
import sys

import check_client_handshake_return as writer

HERE = Path(__file__).resolve().parent
MACHINE = ("CLIENT_X25519_STANDARD_RFC7748", "CLIENT_SNOW_DH_STANDARD_RFC7748",
           "CLIENT_WRITER_NATIVE_FIXED_BASE_RULE", "CLIENT_WRITER_STANDARD_RETURN")
STOCK = ("edwards_standard_imports.ml", "edwards_standard_formulas.ml", "edwards_standard_sign.ml",
         "edwards_standard_windows.ml", "edwards_standard_projection.ml", "edwards_standard_encoding.ml",
         "edwards_standard_action.ml", "noise_dh_zero_peer.ml")
SAMPLING = ("rfc7748_quotient", "rfc7748_quotient_bytes", "rfc7748_ladder_step", "rfc7748_ladder_prefix",
            "rfc7748_ladder_result", "rfc7748_canonical_peer", "rfc7748_all_peers")


def sources(work):
    reference = tuple("../../proof/public-key-sampling/" + name + ".ml" for name in SAMPLING)
    return (*writer.sources(work), *STOCK, *reference, "client_writer_standard_return.ml")


def validate(statements):
    for name in MACHINE:
        term = " ".join(statements[name].split())
        if term.count("ensures arm") != 1:
            raise ValueError(f"unexpected native execution premise in {name}")
        if name == "CLIENT_WRITER_NATIVE_FIXED_BASE_RULE":
            if "x25519_rfc7748_value scalar (word 9)" not in term:
                raise ValueError("incorrect fixed-base provider postcondition")
        elif "rfcx25519 " not in term or "x25519_rfc7748_value" in term:
            raise ValueError(f"missing standard X25519 value in {name}")
    result = " ".join(statements["CLIENT_WRITER_STANDARD_RETURN"].split())
    for fragment in ("read PC s = word 3688868", "read PC s = lr", "rfcx25519 (val raw,val peerkey)",
                     "rfcx25519 (val raw,9)", "noise_hkdf_sha256 ck", "snow_handshake_tag",
                     "noise_handshake_transcript_hash", "read X0 s = word 0", "read X0 s = word 1"):
        if fragment not in result:
            raise ValueError(f"selected writer is missing {fragment}")


def replay(artifact, tools, work, expected, fetch, timeout):
    base = writer.sites.writer
    def constants(data, layout):
        return {**writer.record.sealed.crypto.constants(data, layout), **writer.snow.curve.constants(data, layout),
                **writer.fixed_images(data, work)}
    receipt = base.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources(work), machine=MACHINE,
        conditional={}, tables={}, values=("DALEK_RFC7748_ALL_PEERS",), shared_symbols=(),
        manifests=writer.manifests(), constants=constants, inputs=[Path(__file__), *writer.source_inputs()],
        model=base.initial.check_boundaries.arm_model,
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    base = writer.sites.writer
    sys.exit(base.integration.run_cli(replay, __doc__, base.primitives.ROOT / "target/client-standard-handshake",
                                      base.initial.client.IMAGE))
