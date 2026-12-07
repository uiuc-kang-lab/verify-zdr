#!/usr/bin/env python3
"""Prove the selected ARM64 client's writer cutpoints, transcript hashes, and return."""
from pathlib import Path
import sys

import check_client_initial_sha as initial
import check_client_writer_vectors as vectors
import check_integration as integration
import check_primitives as primitives
import client_initial_sha_methods as methods

HERE = Path(__file__).resolve().parent
CLIENT_ARTICLES = (
    "client_writer_native.ml", "client_writer_gate.ml", "client_sha_tag.ml", "client_writer_return.ml",
    "client_writer_handoff.ml", "client_writer_public_mix.ml", "client_writer_transcript.ml", "client_writer_contribution.ml", "client_writer_layout.ml",
)
GATE_HELPERS = {
    "hash_transcript_words.ml": ("noise_handshake_transcript_hash",),
    "noise_dh_caller.ml": ("noise_dh_mask",),
    "noise_dh_gate.ml": (
        "noise_dh_half_mask", "noise_dh_pair", "noise_dh_half", "noise_dh_join_bytes", "NOISE_DH_MASK_LANES",
        "NOISE_DH_REDUCE_PAIRS", "NOISE_DH_SUM_ZERO", "NOISE_DH_SHORT_ZERO", "NOISE_DH_HALF_ZERO",
        "NOISE_DH_MASK_SEM", "NOISE_DH_PAIR_SEM", "NOISE_DH_GATE_BRANCH_TAC",
    ),
}
MACHINE = (
    "CLIENT_NOISE_WRITER_PUBLIC_CALL", "CLIENT_NOISE_WRITER_PUBLIC_HASH_CALL", "CLIENT_NOISE_WRITER_DH_CALL",
    "CLIENT_NOISE_WRITER_HKDF_CALL", "CLIENT_NOISE_WRITER_TAG_HASH_CALL", "CLIENT_NOISE_WRITER_DROP",
    "CLIENT_NOISE_WRITER_NONE", "CLIENT_NOISE_WRITER_SOME", "CLIENT_NOISE_WRITER_LOAD_SHARED",
    "CLIENT_NOISE_WRITER_ZERO_CHECK", "CLIENT_NOISE_WRITER_ABSENT_RETURN", "CLIENT_NOISE_WRITER_ZERO_RETURN",
    "CANDIDATE_CLIENT_SHA_TRANSCRIPT_TAG", "CLIENT_NOISE_WRITER_RECORD", "CLIENT_NOISE_WRITER_COMMIT",
    "CLIENT_NOISE_WRITER_WIPE_RETURN", "CANDIDATE_CLIENT_WRITER_EMIT_RETURN", "CLIENT_NOISE_WRITER_SEAL_CALL",
    "CANDIDATE_CLIENT_WRITER_PUBLIC_MIX", "CANDIDATE_CLIENT_WRITER_TRANSCRIPT_RETURN", "CANDIDATE_CLIENT_WRITER_CONTRIBUTION",
)

VALUES = ("CLIENT_NOISE_WRITER_LAYOUT_EXAMPLE",)


def sources(work):
    common = work / "client_sha_common.ml"
    relocated = work / "client_sha_methods.ml"
    gate = work / "client_writer_common.ml"
    methods.write_shared(common)
    methods.write(relocated)
    gate.write_text("\n\n".join(methods.declaration(article, name) for article, names in GATE_HELPERS.items()
                                  for name in names) + "\n")
    return (*initial.COMMON, common, relocated, gate, "client_initial_sha_adapter.ml", "client_initial_sha_words.ml",
            *CLIENT_ARTICLES)


def validate(statements):
    terms = {k: " ".join(v.split()) for k, v in statements.items()}
    for name in MACHINE:
        if terms[name].count("ensures arm") != 1:
            raise ValueError(f"{name} has a different execution contract")
    expected = {
        "CANDIDATE_CLIENT_WRITER_PUBLIC_MIX": ("noise_handshake_public_hash prior pub", "read PC s = word 5322064"),
        "CANDIDATE_CLIENT_WRITER_TRANSCRIPT_RETURN": (
            "noise_handshake_transcript_hash mixed tag", "read PC s = lr", "bytes256 dst) s = pub",
            "read SP s = ", "read X0 s = word 1", "read (memory :> bytes256 state) s = ck",
        ),
        "CANDIDATE_CLIENT_WRITER_CONTRIBUTION": ("if present /\\ ~(lo = word 0 /\\ hi = word 0)", "read PC s = lr", "bytes512", "bytes256"),
        "CLIENT_NOISE_WRITER_ZERO_CHECK": ("if lo = word 0 /\\ hi = word 0", "pc + 500", "pc + 196"),
        "CLIENT_NOISE_WRITER_ZERO_RETURN": ("bytes512", "read PC s = lr", "read X0 s = word 0"),
    }
    for name, fragments in expected.items():
        if any(fragment not in terms[name] for fragment in fragments):
            raise ValueError(f"{name} omits a required observation")


def replay(artifact, tools, work, expected, fetch, timeout):
    model = initial.check_boundaries.arm_model
    originals = sorted(set(methods.ARTICLES) | set(methods.SHARED) | set(GATE_HELPERS))
    receipt = primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources(work),
        machine=MACHINE, conditional={}, tables={}, values=VALUES, shared_symbols=(),
        manifests=[*initial.LAYOUTS, vectors.LAYOUT], constants=vectors.client_constants,
        inputs=[Path(__file__), Path(initial.__file__), Path(vectors.__file__), Path(initial.client.__file__),
                Path(methods.__file__), Path(model.__file__), model.PATCH, model.LOCK, *(HERE / n for n in originals)],
        model=model,
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, primitives.ROOT / "target/client-writer", initial.client.IMAGE))
