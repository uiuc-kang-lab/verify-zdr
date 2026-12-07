#!/usr/bin/env python3
"""Replay the native X25519 ladder, ChaCha20, Poly1305 and Noise cipher proofs."""
import hashlib
import json
import struct
import sys
from pathlib import Path

import check_integration as integration

HERE, ROOT, native = integration.HERE, integration.ROOT, integration.native
LAYOUT = HERE / "primitive-layout.json"
SHARED_SYMBOLS = ("dalek_mul", "dalek_clamp", "write_handshake", "read_handshake")
SOURCES = (
    "cipher_dispatch.ml",
    "dalek_peer.ml",
    "dalek_scalar.ml",
    "dalek_field.ml",
    "dalek_field_mix.ml",
    "dalek_field_square_diff.ml",
    "dalek_field_square.ml",
    "dalek_field_pow2k.ml",
    "dalek_field_mul.ml",
    "dalek_field_live.ml",
    "dalek_encode.ml",
    "dalek_encode_ladder.ml",
    "dalek_pow_chain.ml",
    "dalek_affine_pow.ml",
    "dalek_pow22501_caller.ml",
    "dalek_affine_caller.ml",
    "dalek_inversion_domain.ml",
    "dalek_ladder.ml",
    "dalek_ladder_bits.ml",
    "dalek_ladder_iteration.ml",
    "dalek_ladder_init.ml",
    "dalek_ladder_step.ml",
    "dalek_ladder_first.ml",
    "dalek_ladder_entry.ml",
    "dalek_ladder_exit.ml",
    "dalek_ladder_indices.ml",
    "dalek_ladder_loop.ml",
    "dalek_ladder_correspondence.ml",
    "chacha_core.ml",
    "chacha_core_suffix.ml",
    "chacha_core_bulk.ml",
    "chacha_core_bulk_output.ml",
    "chacha_core_composition.ml",
    "chacha_core_bulk_composition.ml",
    "poly1305_key.ml",
    "poly1305_block.ml",
    "poly1305_mod.ml",
    "poly1305_blocks.ml",
    "poly1305_final.ml",
    "aead_tag.ml",
    "aead_tag_gate.ml",
    "aead_tag_reject.ml",
    "aead_call.ml",
    "aead_call_payload.ml",
    "aead_lengths.ml",
    "aead_length_update.ml",
    "aead_noise_auth_input.ml",
    "dalek_field_rep.ml",
    "dalek_quotient.ml",
    "dalek_pow_leaves.ml",
    "dalek_pow_native.ml",
    "dalek_affine_native.ml",
    "dalek_projective_return.ml",
    "dalek_differential_tail.ml",
    "dalek_differential_math.ml",
    "dalek_differential_run.ml",
    "dalek_ladder_points.ml",
    "dalek_ladder_rfc.ml",
    "dalek_ladder_domain.ml",
    "dalek_final_select.ml",
    "poly1305_final_mod.ml",
    "poly1305_mac.ml",
    "aead_finalize.ml",
    "aead_auth_number.ml",
    "aead_authenticate.ml",
    "aead_stream_empty.ml",
    "aead_auth_return.ml",
    "aead_auth_rfc8439.ml",
    "dalek_ladder_entry_domain.ml",
    "dalek_ladder_native.ml",
    "aead_encrypt_auth.ml",
    "dalek_x25519_run.ml",
    "dalek_x25519_return.ml",
    "dalek_x25519_inversion_domain.ml",
    "dalek_x25519_full.ml",
    "original_decoder_gaps.ml",
)
MACHINE = (
    "CANDIDATE_NOISE_CIPHER_CHOICE",
    "CANDIDATE_NOISE_CIPHER_NSM_DELEGATE",
    "CANDIDATE_NOISE_CIPHER_ALLOC_REQUEST",
    "CANDIDATE_NOISE_CIPHER_ALLOC_ZEROED",
    "CANDIDATE_NOISE_CIPHER_RETIRED",
    "CANDIDATE_NOISE_CIPHER_SET",
    "CANDIDATE_NOISE_WRITER_CIPHER_CALL",
    "CANDIDATE_NOISE_READER_CIPHER_CALL",
    "CANDIDATE_NOISE_CIPHER_RESOLVE_SUCCESS",
    "CANDIDATE_NOISE_CIPHER_INSTALL",
    "CANDIDATE_NOISE_WRITER_RETIRE_TARGET",
    "CANDIDATE_NOISE_READER_RETIRE_TARGET",
    "CANDIDATE_DALEK_LADDER_INIT",
    "CANDIDATE_DALEK_NTH_FIRST",
    "CANDIDATE_DALEK_CHOICE_ID",
    "CANDIDATE_DALEK_LADDER_BIT",
    "CANDIDATE_DALEK_LADDER_SWAP",
    "CANDIDATE_DALEK_LADDER_FIRST",
    "CANDIDATE_DALEK_LADDER_NEXT",
    "CANDIDATE_DALEK_LADDER_EXHAUSTED",
    "CANDIDATE_DALEK_LADDER_FROM_CLAMP",
    "CANDIDATE_DALEK_CLAMPED_EXIT",
    "CANDIDATE_DALEK_DIFFERENTIAL_FIELD_INPUTS",
    "CANDIDATE_DALEK_SQUARE_DIFF",
    "CANDIDATE_DALEK_SQUARE_COEFFICIENTS",
    "CANDIDATE_DALEK_FIELDMUL_FIELD",
    "CANDIDATE_DALEK_POW2K_CORE",
    "CANDIDATE_DALEK_POW2K_FIELD",
    "CANDIDATE_DALEK_CROSS_MIX",
    "CANDIDATE_DALEK_AFFINE_STORE_BYTES",
    "CANDIDATE_DALEK_AFFINE_ENCODE_MACHINE",
    "CANDIDATE_DALEK_LADDER_CALLS_AFFINE",
    "CANDIDATE_DALEK_LADDER_ENCODE_RETURN",
    "CANDIDATE_DALEK_AFFINE_ENCODE",
    "CANDIDATE_CHACHA20_FEEDFORWARD",
    "CANDIDATE_CHACHA20_BULK_OUTPUT_ITERATION",
    "CANDIDATE_CHACHA20_BULK_EMPTY",
    "CANDIDATE_CHACHA20_BULK_XOR",
    "CANDIDATE_CHACHA20_BULK_ROUNDS",
    "CANDIDATE_CHACHA20_COLUMNS",
    "CANDIDATE_CHACHA20_DIAGONALS",
    "CANDIDATE_CHACHA20_ROUNDS",
    "CANDIDATE_POLY1305_KEY",
    "CANDIDATE_POLY1305_BLOCK",
    "CANDIDATE_POLY1305_BLOCK_MOD",
    "CANDIDATE_POLY1305_FINAL",
    "CANDIDATE_AEAD_NOISE_AUTH_INPUT",
    "CANDIDATE_AEAD_ENCRYPT_PAYLOAD_COUNTER_ONE",
    "CANDIDATE_AEAD_DECRYPT_PAYLOAD_COUNTER_ONE",
    "CANDIDATE_AEAD_ENCRYPT_LENGTH_MOD",
    "CANDIDATE_AEAD_DECRYPT_LENGTH_MOD",
    "CANDIDATE_AEAD_ENCRYPT_LENGTH_BLOCK",
    "CANDIDATE_AEAD_DECRYPT_LENGTH_BLOCK",
    "CANDIDATE_POLY1305_FULL_BLOCK_CALL",
    "CANDIDATE_POLY1305_PROC_BLOCK",
    "CANDIDATE_AEAD_REJECTED_PAYLOAD",
    "CANDIDATE_AEAD_VERIFY_AND_ROUTE",
    "CANDIDATE_AEAD_TAG_MATCH",
    "CANDIDATE_AEAD_TAG_ROUTE",
    "CANDIDATE_AEAD_NOISE_AUTH_ERROR",
    "CANDIDATE_AEAD_NOISE_AUTH_SUCCESS",
    "CANDIDATE_AEAD_NOISE_ENCRYPT_TAG_RETURN",
    "CANDIDATE_AEAD_NOISE_ENCRYPT_BLOCK_ZERO",
    "CANDIDATE_AEAD_NOISE_DECRYPT_BLOCK_ZERO",
    "CANDIDATE_DALEK_DIFFERENTIAL_NATIVE",
    "CANDIDATE_DALEK_LADDER_FROM_CLAMP_LIVE",
    "CANDIDATE_DALEK_FIELDMUL_REP",
    "CANDIDATE_DALEK_POW2K_REP",
    "CANDIDATE_DALEK_POW22501_NATIVE",
    "CANDIDATE_DALEK_AFFINE_FIELD",
    "CANDIDATE_DALEK_AFFINE_QUOTIENT",
    "CANDIDATE_DALEK_AFFINE_QUOTIENT_OUTER_RETURN",
    "CANDIDATE_DALEK_LADDER_PROJECTIVE_RETURN",
    "CANDIDATE_POLY1305_KEY_MOD",
    "CANDIDATE_POLY1305_FINAL_MOD",
    "CANDIDATE_POLY1305_FINAL_WRAPPER",
    "CANDIDATE_AEAD_NOISE_COMPUTED_TAG",
    "CANDIDATE_AEAD_NOISE_TAG_RFC8439",
    "CANDIDATE_X25519_RAW_LADDER_ENTRY",
    "CANDIDATE_DALEK_CLAMP_RETURN",
    "CANDIDATE_AEAD_NOISE_RFC8439_AUTHENTICATE_RETURN",
    "CANDIDATE_AEAD_NOISE_AUTHENTICATE_FRESH_KEY",
    "CANDIDATE_AEAD_NOISE_AUTHENTICATE_RETURN",
    "CANDIDATE_AEAD_NOISE_AUTHENTICATE",
    "CANDIDATE_AEAD_STREAM_APPLY_EMPTY",
    "CANDIDATE_AEAD_NOISE_ENCRYPT_RETURN",
    "CANDIDATE_AEAD_NOISE_ENCRYPT_RFC8439",
    "CANDIDATE_AEAD_NOISE_ENCRYPT_FRESH_KEY",
    "CANDIDATE_X25519_LADDER_255",
    "CANDIDATE_X25519_RAW_255",
    "CANDIDATE_X25519_RAW_255_RFC",
    "CANDIDATE_X25519_AFFINE_RETURN",
)
CONDITIONAL = (
    "CANDIDATE_DALEK_AFFINE_INVERSION_SUBROUTINE",
    "CANDIDATE_DALEK_CLAMPED_LADDER_255",
    "CANDIDATE_CHACHA20_BLOCK_WITH_FMOV",
    "CANDIDATE_CHACHA20_BULK_BLOCK_WITH_FMOV",
    "CANDIDATE_DALEK_POW22501_SUBROUTINE",
    "CANDIDATE_DALEK_FINAL_SELECT",
    "CANDIDATE_X25519_FINAL_SELECT_POINT",
    "CANDIDATE_X25519_RAW_TO_AFFINE",
    "CANDIDATE_X25519_RAW_RETURN",
)
DISPATCH_TABLES = {"CANDIDATE_DALEK_POW22501_DISPATCH": 21, "CANDIDATE_DALEK_AFFINE_INVERSION_DISPATCH": 4}
VALUES = (
    "CANDIDATE_DALEK_AFFINE_CODE_STABLE",
    "CANDIDATE_DALEK_POWER_CODE_STABLE",
    "DALEK_POW22501_EXPONENTS",
    "DALEK_AFFINE_INVERSION_EXPONENT",
    "POLY1305_BLOCKS_MOD",
    "DALEK_CLAMPED_TRAJECTORY_MULTIPLES",
    "DALEK_LADDER_PREFIX_INVARIANT",
    "DALEK_LADDER_CLAMPED_COEFFICIENT",
    "DALEK_FIELD51_DIFFERENCE",
    "DALEK_FIELD51_RANGES",
    "DALEK_ENCODE_WORD_VALUE",
    "CANDIDATE_CHACHA20_ELF_DECODE_GAPS",
    "DALEK_SQUARE_RESIDUE",
    "DALEK_SQUARE_CARRY_BOUNDS",
    "CHACHA20_RFC8439_QUARTER",
    "CHACHA20_RFC8439_BLOCK",
    "POLY1305_TAG_MOD",
    "CANDIDATE_DALEK_INTERCALL_CODE_STABLE",
    "CANDIDATE_DALEK_LOOP_CODE_STABLE",
    "DALEK_DIFFERENTIAL_LIMB_RANGES",
    "DALEK_DIFFERENTIAL_RFC7748",
    "DALEK_RFC_A24",
    "CANDIDATE_DALEK_NATIVE_DIFFERENTIAL_CONTRACT",
    "DALEK_NATIVE_STEP_VALID",
    "DALEK_NATIVE_SELECTED_VALID",
    "DALEK_NATIVE_RFC255_INITIAL",
    "DALEK_PRIME_FIELD",
    "DALEK_INVERSE_POWER",
    "DALEK_AFFINE_QUOTIENT",
    "POLY1305_FULL_BLOCK_MAC",
    "POLY1305_RFC8439_AEAD",
    "NOISE_AEAD_TAG_VALUE",
    "CANDIDATE_DALEK_LADDER_PROJECTIVE_LAYOUT_WITNESS",
    "CANDIDATE_X25519_RAW_TO_AFFINE_INVERSION_STABLE",
    "CANDIDATE_DALEK_RAW_FRAME_STABLE",
    "CANDIDATE_DALEK_FINAL_SELECT_DECODE_GAP",
    "DALEK_NATIVE_LADDER_LAYOUT_EXAMPLE",
    "CANDIDATE_DALEK_NATIVE_IMAGES_INHABITED",
)


def linked_constants(data, layout):
    def address(name):
        return int(layout[name]["pc"], 16)

    table = struct.pack("<8Q", 0xb417dc, 32, 1, 0xb41e9c, address("cipher_set"),
                        address("aead_noise_encrypt"), address("aead_noise_decrypt"), 0xb43c28)
    constants = (
        ("dalek_one", 0xad4f70, struct.pack("<4Q", 1, 0, 0, 0), False),
        ("dalek_a24_plus_one", 0xad4f98, struct.pack("<5Q", 121666, 0, 0, 0, 0), False),
        ("dalek_iterator", 0x200380, struct.pack("<2Q", 0, 256), False),
        ("chacha_constant", 0x2002f0, b"expand 32-byte k", False),
        ("cipher_choice", 0x2012f9, bytes(1), False),
        ("nsm_cipher_slot", 0xbabcb8, struct.pack("<Q", address("cipher_nsm")), True),
        ("zero_key", 0x202d38, bytes(32), False),
        ("cipher_vtable", 0xbae4f8, table, True),
    )
    record = {}
    for name, pc, expected, relro in constants:
        blob = native.elf._linked_data(data, pc, len(expected), 6 if relro else 4, relro=relro)
        if blob != expected:
            raise ValueError(f"wrong linked {name} at {pc:#x}")
        record[name] = dict(address=hex(pc), bytes=len(blob), sha256=hashlib.sha256(blob).hexdigest(), relro=relro)
    return record


def replay_suite(artifact, tools, work, expected, fetch, timeout, *, sources, machine, conditional,
                 tables, values, shared_symbols, manifests, constants, inputs=(), model=None, include_sha=False):
    sources = [HERE / name for name in sources]
    if include_sha:
        inputs = [*inputs, ROOT / "proof/native-wipe/clear_bytes.ml", ROOT / "proof/native-wipe/hash_adapter.ml"]
    inputs = [*inputs, Path(__file__), Path(integration.__file__), integration.LAYOUT, *manifests,
              Path(integration.prepare_reset.__file__), *sources, Path(native.__file__), Path(native.elf.__file__),
              Path(native.elf.machine.__file__), Path(native.elf.machine.pilot.__file__), Path(native.reuse.__file__),
              ROOT / "proof/crypto-reuse/curves/lock.json"]
    files = {str(p): native.sha(p) for p in [artifact, Path(sys.executable).resolve(), *inputs]}
    baseline = json.loads(integration.LAYOUT.read_text())
    layout = {name: baseline[name] for name in shared_symbols}
    for manifest in manifests:
        layout.update(json.loads(manifest.read_text()))
    data = integration.bind_code(artifact, work, expected, layout)
    bound_constants = constants(data, layout)
    files.update({str(p): native.sha(p) for p in work.glob("*.bin")})
    variables = {name: f"ZDR_CAND_{name.upper()}_BIN" for name in layout}
    if include_sha:
        integration.prepare_sha_inputs(artifact, data, work, expected)
        clear = integration.write_clear_proof(work)
        sources = [clear, work / "reset.ml", *sources]
        for generated in [clear, work / "reset.ml", work / "binding.json", work / "result_shifts.bin"]:
            files[str(generated)] = native.sha(generated)
        variables.update(integration.VARIABLES)
    exports = (*machine, *conditional, *tables, *values)
    if len(set(exports)) != len(exports):
        raise ValueError("duplicate theorem in replay suite")
    receipt = integration.replay_kernel(tools, work, fetch, timeout, files, sources, exports, variables, model)
    for name in machine:
        if receipt["theorems"][name].count("ensures arm") != 1:
            raise ValueError(f"{name} must have one machine execution judgment")
    for name, count in tables.items():
        if receipt["theorems"][name].count("ensures arm") != count:
            raise ValueError(f"{name} must contain {count} linked call judgments")
    for name in conditional:
        if "ensures arm" not in receipt["theorems"][name]:
            raise ValueError(f"{name} must contain a machine execution judgment")
    receipt.update(conditional_machine_theorems=conditional, elf_sha256=expected, layout=layout,
                   linked_constants=bound_constants)
    return receipt


def replay(artifact, tools, work, expected, fetch, timeout):
    receipt = replay_suite(artifact, tools, work, expected, fetch, timeout, sources=SOURCES,
                           machine=MACHINE, conditional=CONDITIONAL, tables=DISPATCH_TABLES,
                           values=VALUES, shared_symbols=SHARED_SYMBOLS, manifests=[LAYOUT],
                           constants=linked_constants)
    receipt.update(
        native_x25519_ladder_255_rfc=True,
        fresh_noise_handshake_writer_and_reader=True, whole_x25519=False,
        whole_chacha20poly1305=False,
    )
    return receipt


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, ROOT / "target/static-primitive-proofs"))
