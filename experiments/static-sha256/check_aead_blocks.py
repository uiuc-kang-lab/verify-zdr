#!/usr/bin/env python3
"""Replay the four native RFC 8439 authentication block loops in the linked encryptor and decryptor."""
import json
from pathlib import Path
import sys

import arm_model
import check_primitives as primitives
from check_stream_methods import selected_declarations


# These files also contain proofs for other functions. The replay takes only
# the named declarations and fingerprints both the originals and the slices.
SUPPORT = (
    ("poly1305_key.ml", ("POLY1305_LOAD32",)),
    ("poly1305_block.ml", ()),
    ("poly1305_mod.ml", ()), ("poly1305_blocks.ml", ()),
    ("aead_tag.ml", ("aead_detached_decrypt_mc", "AEAD_DETACHED_DECRYPT_EXEC")),
    ("aead_lengths.ml", ("aead_detached_encrypt_mc", "poly_proc_mc", "POLY_PROC_EXEC",
                         "AEAD_POLY_BLOCK_IMAGE", "CANDIDATE_POLY1305_PROC_BLOCK")),
    ("aead_length_update.ml", ("aead_poly_limbs", "AEAD_PROC_IMAGE", "AEAD_READ_16_WORD")),
    ("aead_encrypt_auth.ml", ("AEAD_DETACHED_ENCRYPT_EXEC", "aead_encrypt_expand")),
    ("aead_finalize.ml", ("AEAD_FINAL_CODE_IMAGE",)),
    ("compress_frame.ml", ("candidate_compress_abi",)),
    ("bounded_memory.ml", ("candidate_libc_prefix", "candidate_memcpy_mc", "candidate_memset_mc",
                           "CANDIDATE_MEMCPY_EXEC", "CANDIDATE_MEMSET_EXEC")),
    ("memcpy_value.ml", ()),
    ("final_padding_value.ml", ("SHA256_READ_BYTES_JOIN", "SHA256_ALL_ZERO_BYTES", "sha256_zero_halves",
                                "sha256_zero_memset_case", "CANDIDATE_MEMSET_BOUNDED_ZERO")),
)
MACHINE = tuple(f"CANDIDATE_AEAD_{method}_{section}_{cut}" for cut in ("ITERATION", "BLOCKS", "BLOCKS_MOD", "PADDING")
                for method in ("ENCRYPT", "DECRYPT") for section in ("AAD", "TEXT"))
SYMBOLS = ("aead_detached_encrypt", "aead_detached_decrypt", "poly_block", "poly_proc")


BLOCK_SOURCES = ("aead_block_loops.ml", "aead_block_fold.ml", "aead_block_mod.ml", "aead_block_padding.ml")


def replay(artifact, tools, work, expected, fetch, timeout, *, support=SUPPORT,
           proof_sources=BLOCK_SOURCES, machine=MACHINE, values=("AEAD_POLY_CHUNKS_MOD",), extra_inputs=(), symbols=SYMBOLS):
    base = work / "arm_base.ml"
    base.write_text('needs "arm/proofs/base.ml";;\n')
    sources = [base]
    originals = []
    for filename, declarations in support:
        source = primitives.HERE / filename
        if declarations:
            originals.append(source)
            part = work / ("support_" + filename)
            selected_declarations(source, declarations, part)
            sources.append(part)
        else:
            sources.append(source)
    sources.extend(primitives.HERE / name for name in proof_sources)
    layout = json.loads(primitives.LAYOUT.read_text())
    selected = work / "aead-block-layout.json"
    selected.write_text(json.dumps({name: layout[name] for name in symbols}, indent=2) + "\n")
    receipt = primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources, machine=machine,
        conditional=(), tables={}, values=values, shared_symbols=("memcpy", "memset"), manifests=(selected,),
        constants=lambda _elf, _layout: {}, model=arm_model,
        inputs=(Path(__file__), primitives.HERE / "check_stream_methods.py", primitives.LAYOUT, *originals,
                Path(arm_model.__file__), arm_model.LOCK, arm_model.PATCH, *extra_inputs),
    )
    receipt.update(arm_model=json.loads(arm_model.LOCK.read_text()))
    return receipt


if __name__ == "__main__":
    sys.exit(primitives.integration.run_cli(replay, __doc__, primitives.ROOT / "target/static-aead-blocks"))
