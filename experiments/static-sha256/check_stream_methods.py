#!/usr/bin/env python3
"""Prove full linked ChaCha20 calls for an empty or partly used keystream cache."""
from pathlib import Path
import re
import sys

import check_stream_model as model
import check_stream_transport as transport


# These callers reuse a small set of general proof functions from modules
# that also prove much larger operations. The work directory retains the
# selected declarations. The receipt binds their complete source files too.
DEPENDENCIES = (
    ("cipher_dispatch.ml", ("cipher_caller_exec",)),
    ("aead_finalize.ml", ("AEAD_FINAL_CODE_IMAGE",)),
    ("dalek_inversion_domain.ml", ("dalek_region_layout", "dalek_framed_read")),
    ("chacha_core.ml", ()), ("chacha_core_suffix.ml", ()), ("chacha_core_composition.ml", ()),
    ("chacha_core_bulk.ml", ()), ("chacha_core_bulk_output.ml", ()), ("chacha_core_bulk_composition.ml", ()),
    ("chacha_native_block.ml", ()), ("chacha_native_iteration.ml", ()), ("chacha_native_bulk.ml", ()),
    ("chacha_native_bulk_abi.ml", ()),
    ("aead_stream_empty.ml", ()),
    ("snow_stream_key.ml", ("SNOW_STREAM_PARTIAL_EXEC", "SNOW_STREAM_BLOCK_IMAGE")),
    ("chacha_stream_front.ml", ()), ("chacha_stream_full_blocks.ml", ()), ("stream_cached_dispatch.ml", ()),
    ("chacha_stream_block_bytes.ml", ()), ("chacha_stream_generate.ml", ()), ("chacha_stream_exhausted.ml", ()),
    ("chacha_stream_short_generate.ml", ()), ("chacha_stream_short_bytes.ml", ()), ("chacha_stream_short_return.ml", ()),
    ("chacha_stream_bulk_prefix.ml", ()), ("chacha_stream_final_block.ml", ()), ("chacha_stream_mixed.ml", ()),
    ("chacha_stream_dispatch.ml", ()), ("chacha_stream_dispatch_bulk.ml", ()), ("chacha_stream_dispatch_aligned.ml", ()),
    ("chacha_stream_dispatch_mixed.ml", ()), ("chacha_stream_dispatch_short_return.ml", ()), ("chacha_stream_fresh.ml", ()),
    ("chacha_stream_resume.ml", ()), ("chacha_stream_state.ml", ()), ("chacha_stream_resume_state.ml", ()), ("stream_cached_exact.ml", ()),
    ("chacha_stream_cached_exhausted.ml", ()), ("stream_cached_resume.ml", ()),
)
MACHINE = (*transport.MACHINE, "CANDIDATE_CHACHA20_STREAM_WITHIN_CACHE", "CANDIDATE_CHACHA20_STREAM_SHORT",
           "CANDIDATE_CHACHA20_STREAM_FRESH_EXHAUSTED", "CANDIDATE_CHACHA20_CACHED_BULK_CALL",
           "CANDIDATE_CHACHA20_STREAM_FULL_BLOCKS", "CANDIDATE_CHACHA20_STREAM_MIXED",
           "CANDIDATE_CHACHA20_STREAM_APPLY_FRESH", "CANDIDATE_CHACHA20_STREAM_RESUME", "CANDIDATE_CHACHA20_STREAM_APPLY_STATE",
           "CANDIDATE_CHACHA20_STREAM_EXACT_CACHE", "CANDIDATE_CHACHA20_STREAM_CROSS_CACHE", "CANDIDATE_CHACHA20_STREAM_CACHED_EXHAUSTED",
           "CANDIDATE_CHACHA20_STREAM_RESUME_STATE", "CANDIDATE_CHACHA20_STREAM_CROSS_CACHE_STATE")


def selected_declarations(source, names, destination):
    text = source.read_text()
    blocks = []
    for name in names:
        matches = list(re.finditer(rf"^let {re.escape(name)}\b", text, re.MULTILINE))
        if len(matches) != 1:
            raise ValueError(f"expected one definition of {name} in {source.name}")
        start = matches[0].start()
        end = text.index(";;", start) + 2
        blocks.append(text[start:end])
    destination.write_text(f"(* Verbatim declarations from {source.name}. *)\n" + "\n\n".join(blocks) + "\n")


def sources(work):
    replay_sources = [*transport.SOURCES, model.HERE / "stream_cached_return.ml"]
    originals = []
    for filename, names in DEPENDENCIES:
        source = model.HERE / filename
        if names:
            originals.append(source)
            destination = work / ("stream_support_" + filename)
            selected_declarations(source, names, destination)
            replay_sources.append(destination)
        else:
            replay_sources.append(source)
    return replay_sources, originals


def replay(artifact, tools, work, expected, fetch, timeout):
    replay_sources, originals = sources(work)
    return model.replay_suite(artifact, tools, work, expected, fetch, timeout, sources=replay_sources,
                              symbols=("aead_stream_apply", "chacha_apply", "chacha_block"), machine=MACHINE,
                              values=model.VALUES, extra_inputs=(Path(__file__), Path(transport.__file__), *originals))


if __name__ == "__main__":
    sys.exit(model.primitives.integration.run_cli(
        replay, __doc__, model.primitives.ROOT / "target/static-stream-methods"))
