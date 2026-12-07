"""Relink the shared SHA method proofs against the selected client ELF.

Only whole HOL/OCaml names and address literals are substituted. Every tactic
runs again over the client instruction lists. The compression and bounded libc
routines use the same byte lists in both images.
"""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SHARED_RESET = "../../proof/native-wipe/hash_adapter.ml"
ARTICLES = {
    SHARED_RESET: ("SHA256_RESET_SUBROUTINE",),
    "reset_stream.ml": ("CANDIDATE_SHA256_RESET_STREAM_STATE",),
    "stream_partial.ml": ("CANDIDATE_SHA256_INPUT_APPEND_SHORT",),
    "stream_input.ml": tuple("CANDIDATE_SHA256_INPUT_" + suffix for suffix in
                             ("EMPTY_PARTS", "EMPTY_CORRECT", "TAIL_PARTS", "TAIL_CORRECT")),
    "stream_refill.ml": ("CANDIDATE_SHA256_INPUT_REFILL_PREFIX", "CANDIDATE_SHA256_INPUT_REFILL_CORRECT"),
    "stream_update.ml": ("CANDIDATE_SHA256_INPUT_PENDING",),
    "sha_methods_padding.ml": ("SHA_RESULT_MEMSET_CALL", "SHA_RESULT_PADDING_BRANCH", "SHA_RESULT_FIRST_COMPRESS_CALL"),
    "final_padding_value.ml": ("SHA_RESULT_PAD_MARKER_LENGTH", "SHA_RESULT_ONE_BLOCK_VALUE",
                               "SHA_RESULT_SECOND_BLOCK_VALUE", "SHA_RESULT_PAD_BUFFER"),
    "result_bytes.ml": ("SHA_RESULT_POSTCOMPRESS_BYTES",),
    "result_digest.ml": ("SHA_RESULT_COMPRESSED_WORDS", "sha256_result_ready", "CANDIDATE_SHA256_RESULT_BLOCK_BYTES",
                         "sha256_result_layout", "CANDIDATE_SHA256_RESULT_PADDED_BYTES",
                         "CANDIDATE_SHA256_RESULT_DIGEST", "CANDIDATE_SHA256_RESULT_MESSAGE"),
    "hash_native_result.ml": ("CANDIDATE_SHA256_RESULT_MESSAGE_ABI",),
}

CLIENT_INPUT, CLIENT_RESET, CLIENT_RESULT = 0x514dd8, 0x514eb4, 0x514ed8
CLIENT_COMPRESS, CLIENT_COPY, CLIENT_ZERO = 0x51a1fc, 0x56c2f0, 0x56c480
CLIENT_IV, CLIENT_SHUFFLE = 0x22e2e0, 0x201710
ADDRESSES = {
    "0xb420c4": hex(CLIENT_RESET), "0xb4282c": hex(CLIENT_RESET), "0xb42850": hex(CLIENT_RESULT),
    "0x202f10": hex(CLIENT_IV), "0x202f20": hex(CLIENT_IV + 16),
    "0x202d18": hex(CLIENT_IV), "0x202d28": hex(CLIENT_IV + 16), "0x200600": hex(CLIENT_SHUFFLE),
    "20780": str(CLIENT_COMPRESS - CLIENT_INPUT), "305872": str(CLIENT_COPY - CLIENT_INPUT),
    "20524": str(CLIENT_COMPRESS - CLIENT_RESULT), "306016": str(CLIENT_ZERO - CLIENT_RESULT),
}


def identifier(name):
    if name.startswith("CANDIDATE_"):
        return "CLIENT_" + name.removeprefix("CANDIDATE_")
    return ("CLIENT_" if name.isupper() else "client_") + name


def write(out):
    names = {name for declarations in ARTICLES.values() for name in declarations}
    inputs = {"sha256_reset_mc": "ZDR_CAND_CLIENT_HASH_RESET_BIN",
              "sha_input_mc": "ZDR_CAND_CLIENT_HASH_INPUT_BIN", "sha_result_mc": "ZDR_CAND_CLIENT_HASH_RESULT_BIN"}
    execs = {"SHA256_RESET_EXEC": "sha256_reset_mc", "SHA_INPUT_PREFIX_EXEC": "sha_input_mc",
             "SHA_RESULT_EXEC": "sha_result_mc"}
    words = {name: identifier(name) for name in (*sorted(names), *inputs, *execs)}
    words["CANDIDATE_SHA256_RESET_SUBROUTINE"] = words["SHA256_RESET_SUBROUTINE"]
    words.update(ADDRESSES)
    token = re.compile(r"\b(?:" + "|".join(map(re.escape, words)) + r")\b")
    body = []
    for name, env in inputs.items():
        var = words[name]
        body.append(f'let {var} = define_word_list "{var}" (term_of_bytes(load_file(Sys.getenv "{env}")));;')
    for name, code in execs.items():
        body.append(f"let {words[name]} = ARM_MK_EXEC_RULE {words[code]};;")
    for file, declarations in ARTICLES.items():
        for name in declarations:
            body.append(f"(* {file} — {name} *)")
            body.append(token.sub(lambda match: words[match.group()], declaration(file, name)))
    out.write_text("\n\n".join(body) + "\n")

# These shared lemmas depend only on the SHA model, identical helper images,
# or memory reads. Their original HOL names, statements and tactics are kept.
SHARED = {
    "entry_example.ml": ("candidate_example_reads", "candidate_example_write_code",
                         "candidate_example_write_num", "candidate_example_other"),
    "reset_stream.ml": ("sha256_standard_iv", "SHA256_STANDARD_IV_RESTART"),
    "stream_input.ml": ("SHA_STREAM_MASK", "SHA_STREAM_SPLIT", "SHA_STREAM_CODE_IMAGE", "SHA_STREAM_MEMCPY_IMAGE"),
    "stream_partial.ml": ("SHA256_BUFFER_APPEND",),
    "stream_refill.ml": ("SHA256_REFILL_COMPRESS_IMAGE", "SHA256_REFILL_SOURCE_SPLIT"),
    "stream_update.ml": ("SHA256_REFILL_RADIX", "SHA256_REFILL_UPDATE"),
    "sha_methods_padding.ml": ("SHA_PADDING_CURSOR_ARITH",),
    "final_padding_value.ml": ("SHA256_PAD_LENGTH_BITS", "SHA256_READ_BYTES_JOIN", "SHA256_ALL_ZERO_BYTES",
                               "sha256_zero_halves", "sha256_zero_memset_case", "CANDIDATE_MEMSET_BOUNDED_ZERO",
                               "SHA256_READ_NUM_8", "SHA256_READ_NUM_16", "SHA256_ZERO_BYTES_PREFIX",
                               "SHA256_MARKED_ZERO_BYTES"),
    "result_bytes.ml": ("sha256_pack4", "sha256_digest_at", "sha256_digest_num", "SHA256_DIGEST_VALUE",
                        "SHA256_STATE_PACKED"),
    "result_digest.ml": ("sha256_result_returned",),
    "hash_transcript_words.ml": ("HASH_TRANSCRIPT_READ_WORDS",),
    "hash_public_key.ml": ("noise_handshake_public_hash", "HASH_PUBLIC_BLOCK_VALUE", "HASH_PUBLIC_DIGEST_WORD"),
}


def declaration(file, name):
    source = (HERE / file).read_text()
    matches = list(re.finditer(r"^let " + re.escape(name) + r"\b[^=\n]*\s*=.*?;;", source, re.M | re.S))
    if len(matches) != 1:
        raise ValueError(f"Expected one complete {file} declaration for {name}")
    return matches[0].group()


def write_shared(out):
    out.write_text("\n\n".join(declaration(file, name) for file, names in SHARED.items() for name in names) + "\n")
