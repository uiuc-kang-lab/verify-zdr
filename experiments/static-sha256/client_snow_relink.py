"""Relink the Noise empty-payload cipher articles against the selected ARM64 client."""
from pathlib import Path
import json
import re

import client_initial_sha_methods as shared

HERE = Path(__file__).resolve().parent
DECLARATIONS = HERE / "client-snow-crypto-declarations.json"
STREAM_SLICES = ("aead_stream_apply_mc", "AEAD_STREAM_START_EXEC", "AEAD_STREAM_LIMIT_EXEC",
                 "AEAD_STREAM_EMPTY_CALL_EXEC", "AEAD_STREAM_RETURN_EXEC")
STREAM_KEY = ("SNOW_STREAM_PARTIAL_EXEC", "CANDIDATE_SNOW_STREAM_COPY_KEY", "snow_chacha_row", "snow_key_raw",
              "snow_key_pad", "SNOW_CHACHA_ROW_FIELDS", "CANDIDATE_SNOW_STREAM_KEY_TAIL", "SNOW_STREAM_BULK_IMAGE",
              "SNOW_STREAM_BLOCK_IMAGE", "CANDIDATE_SNOW_STREAM_BLOCK_ZERO_WITH_FMOV")
STREAM_MATH = {"snow_chacha_row", "snow_key_raw", "snow_key_pad", "SNOW_CHACHA_ROW_FIELDS"}
FULL = {"snow_handshake_mac.ml": ("snow_handshake_tag", "SNOW_HANDSHAKE_TAG_RFC8439"),
        "snow_encrypt_full.ml": ("snow_encrypt_empty_handshake_with", "CANDIDATE_SNOW_ENCRYPT_EMPTY_HANDSHAKE",
                                 "CANDIDATE_SNOW_ENCRYPT_EMPTY_HANDSHAKE_RFC8439"),
        "snow_encrypt_public_abi.ml": ("snow_encrypt_writer_regs", "snow_encrypt_writer_slots", "snow_encrypt_writer_bank",
                                      "CANDIDATE_SNOW_ENCRYPT_ENTRY_SAVED", "CANDIDATE_SNOW_ENCRYPT_RESULT_RESTORED",
                                      "CANDIDATE_SNOW_ENCRYPT_POST_KEY_RESTORED", "CANDIDATE_SNOW_ENCRYPT_HANDSHAKE_WRITER_ABI")}
ADDRESSES = {
    "0xb42330": "0x5149b8", "0xb43d40": "0x5163d8", "0xb44118": "0x5167b0", "0xb44358": "0x5169f0",
    "0xb446c0": "0x516d58", "0xb44a84": "0x51711c", "0xb44cd4": "0x51736c", "0xb45060": "0x5179e0",
    "0xb45184": "0x517b04", "0xb451bc": "0x517b3c", "0xb451c4": "0x517b44", "0xb452e8": "0x517c68",
    "0xb8d220": "0x56c2f0", "0x2002f0": "0x201200",
    "0xb44bb8": hex(0x51711c+308), "0xb44c5c": hex(0x51711c+472), "0xb42628": hex(0x5149b8+760),
    "10068": str(0x51711c-0x5149b8), "1500": str(0x5179e0-0x51711c),
    "1848": str(0x517b3c-0x51711c), "1792": str(0x517b04-0x51711c),
    "1856": str(0x517b44-0x51711c), "306928": str(0x56c2f0-0x5149b8),
}


def client_name(name):
    return "CLIENT_"+name.removeprefix("CANDIDATE_") if name.isupper() else "client_"+name


def replace(source, mapping):
    tokens = re.compile(r"\b(?:" + "|".join(map(re.escape, mapping)) + r")\b")
    return tokens.sub(lambda match: mapping[match[0]], source)


def article_names():
    sections = json.loads(DECLARATIONS.read_text())
    return sorted(set(sections["shared"]) | set(sections["post"]) | set(FULL) | {
        "aead_stream_empty.ml", "snow_stream_key.ml", "snow_native_key.ml", "chacha_native_block.ml",
        "snow_chacha_state.ml", "snow_poly_init.ml", "snow_key_derive.ml",
    })


def common(sections):
    return "\n\n".join(shared.declaration(f, n) for f, names in sections["shared"].items() for n in names) + "\n"


def streams():
    articles = {"aead_stream_empty.ml": STREAM_SLICES, "snow_stream_key.ml": STREAM_KEY,
                "snow_native_key.ml": ("CANDIDATE_SNOW_STREAM_BLOCK_ZERO",)}
    mapping = {n: client_name(n) for names in articles.values() for n in names if n not in STREAM_MATH}
    mapping.update({"aead_stream_apply_mc": "client_snow_stream_mc",
                    "ZDR_CAND_AEAD_STREAM_APPLY_BIN": "ZDR_CAND_CLIENT_STREAM_APPLY_BIN", **ADDRESSES})
    for n in ("aead_stream_start_mc", "aead_stream_limit_mc", "aead_stream_empty_call_mc", "aead_stream_return_mc",
              "snow_stream_partial_mc"):
        mapping[n] = "client_"+n
    text = shared.declaration("chacha_native_block.ml", "CANDIDATE_CHACHA20_SCALAR_FMOV") + "\n"
    text += (HERE/"snow_chacha_state.ml").read_text() + "\n"
    for f, names in articles.items():
        for n in names:
            text += replace(shared.declaration(f, n), mapping)+"\n\n"
    return text


def encrypted_declaration(file, original, selected):
    text = shared.declaration(file, original).replace("let "+original+" decrypt =", "let "+selected+" =")
    text, count = re.subn(r"if decrypt\s+then\s+.*?\s+else\s+", "", text, count=1, flags=re.S)
    if count != 1 or "decrypt" in text:
        raise ValueError(f"cannot select the encrypt arm in {original}")
    return text


KEY_NAMES = {
    "aead_noise_encrypt_mc":"client_snow_encrypt_mc", "AEAD_NOISE_ENCRYPT_EXEC":"CLIENT_SNOW_ENCRYPT_EXEC",
    "AEAD_STREAM_START_EXEC":"CLIENT_AEAD_STREAM_START_EXEC", "aead_stream_apply_mc":"client_snow_stream_mc",
    "snow_memcpy_mc":"candidate_memcpy_mc", "SNOW_MEMCPY_IMAGE":"SHA_STREAM_MEMCPY_IMAGE",
    "CANDIDATE_SNOW_ENCRYPT_BLOCK_ZERO_READY":"CLIENT_SNOW_BLOCK_ZERO_CALL",
    "CANDIDATE_SNOW_ENCRYPT_EMPTY_ENTRY":"CLIENT_SNOW_ENCRYPT_EMPTY_ENTRY",
    "CANDIDATE_SNOW_MEMCPY_EMPTY":"CLIENT_SNOW_MEMCPY_EMPTY",
    **{n: client_name(n) for n in (
        "SNOW_STREAM_BULK_IMAGE", "SNOW_STREAM_BLOCK_IMAGE", "CANDIDATE_SNOW_STREAM_BLOCK_ZERO_WITH_FMOV",
        "CANDIDATE_SNOW_ENCRYPT_KEY_DERIVATION_WITH_FMOV", "CANDIDATE_SNOW_ENCRYPT_EMPTY_KEY_WITH_FMOV",
        "CANDIDATE_SNOW_ENCRYPT_POLY_INIT", "SNOW_POLY_KEY_IMAGE",
    )},
}


def keys():
    text = shared.declaration("snow_poly_init.ml", "snow_poly_pad_words")+"\n"
    text += shared.declaration("snow_poly_init.ml", "SNOW_POLY_KEY_IMAGE")+"\n"
    text += encrypted_declaration("snow_poly_init.ml", "snow_poly_init_call", "CLIENT_SNOW_ENCRYPT_POLY_INIT")+"\n"
    text += encrypted_declaration("snow_key_derive.ml", "snow_derive_key", "CLIENT_SNOW_ENCRYPT_KEY_DERIVATION_WITH_FMOV")+"\n"
    text += shared.declaration("snow_key_derive.ml", "CANDIDATE_SNOW_ENCRYPT_EMPTY_KEY_WITH_FMOV")+"\n"
    return replace(text, {**KEY_NAMES, **ADDRESSES}) + (
        "let CANDIDATE_CLIENT_SNOW_POLY1305_KEY = REWRITE_RULE[CANDIDATE_CHACHA20_SCALAR_FMOV] "
        "CLIENT_SNOW_ENCRYPT_EMPTY_KEY_WITH_FMOV;;\n")


def detached(sections):
    articles = [(f, n) for f, names in sections["post"].items() for n in names]
    mapping = {n: client_name(n) for _, n in articles}
    mapping.update({**KEY_NAMES, **ADDRESSES,
        **{n:client_name(n) for n in ("AEAD_STREAM_EMPTY_CALL_EXEC", "AEAD_STREAM_RETURN_EXEC", "AEAD_STREAM_LIMIT_EXEC")},
        "ZDR_CAND_AEAD_DETACHED_ENCRYPT_BIN":"ZDR_CAND_CLIENT_DETACHED_ENCRYPT_BIN",
        "ZDR_CAND_AEAD_DETACHED_DECRYPT_BIN":"ZDR_CAND_CLIENT_DETACHED_DECRYPT_BIN"})
    for f, n in articles:
        for window in re.findall(r'"(\w+_mc)"', shared.declaration(f,n)):
            mapping.setdefault(window, "client_"+window)
    output = []
    for f, n in articles:
        if n == "aead_detached_decrypt_mc":
            # The service article contains a service-specific literal instruction list.
            # The selected client's complete method bytes are bound by its ELF manifest.
            output.append('let client_aead_detached_decrypt_mc = define_word_list "client_aead_detached_decrypt_mc"\n'
                          ' (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_DETACHED_DECRYPT_BIN")));;')
        else:
            output.append(replace(shared.declaration(f,n), mapping))
    return "\n".join(output)+"\n", mapping


def returned(mapping):
    mapping = {**mapping, "CANDIDATE_SNOW_ENCRYPT_EMPTY_KEY":"CANDIDATE_CLIENT_SNOW_POLY1305_KEY",
               "CANDIDATE_SNOW_ENCRYPT_KEY_DERIVATION":"CLIENT_SNOW_ENCRYPT_KEY_DERIVATION"}
    for f, names in FULL.items():
        if f != "snow_handshake_mac.ml":
            mapping.update({n: client_name(n) for n in names})
    text = ("let CLIENT_SNOW_ENCRYPT_KEY_DERIVATION=REWRITE_RULE[CANDIDATE_CHACHA20_SCALAR_FMOV] "
            "CLIENT_SNOW_ENCRYPT_KEY_DERIVATION_WITH_FMOV;;\n")
    for f, names in FULL.items():
        for n in names:
            source = shared.declaration(f,n)
            if n == "snow_encrypt_writer_regs":
                source = source.replace("read X29 s = bank 29", r"read X28 s = bank 28 /\ read X29 s = bank 29")
            if n == "snow_encrypt_writer_slots":
                slot = "read (memory :> bytes64(word_add sp (word 512))) s = bank 29"
                source = source.replace(slot, r"read (memory :> bytes64(word_add sp (word 528))) s = bank 28 /\ " + slot)
            text += replace(source, mapping)+"\n\n"
    return text


def write(work):
    sections = json.loads(DECLARATIONS.read_text())
    post, mapping = detached(sections)
    outputs = {"shared": common(sections), "stream_key": streams(), "derived_key": keys(), "post": post,
               "return": returned(mapping)}
    paths = []
    for suffix, text in outputs.items():
        path = work / f"client_crypto_{suffix}.ml"
        path.write_text(text)
        paths.append(path)
    return paths
