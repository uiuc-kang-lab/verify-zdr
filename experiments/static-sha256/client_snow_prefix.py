"""Replay the shared empty-copy proof and Snow encrypt prologue at the selected client addresses."""
import re
import client_initial_sha_methods as shared

ARTICLES = (("snow_decrypt_entry.ml", "CANDIDATE_SNOW_MEMCPY_EMPTY"),
            ("snow_encrypt_entry.ml", "CANDIDATE_SNOW_ENCRYPT_EMPTY_ENTRY"))


def write(path):
    names = {
        "CANDIDATE_SNOW_MEMCPY_EMPTY": "CLIENT_SNOW_MEMCPY_EMPTY",
        "CANDIDATE_SNOW_ENCRYPT_EMPTY_ENTRY": "CLIENT_SNOW_ENCRYPT_EMPTY_ENTRY",
        "snow_memcpy_mc": "candidate_memcpy_mc", "SNOW_MEMCPY_EXEC": "CANDIDATE_MEMCPY_EXEC",
        "SNOW_MEMCPY_IMAGE": "SHA_STREAM_MEMCPY_IMAGE",
        "aead_noise_encrypt_mc": "client_snow_encrypt_mc", "AEAD_NOISE_ENCRYPT_EXEC": "CLIENT_SNOW_ENCRYPT_EXEC",
        "306928": str(0x56c2f0 - 0x5149b8),
    }
    token = re.compile(r"\b(?:" + "|".join(names) + r")\b")
    start = ('let client_snow_encrypt_mc = define_word_list "client_snow_encrypt_mc"\n'
             ' (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_SNOW_ENCRYPT_BIN")));;\n'
             'let CLIENT_SNOW_ENCRYPT_EXEC = ARM_MK_EXEC_RULE client_snow_encrypt_mc;;\n')
    path.write_text(start + "\n\n".join(token.sub(lambda m: names[m[0]], shared.declaration(f, n)) for f, n in ARTICLES) + "\n")
