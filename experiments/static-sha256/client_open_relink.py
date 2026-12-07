"""Instantiate the existing Snow decrypt proof with the selected client's machine code."""

import json
import re
from pathlib import Path

import client_snow_relink as snow

HERE = Path(__file__).resolve().parent
DECLARATIONS = HERE / "client-open-declarations.json"
KEY_ARTICLES = (
    (
        "aead_call.ml",
        "aead_noise_block_zero",
        "~key_ready:true true",
        "CLIENT_SNOW_DECRYPT_BLOCK_ZERO_READY",
    ),
    (
        "snow_poly_init.ml",
        "snow_poly_init_call",
        "true",
        "CLIENT_SNOW_DECRYPT_POLY_INIT",
    ),
    (
        "snow_key_derive.ml",
        "snow_derive_key",
        "true",
        "CLIENT_SNOW_DECRYPT_KEY_WITH_FMOV",
    ),
)
ABI = "snow_decrypt_caller_abi.ml"


def selected_names():
    groups = json.loads(DECLARATIONS.read_bytes())
    # This article consists solely of the preserved-register entry/return helpers.
    names = re.findall(r"^let (\w+)\b", (HERE / ABI).read_text(), re.MULTILINE)
    groups["abi"] = {ABI: names}
    return groups


def inputs():
    files = {f for group in selected_names().values() for f in group}
    return [HERE / f for f in sorted(files | {f for f, *_ in KEY_ARTICLES})]


def relocations(groups):
    _, names = snow.detached(json.loads(snow.DECLARATIONS.read_bytes()))
    names.update(
        {
            "aead_noise_decrypt_mc": "client_snow_decrypt_mc",
            "AEAD_NOISE_DECRYPT_EXEC": "CLIENT_SNOW_DECRYPT_EXEC",
            "ZDR_CAND_DALEK_BLACK_BOX_BIN": "ZDR_CAND_CLIENT_TAG_BYTE_BIN",
            "0xb41eac": "0x514534",
            "0xb46528": "0x518ea8",
            "CANDIDATE_SNOW_DECRYPT_EMPTY_ENTRY": "CLIENT_SNOW_DECRYPT_EMPTY_ENTRY",
            "CANDIDATE_SNOW_DECRYPT_POLY_INIT": "CLIENT_SNOW_DECRYPT_POLY_INIT",
            "CANDIDATE_SNOW_DECRYPT_BLOCK_ZERO_READY": "CLIENT_SNOW_DECRYPT_BLOCK_ZERO_READY",
            "CANDIDATE_SNOW_DECRYPT_KEY_DERIVATION": "CLIENT_SNOW_DECRYPT_KEY_DERIVATION",
        }
    )
    # These are concrete addresses within Snow or the detached decrypt method.
    for addr in (0xB420E0, 0xB421C0, 0xB44864, 0xB44A18, 0xB44A20):
        method = 0xB41EAC if addr < 0xB446C0 else 0xB446C0
        names[hex(addr)] = hex(int(names[hex(method)], 16) + addr - method)
    # Displacements in the existing proofs denote actual branch destinations.
    for origin, offsets in (
        (0xB41EAC, (308084, 10260)),
        (0xB446C0, (2464, 2812, 2756, 2820, 7784, 1556, -2432)),
    ):
        for delta in offsets:
            src, target = (
                int(names[hex(origin)], 16),
                int(names[hex(origin + delta)], 16),
            )
            if (target >= src) != (delta >= 0):
                raise ValueError("the selected call changed displacement sign")
            names[str(abs(delta))] = str(abs(target - src))
    names.update(
        {
            n: snow.client_name(n)
            for group in groups.values()
            for declarations in group.values()
            for n in declarations
        }
    )
    return names


def write(work):
    groups = selected_names()
    names = relocations(groups)

    def decl(file, name):
        return snow.replace(snow.shared.declaration(file, name), names)

    key = [
        ('let client_snow_decrypt_mc = define_word_list "client_snow_decrypt_mc"\n'
        ' (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_DECRYPT_BIN")));;\n'
        "let CLIENT_SNOW_DECRYPT_EXEC = ARM_MK_EXEC_RULE client_snow_decrypt_mc;;"),
        decl("snow_decrypt_entry.ml", "CANDIDATE_SNOW_DECRYPT_EMPTY_ENTRY"),
    ]
    for file, name, args, result in KEY_ARTICLES:
        key.extend((decl(file, name), f"let {result} = {name} {args};;"))
    key.append(
        "let CLIENT_SNOW_DECRYPT_KEY_DERIVATION = "
        "REWRITE_RULE[CANDIDATE_CHACHA20_SCALAR_FMOV] CLIENT_SNOW_DECRYPT_KEY_WITH_FMOV;;"
    )
    output = {"key": key}
    for section in ("compare", "computed", "native", "final", "abi"):
        output[section] = [
            decl(f, n)
            for f, theorem_names in groups[section].items()
            for n in theorem_names
        ]
    paths = []
    for section, statements in output.items():
        path = work / f"client_open_{section}.ml"
        path.write_text("\n\n".join(statements) + "\n")
        paths.append(path)
    return paths
