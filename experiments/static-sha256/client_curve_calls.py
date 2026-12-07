"""Specialize the verified Snow and Noise call sites to the selected client's link map."""

import json
from pathlib import Path
import re

import client_initial_sha_methods as methods

HERE = Path(__file__).resolve().parent
ARTICLES = HERE / "client-curve-call-articles.json"
SYMBOLS = {
    "ZDR_CAND_SNOW_DH_BIN": "CLIENT_SNOW_DH",
    "ZDR_CAND_MONT_ZEROIZE_BIN": "CLIENT_MONT_ZEROIZE",
    "ZDR_CAND_DH_ADAPTER_BIN": "CLIENT_WRITER_DH",
    "ZDR_CAND_SNOW_SET_BIN": "CLIENT_SNOW_SET",
    "ZDR_CAND_PUBLIC_ADAPTER_BIN": "CLIENT_PUBLIC_ADAPTER",
    "ZDR_CAND_SNOW_PUBKEY_BIN": "CLIENT_SNOW_PUBKEY",
}
LINK = {
    "0x202d38": "0x22e340", "0xb0ea80": "0x513550", "0xb0ed6c": "0x5139b8",
    "0xb41b34": "0x5141bc", "0xb41bd0": "0x514258", "0xb4555c": "0x517edc",
    "0xb8d220": "0x56c2f0", "0xbae3e8": "0x5f0c20", "0xbae418": "0x5f0c50",
    "0xbae428": "0x5f0c60", "0xbae438": "0x5f0c70", "0xb41ce0": "0x514368",
    "14732": str(0x517edc - 0x514258), "14820": str(0x517e98 - 0x5141bc),
    "17256": str(0x51881c - 0x5141bc), "308816": str(0x56c2f0 - 0x514258),
}


def name(selected):
    if selected in ("NOISE_DH_LANES", "noise_dh_lanes"):
        return selected
    if selected.isupper():
        return "CLIENT_" + selected.removeprefix("CANDIDATE_")
    return "client_" + selected.removeprefix("candidate_")


def public_frame(source):
    # The selected public-key adapter uses an 80-byte frame with six saves starting at byte 32.
    source = source.replace("(sp,112)", "(sp,80)").replace("(word pc,312)", "(word pc,304)")
    source = source.replace("(word 112)", "(word 80)")
    slots = {str(i): str(i - 32) for i in (64, 72, 80, 88, 96, 104)}
    return re.sub(r"\(word (64|72|80|88|96|104)\)\)\) s=",
                  lambda match: "(word " + slots[match[1]] + "))) s=", source)


def write(work):
    articles = json.loads(ARTICLES.read_text())
    renames = {n: name(n) for names in articles.values() for n in names}
    renames.update({n: f"ZDR_CAND_{v}_BIN" for n, v in SYMBOLS.items()})
    renames.update(LINK)
    token = re.compile(r"\b(?:" + "|".join(map(re.escape, renames)) + r")\b")
    definitions = []
    for article, names in articles.items():
        for n in names:
            source = methods.declaration(article, n)
            if n == "CANDIDATE_PUBLIC_INSTALL":
                source = public_frame(source)
            definitions.append(token.sub(lambda hit: renames[hit[0]], source))
    target = work / "client_curve_call_sites.ml"
    target.write_text("\n\n".join(definitions) + "\n")
    return target
