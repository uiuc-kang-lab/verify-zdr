"""Relocate the radix-16 fixed-base proof to the selected ARM64 client."""

import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PROJECTION = HERE / "client-edwards-relocations.json"
LAYOUT = HERE / "client-edwards-layout.json"
PAGE = HERE / "client_fixed_base_page.ml"


def sources(work):
    projection = json.loads(PROJECTION.read_text())
    names = projection["substitutions"]
    pattern = re.compile(r"\b(?:" + "|".join(map(re.escape, names)) + r")\b")
    articles = []
    for name in projection["articles"]:
        source = (HERE / name).read_text()
        if name in ("edwards_fixed_base.ml", "edwards_fixed_scalar_live.ml"):
            # The service uses a PC-relative ADR at this site. The selected client
            # computes the same table pointer with a page-relative ADRP and ADD.
            original = "RULE_ASSUM_TAC(REWRITE_RULE[GSYM (ASSUME `table:int64=word(pc+18446744073709091508)`)]) THEN"
            if source.count(original) != 1:
                raise ValueError(f"unexpected fixed-base table load in {name}")
            source = source.replace(original, "CLIENT_FIXED_BASE_PAGE_TAC loc THEN")
        articles.append(pattern.sub(lambda hit: names[hit[0]], source))
    program = work / "client_edwards_native.ml"
    program.write_text("\n".join(articles))
    return (PAGE, program)
