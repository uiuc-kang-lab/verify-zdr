"""Replay the client key schedule and authenticated tag route on the revised ELF."""
import json
from pathlib import Path
import re
import sys

import request_seal as seal

HERE = Path(__file__).resolve().parent
ARTICLES = HERE.parents[1] / "experiments/static-sha256"
sys.path.append(str(ARTICLES))
import arm_model
import check_primitives as primitives
import client_open_relink as opened
import client_snow_prefix as prefix
import client_snow_relink as snow

TARGETS = ("CLIENT_SNOW_DECRYPT_KEY_DERIVATION", "CLIENT_AEAD_VERIFY_AND_ROUTE")
PARENT = "ca67ce14c0ef058c086db2e25ad57742c716a0da8a1bb2131abb8d52c4a87828"


def article(work):
    entry = work / "client_snow_entry.ml"
    prefix.write(entry)
    files = [entry, ARTICLES / "client_snow_block_zero.ml", *snow.write(work), *opened.write(work)]
    declarations = {}
    for path in files:
        for match in re.finditer(r"^let (\w+)\b.*?;;", path.read_text(), re.M | re.S):
            name = match[1]
            if name in declarations:
                raise ValueError("ambiguous article declaration " + name)
            declarations[name] = match[0]

    # Include each referenced binding in its original article order. The kernel
    # still has to elaborate every declaration and check both closed theorems.
    selected = set()
    pending = list(TARGETS)
    while pending:
        name = pending.pop()
        if name in selected:
            continue
        selected.add(name)
        tokens = set(re.findall(r"\b\w+\b", declarations[name]))
        pending.extend(tokens.intersection(declarations).difference(selected))
    body = "\n\n".join(src for name, src in declarations.items() if name in selected)
    path = work / "revised_open.ml"
    path.write_text('needs "arm/proofs/base.ml";;\n' + body + "\n")
    return path


def prepare(artifact, work):
    parent = seal.archived(HERE.parent / "model-decoder/client_response_open_evidence.json", PARENT)
    image = artifact.read_bytes()
    seal.require(seal.digest(image) == seal.REVISED, "different revised ELF")
    source = article(work)
    names = {s.lower() for s in re.findall(r'"ZDR_CAND_(\w+)_BIN"', source.read_text())}
    required = {"chacha_apply", "chacha_block", "poly_key", "client_decrypt",
                "client_snow_encrypt", "client_detached_decrypt", "client_stream_apply", "client_tag_byte"}
    seal.require(names == required, "different byte-list dependencies")
    original = dict(parent["symbols"])
    original.update(json.loads((ARTICLES / "client-writer-layout.json").read_bytes()))
    layout = {}
    for name in sorted(names):
        row = original[name].copy()
        linked = seal.section(image, int(row["pc"], 16), row["bytes"], 5)
        row["sha256"] = seal.digest(linked)
        layout[name] = row
    manifest = work / "revised-layout.json"
    manifest.write_text(json.dumps(layout, indent=2))
    # bind_code checks the symbol names and aliases as well as their extents.
    primitives.integration.bind_code(artifact, work, seal.REVISED, layout)
    return parent, source, manifest


def linked_constants(image, layout):
    sigma = seal.section(image, 0x201200, 16, 4)
    seal.require(sigma == b"expand 32-byte k", "different linked ChaCha constant")
    return {"chacha_sigma": {"pc": "0x201200", "bytes": len(sigma), "sha256": seal.digest(sigma)}}


def replay(artifact, tools, work, expected, fetch, timeout):
    seal.require(expected == seal.REVISED, "the article is specific to the revised client")
    parent, source, manifest = prepare(artifact, work)
    result = primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=[source],
        machine=TARGETS, conditional=(), tables={}, values=(), shared_symbols=(),
        manifests=[manifest], constants=linked_constants, model=arm_model,
        inputs=[Path(__file__), Path(seal.__file__), Path(arm_model.__file__), arm_model.LOCK, arm_model.PATCH,
                Path(prefix.__file__), Path(snow.__file__), Path(opened.__file__), Path(snow.shared.__file__),
                opened.DECLARATIONS, snow.DECLARATIONS, HERE.parent / "model-decoder/client_response_open_evidence.json"])
    for name in TARGETS:
        digest = seal.digest(result["theorems"][name].encode())
        seal.require(digest == parent["hol_statement_sha256"][name], "different statement " + name)
    return result


if __name__ == "__main__":
    sys.exit(primitives.integration.run_cli(replay, __doc__, HERE.parents[1] / "target/v2-open-kernel", seal.REVISED))
