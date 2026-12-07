"""Qualify the revised ARM64 client's SHA-256 receipt over its complete response ciphertext."""
import argparse
import json
from pathlib import Path
import sys

import request_seal as seal

PARENT = "924e20a68823777872e8d881a3bdb5b458c4996539fb43ce633e935b803edb55"
OLD_WRAPPER = "6c76b918869767e68057efa4f28720609b65b5c14eb63e7310187ab5e709ccdc"


def branch_to(image, pc):
    opcode = int.from_bytes(seal.section(image, pc, 4, 5), "little")
    seal.require(opcode >> 26 == 0b100101, f"expected BL at {pc:#x}")
    offset = (opcode & 0x3ffffff) << 2
    return pc + offset - ((1 << 28) if offset & (1 << 27) else 0)


def verify(stock, revised):
    parent = seal.archived(seal.DECODER / "response_digest_evidence.json", PARENT)
    for name, expected in parent["inputs_sha256"].items():
        seal.require(seal.digest((seal.ROOT / name).read_bytes()) == expected, "different input " + name)
    sys.path.insert(0, str(seal.DECODER))
    import check_response_digest as proof
    from response_digest_machine import cut

    images = [stock.read_bytes(), revised.read_bytes()]
    seal.require([seal.digest(i) for i in images] == [seal.STOCK, seal.REVISED], "different client ELF")
    seal.require(proof.version("triton-library") == parent["triton"], "different Triton version")
    terms = proof.prerequisites()
    seal.require(terms == parent["imported_hol_statement_sha256"], "different numerical imports")
    base = proof.CLIENT
    current = base._replace(copy=0x56c310, clear=0x56c4a0)
    size = base.after_prefix + 232 - base.entry
    old, new = [seal.section(i, base.entry, size, 5) for i in images]
    seal.require(seal.digest(old) == OLD_WRAPPER == parent["profiles"]["client"]["entry_bytes_sha256"],
                 "different stock wrapper")
    changed = {base.entry + i for i in range(0, size, 4) if old[i:i+4] != new[i:i+4]}
    seal.require(changed == {0x38f034, 0x38f098}, "unexpected wrapper edits")
    for image, linked in zip(images, (base, current)):
        for pc, dest in ((0x38f034, linked.copy), (0x38f098, linked.clear), (linked.receipt_call, linked.entry)):
            seal.require(branch_to(image, pc) == dest, f"different call target at {pc:#x}")
        seal.require(seal.section(image, linked.iv, 32, 4) == proof.IV, "different SHA-256 IV")
    layout = json.loads((proof.OWNED / "layout.json").read_bytes())
    helpers = {}
    for name, field in (("compress256", "compress"), ("memcpy", "copy"), ("memset", "clear")):
        row = layout[name]
        pcs = [getattr(linked, field) for linked in (base, current)]
        for image, pc in zip(images, pcs):
            seal.require(seal.digest(seal.section(image, pc, row["bytes"], 5)) == row["sha256"], "different " + name)
        helpers[name] = {"revised_pc": hex(pcs[1]), "bytes": row["bytes"], "sha256": row["sha256"]}
    results = []
    partitions = sorted({(n >= 64, n % 64) for n in range(proof.MINIMUM, proof.MAXIMUM + 1)})
    for prefix, residue in partitions:
        trace = cut(images[1], residue, prefix, current)
        results.append(trace)
    stock_rows = parent["profiles"]["client"]["length_partitions"]
    seal.require(len(results) == len(stock_rows) == 102, "incomplete padding cases")
    for (prefix, residue), result, reference in zip(partitions, results, stock_rows, strict=True):
        branch = reference[0]
        trace = parent["profiles"]["client"]["native_traces"][branch]
        seal.require(reference[1] == residue and branch.startswith("with_prefix/") == prefix
                     and trace["calls"] == result["calls"] and trace["instructions"] == result["instructions"],
                     "different native path or call sequence")
        batches = result["unsat_batches"]
        seal.require(result["obligations"] == reference[2] and batches == dict(zip(("Z3", "Bitwuzla"), reference[3:]))
                     and min(batches.values()) > 0, "different solver coverage")
    return {"checker_sha256": seal.digest(Path(__file__).read_bytes()), "stock_digest_sha256": PARENT,
            "client_sha256": seal.REVISED, "wrapper_sha256": seal.digest(new), "native_helpers": helpers,
            "imported_hol_statement_sha256": terms, "input_lengths": parent["input_lengths"],
            "partitions": [{"prefix": p, "remainder": r, **t} for (p, r), t in zip(partitions, results, strict=True)]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("revised", type=Path)
    print(json.dumps(verify(**vars(parser.parse_args())), sort_keys=True, indent=2))
