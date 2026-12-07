"""Bind the archived destructor and direct-call HOL inputs to the revised ARM64 client."""
import argparse
import json
from pathlib import Path
import tempfile

import request_handoff as request

PARENT = "dba43994a2fd3177fd436144aa1c79124bf8ef4b846ae47c63d875d6c957ea95"


def materials(binding, root, path, expected, directory):
    data = path.read_bytes()
    request.require(request.sha(data) == expected, "unexpected client executable")
    directory.mkdir()
    _, linked = binding.bind(root, data, directory)
    return linked, {p.name: p.read_bytes() for p in directory.glob("*.bin")}


def verify(stock, revised):
    root = Path(__file__).resolve().parents[2]
    directory = root / "proof/native-client-buffer-wipe"
    raw = (directory / "evidence.json").read_bytes()
    request.require(request.sha(raw) == PARENT, "unexpected archived proof")
    parent = json.loads(raw)
    for name, expected in (parent["inputs_sha256"] | parent["parents_sha256"]).items():
        request.require(request.sha((root / name).read_bytes()) == expected, "different input " + name)
    binding = request.load(directory / "binding.py", "client_wipe_binding")
    with tempfile.TemporaryDirectory() as tmp:
        old, arrays = materials(binding, root, stock, parent["images"]["client"], Path(tmp) / "stock")
        new, revised_arrays = materials(binding, root, revised, request.REVISED, Path(tmp) / "revised")
    request.require(old == parent["linked"], "different archived proof layout")
    request.require(arrays == revised_arrays and len(arrays) == 11, "different HOL code inputs")
    # Main also contains operations beyond the six direct BLs checked in drop.ml.
    for field in old.keys() - {"main_sha256"}:
        request.require(new[field] == old[field], "different bound destructor or call " + field)
    return {"checker_sha256": request.sha(Path(__file__).read_bytes()), "parent_sha256": PARENT,
            "client_sha256": request.REVISED, "linked": new, "scope": parent["scope"],
            "identical_hol_inputs": {name: request.sha(blob) for name, blob in arrays.items()},
            "imported_hol_statements": parent["statement_sha256"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("revised", type=Path)
    print(json.dumps(verify(**vars(parser.parse_args())), indent=2, sort_keys=True))
