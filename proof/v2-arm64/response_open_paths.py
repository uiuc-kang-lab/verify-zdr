"""Replay the archived response authentication cutpoints on the revised ARM64 client."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

import request_handoff as request


def verify(stock, revised):
    root = Path.cwd()
    source = root / "proof/model-decoder"
    receipt = source / "client_response_open_evidence.json"
    request.require(request.sha(receipt.read_bytes()) == "ca67ce14c0ef058c086db2e25ad57742c716a0da8a1bb2131abb8d52c4a87828", "different authentication parent")
    parent = json.loads(receipt.read_bytes())
    for name, digest in parent["input_sha256"].items():
        request.require(request.sha((root / name).read_bytes()) == digest, "different authentication source " + name)
    _, writers, _ = request.pinned_sources(root, stock, revised)
    caller_path = Path(__file__).with_name("request-handoff.json")
    caller = json.loads(caller_path.read_bytes())
    request.require(request.sha(caller_path.read_bytes()) == "3da5b1e568217e0987f237a75b6b4ef8184cfe17f79678a446a1a9f178310d62"
                    and caller["checker_sha256"] == request.sha(Path(request.__file__).read_bytes()), "different caller proof")
    image = revised.read_bytes()
    with tempfile.TemporaryDirectory() as folder:
        stage = Path(folder)
        request.require(request.staged(root, stage, writers) == caller["checked_source_sha256"], "different relocated inputs")
        module = stage / "model-decoder/client_response_open.py"
        module.write_text(request.rewrite(module.read_text(), {"0x56c2f0": "0x56c310", "0x56c480": "0x56c4a0"}))
        sys.path[:0] = [str(module.parent), str(source)]
        from client_response_open import route
        from client_response_auth import entry, block, tail
        from client_response_stream import zero_bulk, tail as stream_tail
        paths = {"public/tag_match": route(image, True), "public/tag_difference": route(image, False)}
        for function, label in ((entry, "empty_ad_entry"), (block, "full_block_induction")):
            for flag in (False, True):
                paths[f"poly/{label}/{int(flag)}"] = function(image, flag)
        paths.update({f"poly/tail/{i}": tail(image, i) for i in range(16)})
        paths["chacha/zero_bulk"] = zero_bulk(image)
        paths.update({f"chacha/tail/{i}": stream_tail(image, i) for i in range(64)})
        staged_digest = request.sha(module.read_bytes())
    request.require(paths.keys() == parent["trace"].keys(), "incomplete authentication route")
    for name, row in paths.items():
        old = parent["trace"][name]
        request.require(row["obligations"] == old["obligations"] and row["unsat_batches"] == old["unsat_batches"]
                        and min(row["unsat_batches"].values()) > 0, "different symbolic obligations " + name)
    return {"client_sha256": request.REVISED, "checker_sha256": request.sha(Path(__file__).read_bytes()),
            "stock_open_sha256": request.sha(receipt.read_bytes()), "relocated_open_sha256": staged_digest, "paths": paths}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("revised", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.stock, args.revised), sort_keys=True, indent=2))
