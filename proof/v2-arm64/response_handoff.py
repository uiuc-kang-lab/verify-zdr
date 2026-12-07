"""Verify response reads and their handoff to the authenticated open on the revised ARM64 client."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

import request_handoff as request


def verify(stock, revised):
    root = Path.cwd()
    prior_path = Path(__file__).with_name("request-handoff.json")
    prior = json.loads(prior_path.read_bytes())
    require = request.require
    require(request.sha(prior_path.read_bytes()) == "3da5b1e568217e0987f237a75b6b4ef8184cfe17f79678a446a1a9f178310d62"
            and request.sha(Path(request.__file__).read_bytes()) == prior["checker_sha256"], "different request handoff")
    parent, writers, _ = request.pinned_sources(root, stock, revised)
    image = revised.read_bytes()
    checks = {}
    with tempfile.TemporaryDirectory() as folder:
        stage = Path(folder)
        pins = request.staged(root, stage, writers)
        require(pins == prior["checked_source_sha256"], "different relocated source")
        sys.path[:0] = [str(stage / "model-decoder"), str(root / "proof/model-decoder")]
        from client_transport_handoff import response_open
        from client_transport_handoff_io import cursor, setup
        for name, original in parent["cuts"].items():
            if name in prior["request_cases"]:
                continue
            family, *args = name.split("/")
            if family == "response":
                require(args == ["open"], "unexpected response handoff")
                result = response_open(image)
            elif family == "setup":
                require(args[0] in ("accepted_length", "invalid_length"), "unexpected length check")
                result = setup(image, args[0])
            else:
                require(family in ("response_header", "response_body"), "unexpected read")
                mode, event, callbacks = args
                result = cursor(image, family, event, mode, callbacks)
            require(result["obligations"] == original["obligations"]
                    and result["unsat_batches"] == original["unsat_batches"]
                    and min(result["unsat_batches"].values()) > 0
                    and result.get("ordinary_calls") == original.get("ordinary_calls"), "different response proof " + name)
            checks[name] = result
    require(len(checks) == 35 and set(checks) | set(prior["request_cases"]) == set(parent["cuts"]), "incomplete transport coverage")
    return {"request_handoff_sha256": request.sha(prior_path.read_bytes()), "client_sha256": request.REVISED,
            "checker_sha256": request.sha(Path(__file__).read_bytes()), "response_cases": checks}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("revised", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.stock, args.revised), sort_keys=True, indent=2))
