"""Check when the revised ARM64 client attempts a receipt and what it returns privately."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

import request_handoff as request


def verify(stock, revised):
    root = Path.cwd()
    _, writers, _ = request.pinned_sources(root, stock, revised)
    original = json.loads(writers.PRIOR.read_bytes())
    existing = json.loads((root / request.RECEIPT).read_bytes())
    image = revised.read_bytes()
    with tempfile.TemporaryDirectory() as directory:
        stage = Path(directory)
        pins = writers.stage(stage)
        request.require(pins == existing["relocated_verifiers_sha256"], "different receipt verifier")
        sys.path[:0] = [str(stage / "model-decoder"), str(writers.DECODER)]
        from client_application_verdict import awaiting_owner, decision

        owner = awaiting_owner(image)
        checks = {}
        for name, reference in original["native_decisions"].items():
            case, *suffix = name.split("/")
            request.require(suffix in ([], ["receipt_io_error"]), "unknown decision mode")
            result = decision(image, case, "io_error" if suffix else "complete")
            for field in ("instructions", "obligations", "unsat_batches", "public_calls"):
                request.require(result[field] == reference[field], f"different {name} {field}")
            checks[name] = result
    for result in [owner, *checks.values()]:
        request.require(result["obligations"] > 0 and set(result["unsat_batches"]) == {"Z3", "Bitwuzla"}
                        and min(result["unsat_batches"].values()) > 0, "missing solver checks")
    for field in ("instructions", "obligations", "unsat_batches", "id_preserving_instructions"):
        request.require(owner[field] == original["awaiting_owner"][field], "different request owner proof")
    request.require(len(checks) == 19, "incomplete decision coverage")
    return {
        "checker_sha256": request.sha(Path(__file__).read_bytes()),
        "request_staging_sha256": request.sha(Path(request.__file__).read_bytes()),
        "client_sha256": request.REVISED, "stock_verdict_sha256": writers.PINS[writers.PRIOR],
        "receipt_writer_sha256": request.PINS[request.RECEIPT],
        "awaiting_owner": owner, "native_decisions": checks,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("revised", type=Path)
    print(json.dumps(verify(**vars(parser.parse_args())), sort_keys=True, indent=2))
