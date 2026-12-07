"""Strictly replay the V2 simulator, disclosure bridges, and Noise extraction."""
import json
from pathlib import Path
import runpy
import tempfile
from time import perf_counter

PROOF = Path(__file__).resolve().parent
ROOT = PROOF.parent
EXTRACT = "padded-public-salt-extract"
CHECKS = (EXTRACT, "padded-raw-common-simulator", "padded-prompt-acceptance",
          "padded-captured-disclosures")


def replay(work):
    article = {name: runpy.run_path(str(PROOF / name / "check.py")) for name in CHECKS}
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    sha = rank["sha"]
    boundary_inputs = {
        path: sha(path) for path in sorted((ROOT / "tee/boundary/src").rglob("*.rs"))
    }

    started = perf_counter()
    prepared = article[EXTRACT]["imports"](work)
    elapsed = {"shared_imports": perf_counter() - started}
    _, _, _, _, boundary, roster, _, _, closure = prepared
    exports = {
        **{boundary / name: sha(boundary / name)
           for name in ("confined_boundary.vir", "libconfined_boundary.rlib")},
        **{roster / name: digest for name, digest in closure["exports_sha256"].items()},
    }
    shared_pins = {**boundary_inputs, **exports,
                   **{ROOT / name: digest for name, digest in closure["inputs_sha256"].items()}}

    def validate():
        for path, expected in shared_pins.items():
            if sha(path) != expected:
                raise ValueError(f"shared proof input changed: {path}")

    receipts = {}
    for name, checker in article.items():
        validate()
        directory = work / name
        directory.mkdir()
        started = perf_counter()
        if name == EXTRACT:
            receipts[name] = checker["verify"](directory, prepared)
        else:
            receipts[name] = checker["check"](directory, prepared)
        elapsed[name] = perf_counter() - started
    validate()
    return {
        "shared_exports_sha256": {path.name: digest for path, digest in exports.items()},
        "elapsed_seconds": {name: round(seconds, 3) for name, seconds in elapsed.items()},
        "receipts": receipts,
    }


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-v2-frontier-") as directory:
        print(json.dumps(replay(Path(directory)), indent=2, sort_keys=True))
