"""Inputs shared by the offline auditor and the live replay."""
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE_COMMIT = "0e6cbc1c71fcb9c5df90a265e2eadf0ce09897b9"


def input_paths():
    paths = {HERE / name for name in ("pins.py", "replay.py", "replay.rs", "audit.py")}
    paths.update(ROOT / name for name in (
        "tee/rust-toolchain.toml", "scripts/bootstrap.sh", "proof/ideal-attestation/joint_routing.rs",
    ))
    # Follow the joint fixture's recorded build and proof inputs back to source.
    pending = [ROOT / "proof/padded-joint-schedule/replay-evidence.json"]
    while pending:
        manifest = pending.pop()
        if manifest in paths:
            continue
        paths.add(manifest)
        record = json.loads(manifest.read_bytes())
        for name in record.get("inputs_sha256", record.get("source_sha256", {})):
            # The application-length receipt records names relative to its own directory.
            path = (ROOT if "/" in name else manifest.parent) / name
            if path.suffix == ".json":
                pending.append(path)
            else:
                paths.add(path)
    return sorted(paths)
