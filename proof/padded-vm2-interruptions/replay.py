"""Run the six local socket interruptions and emit the checked evidence as JSON."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
from unittest.mock import patch

from audit import verify_report
from pins import HERE, ROOT, SOURCE_COMMIT, input_paths

JOINT = HERE.parent / "padded-joint-schedule"
spec = importlib.util.spec_from_file_location("joint_replay", JOINT / "replay.py")
joint = importlib.util.module_from_spec(spec)
spec.loader.exec_module(joint)

SUMMARY = "6 two-worker TCP interruptions, 6 private deliveries and 6 separately confirmed receipts"


def peer(source):
    # Reuse the qualified connection factory and its two socket adapters.
    connection, marker, _ = joint.peer(source).partition("use serde_json::{json,Value};")
    if not marker:
        raise ValueError("joint fixture no longer has the expected connection boundary")
    return connection + (HERE / "replay.rs").read_text()


def run(work):
    paths = input_paths()
    pins = {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest() for path in paths}
    # Bind the inherited sources to the tested handoff, including the staged tee crates.
    inherited = [path.relative_to(ROOT) for path in paths if path.parent != HERE]
    subprocess.run(["git", "diff", "--quiet", SOURCE_COMMIT, "--", "tee", "Cargo.toml",
                    "src", *inherited], cwd=ROOT, check=True)
    trace = work / "trace.json"
    with patch.dict(os.environ, {"FV_VM2_TRACE": str(trace), "RUSTUP_TOOLCHAIN": "1.100.0"}):
        result = joint.fixture.run(work, "vm2_interruptions", peer, [SUMMARY], [])
    for name, digest in result["inputs_sha256"].items():
        if pins.get(name) != digest:
            raise ValueError(f"unexpected staged input {name}")
    report = {"source_commit": SOURCE_COMMIT, "inputs_sha256": pins,
              "rows": result["rows"], "capture": json.loads(trace.read_bytes())}
    verify_report(report)
    return report


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(run(Path(tmp)), indent=2, sort_keys=True))
