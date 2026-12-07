"""Verify the timing concentration lower bound with inclusive deadlines."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RANK = HERE.parent / "padded-rank-joint-law/check.py"
REJECT = HERE.parent / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "concentration.rs"
DEADLINE = HERE.parent / "padded-admitted-dialogue/deadline.rs"
ARCHIVE = DEADLINE.with_name("deadline-evidence.json")
ARCHIVE_SHA256 = "e47f0a9753ec0aac7bc9c0d77e3e928e1e38dc228741b325c66528a3de6cb02d"
WITNESS_PINS = {
    "witness.py": "e7183df6deb3ab20d6c8c6258dd6e6b6d6e5be33d623ff2ad7f1b324446e7087",
    "test_witness.py": "a76e72557480f24df9a7bb8e0e0b37c898091fba32c4118471e3d52169e9aef9",
}


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("timing_concentration", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    pins = {
        str(path.relative_to(ROOT)): rank["sha"](path)
        for path in (SOURCE, HERE / "check.py", RANK, REJECT, rank["BOUNDARY_CHECK"])
    }

    strict = ["--no-cheating", "--compile"]
    if rank["sha"](ARCHIVE) != ARCHIVE_SHA256:
        raise ValueError("changed original deadline receipt")
    archive = json.loads(ARCHIVE.read_bytes())
    if archive["strict_flags"] != strict or archive["verified"] <= 0:
        raise ValueError("unverified original deadline receipt")
    deadline_name = str(DEADLINE.relative_to(ROOT))
    pins.update(archive["inputs_sha256"])
    pins[str(ARCHIVE.relative_to(ROOT))] = ARCHIVE_SHA256
    pins.update({str((HERE / name).relative_to(ROOT)): digest for name, digest in WITNESS_PINS.items()})

    def authenticate():
        for name, digest in pins.items():
            if rank["sha"](ROOT / name) != digest:
                raise ValueError(f"changed proof source: {name}")

    authenticate()
    if deadline_name not in archive["inputs_sha256"]:
        raise ValueError("archive does not bind the original deadline source")
    local = work / SOURCE.name
    shutil.copyfile(SOURCE, local)
    shutil.copyfile(DEADLINE, work / DEADLINE.name)
    lib = work / "lib.rs"
    lib.write_text("pub mod deadline;\npub mod concentration;\n")
    flags = [verifier, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent"]
    count = driver.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    controls = [
        reject(driver, [*flags, "--verify-only-module", "concentration", "--verify-function", target, lib],
               work, local, label, target, old, new)
        for label, target, old, new in (
            ("treat_band_start_equal_to_deadline_as_after", "band_at_deadline",
             "    if a < first {\n        let later", "    if a <= first {\n        let later"),
            ("omit_the_late_or_never_lower_bound", "concentration_gap",
             "        q <= late_or_never(real_trace, b),\n", ""),
        )
    ]
    tests = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover", "-s", str(HERE),
                            "-p", "test_witness.py"], cwd=ROOT, capture_output=True, text=True)
    if tests.returncode:
        raise ValueError(tests.stdout + tests.stderr)
    authenticate()
    return {"verified": count, "rejected": controls, "strict_flags": strict,
            "toolchain": identity, "inputs_sha256": pins, "witness_tests": "passed"}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-v2-timing-concentration-") as tmp:
        print(json.dumps(check(Path(tmp)), indent=2, sort_keys=True))
