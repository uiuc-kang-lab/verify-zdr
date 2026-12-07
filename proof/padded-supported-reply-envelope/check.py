"""Strict replay of the V2 conditional bound with partially supported successors."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-common-host-envelope"
PINS = PARENT / "evidence.json"
CONTROLS = (
    ("keep_the_same_reply_without_successor_support", "equal_reply_needs_supported_successor",
     "a == b && supported(row.0.0, row.1.0, h.push(a))", "a == b"),
    ("executable_ignores_successor_support", "credit",
     "(Some(l), Some(r)) => l == r && row.certified_successor,", "(Some(l), Some(r)) => l == r,"),
    ("executable_ignores_reply_mismatch", "credit",
     "(Some(l), Some(r)) => l == r && row.certified_successor,",
     "(Some(_), Some(_)) => row.certified_successor,"),
)


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    driver = rank["load"]("supported_reply_driver", rank["BOUNDARY_CHECK"])
    reject = runpy.run_path(str(PROOF / "padded-prompt-acceptance/check.py"))["require_rejection"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolkit = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = json.loads(PINS.read_bytes())["inputs_sha256"]
    pins[str(PINS.relative_to(ROOT))] = sha(PINS)
    for path in (Path(__file__).resolve(), HERE / "supported.rs"):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def validate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed input: {name}")

    validate()
    lib = work / "lib.rs"
    with lib.open("w") as root:
        for name in sorted(pins):
            path = ROOT / name
            if path.suffix == ".rs":
                shutil.copyfile(path, work / path.name)
                root.write(f"pub mod {path.stem};\n")
    args = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
            "--rlimit", "40", "--triggers-mode", "silent"]
    mode = ["--no-cheating", "--compile"]
    count = driver.strict([*args, *mode, lib], work)
    rejected = [
        reject(driver, [*args, "--verify-only-module", "supported", "--verify-function", target, lib],
               work, work / "supported.rs", label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    validate()
    return {"verified": count, "rejected": rejected, "strict_flags": mode,
            "toolchain": toolkit, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="supported-reply-envelope-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
