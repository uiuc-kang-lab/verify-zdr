"""Verify timing-bracket certificates with the original stopped host envelope."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-supported-reply-envelope/evidence.json"
CONTROLS = (
    ("replace_the_right_clock_with_the_left_clock",
     "permits(f.right.window, f.right.now, r)", "permits(f.right.window, f.left.now, r)"),
    ("ignore_pending_left_and_returned_right",
     "&& agrees(p, false, true) && agrees(p, true, false)", "&& agrees(p, true, false)"),
)


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    driver = rank["load"]("bracket_boundary", rank["BOUNDARY_CHECK"])
    guard = PROOF / "padded-prompt-acceptance/check.py"
    reject = runpy.run_path(str(guard))["require_rejection"]
    sha = rank["sha"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    pins = json.loads(PARENT.read_bytes())["inputs_sha256"]
    for path in (PARENT, guard, HERE / "agreement.rs", Path(__file__).resolve()):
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
    target = "joint_case_examples"
    rejected = [
        reject(driver, [*args, "--verify-only-module", "agreement", "--verify-function", target, lib],
               work, work / "agreement.rs", label, target, old, new)
        for label, old, new in CONTROLS
    ]
    validate()
    return {"verified": count, "rejected": rejected, "strict_flags": mode,
            "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-reply-bracket-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
