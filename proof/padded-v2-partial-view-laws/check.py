"""Verify partial terminal-view coverage against the original stopped mixtures."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
BASE = PROOF / "padded-v2-terminal-view-distance"
RECEIPT = "1d53222225ec3fe38b882de4ba9aa918e662e3dc38fcbdca12c90bc58b54221b"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(work):
    receipt = BASE / "evidence.json"
    if digest(receipt) != RECEIPT:
        raise ValueError("changed terminal-view distance receipt")
    base = json.loads(receipt.read_bytes())
    pins = base["inputs_sha256"].copy()
    pins[str(receipt.relative_to(ROOT))] = RECEIPT
    for path in (HERE / "partial.rs", HERE / "check.py"):
        pins[str(path.relative_to(ROOT))] = digest(path)
    for name, pin in pins.items():
        if digest(ROOT / name) != pin:
            raise ValueError(f"changed proof input {name}")
    predecessor = runpy.run_path(str(PROOF / "padded-v2-terminal-view-bound/check.py"))
    rank = runpy.run_path(str(predecessor["RANK"]))
    tool = Path(os.environ["ZDR_VERUS"])
    identity = rank["tools_identity"](tool)
    if identity["version"] != base["toolchain"]["version"] or identity["platform"]["os"] != "linux":
        raise ValueError("changed terminal-view toolchain")
    verifier = rank["load"]("partial_view_verifier", rank["BOUNDARY_CHECK"])
    lib = predecessor["stage"](work, pins, ("views",))
    with lib.open("a") as crate:
        for module, path in (("distance", BASE / "distance.rs"),
                             ("distance_application", BASE / "application.rs"),
                             ("partial", HERE / "partial.rs")):
            (work / (module + ".rs")).write_bytes(predecessor["staged_bytes"](path, pins))
            crate.write(f"pub mod {module};\n")
    flags = [tool, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, lib], work)
    controls = [
        ("partial", "partition", "credit_the_larger_arm", "        if x <= y { x } else { y }\n",
         "if x >= y { x } else { y }"),
        ("partial", "partition", "normalize_the_ideal_lower_count_by_the_wrong_arm",
         "let y = right(b.view) * l;\n        if", "let y = right(b.view) * r;\n        if"),
    ]
    rejected = [predecessor["rejected_control"](verifier, flags, work, lib, control) for control in controls]
    return dict(verified=count, strict_flags=strict, rejected=rejected, inputs_sha256=pins, toolchain=identity)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(check(Path(temp)), indent=2, sort_keys=True))
