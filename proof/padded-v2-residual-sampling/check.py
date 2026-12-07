"""Verify residual sampling after a sound finite census."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-v2-zero-miss-budget"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "residual.rs"


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("residual_sampling", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    parent_receipt = PARENT / "evidence.json"
    parent = json.loads(parent_receipt.read_bytes())
    strict = ["--no-cheating", "--compile"]
    if parent["strict_flags"] != strict or parent["verified"] <= 0 or parent["toolchain"] != identity:
        raise ValueError("unqualified finite population theorem")
    budget = PARENT / "budget.rs"
    path = str(budget.relative_to(ROOT))
    pins = {path: parent["inputs_sha256"][path]}
    for path in (SOURCE, Path(__file__).resolve(), parent_receipt, RANK, REJECT, rank["BOUNDARY_CHECK"]):
        pins[str(path.relative_to(ROOT))] = rank["sha"](path)

    def authenticate():
        for name, digest in pins.items():
            if rank["sha"](ROOT / name) != digest:
                raise ValueError(f"changed proof source: {name}")

    authenticate()
    for path in (budget, SOURCE):
        shutil.copyfile(path, work / path.name)
    lib = work / "lib.rs"
    lib.write_text("pub mod budget;\npub mod residual;\n")
    flags = [verifier, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent"]
    count = driver.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    controls = [
        reject(driver, [*flags, "--verify-only-module", "residual", "--verify-function", "sound_census", lib],
               work, work / SOURCE.name, label, "sound_census", anchor, "\n")
        for label, anchor in (
            ("treat_unqualified_units_as_certified_passing",
             "\n        &&& unit.status is KnownPassing ==> !unit.actual_failure\n"),
            ("treat_unqualified_units_as_certified_failing",
             "\n        &&& unit.status is KnownFailing ==> unit.actual_failure\n"),
        )
    ]
    controls.append(
        reject(driver, [*flags, "--verify-only-module", "residual", "--verify-function", "minimum_sample", lib],
               work, work / SOURCE.name, "claim_minimum_without_predecessor_failure", "minimum_sample",
               "        draws > 0 ==> !meets_risk(passing, population, (draws - 1) as nat, a, b),\n", "")
    )
    authenticate()
    return {"verified": count, "rejected": controls, "strict_flags": strict,
            "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-v2-residual-sampling-") as tmp:
        print(json.dumps(check(Path(tmp)), indent=2, sort_keys=True))
