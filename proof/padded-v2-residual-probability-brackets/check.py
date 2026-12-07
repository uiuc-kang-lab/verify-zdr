"""Verify directed integer rounding for the residual planner."""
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
RESIDUAL = PROOF / "padded-v2-residual-sampling"
SOURCE = HERE / "brackets.rs"
PLANNER = RESIDUAL / "plan.py"
PLANNER_SHA256 = "d6ce00b4d6545e7388f3d4c4357ed5357aa816e1bf93899c2a3471c18b844fd7"


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("probability_brackets", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    parent_receipt = RESIDUAL / "evidence.json"
    parent = json.loads(parent_receipt.read_bytes())
    strict = ["--no-cheating", "--compile"]
    if parent["strict_flags"] != strict or parent["verified"] <= 0 or parent["toolchain"] != identity:
        raise ValueError("unqualified finite population theorem")
    budget = PARENT / "budget.rs"
    residual = RESIDUAL / "residual.rs"
    pins = {str(path.relative_to(ROOT)): parent["inputs_sha256"][str(path.relative_to(ROOT))]
            for path in (budget, residual)}
    pins[str(PLANNER.relative_to(ROOT))] = PLANNER_SHA256
    for path in (SOURCE, Path(__file__).resolve(), parent_receipt,
                 RANK, REJECT, rank["BOUNDARY_CHECK"]):
        pins[str(path.relative_to(ROOT))] = rank["sha"](path)

    def authenticate():
        for name, digest in pins.items():
            if rank["sha"](ROOT / name) != digest:
                raise ValueError(f"changed proof source: {name}")

    authenticate()
    for path in (budget, residual, SOURCE):
        shutil.copyfile(path, work / path.name)
    lib = work / "lib.rs"
    lib.write_text("pub mod budget;\npub mod residual;\npub mod brackets;\n")
    flags = [verifier, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent"]
    count = driver.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    control = reject(driver, [*flags, "--verify-only-module", "brackets", "--verify-function", "round_outward", lib],
                     work, work / SOURCE.name, "round_upper_downward", "round_outward",
                     "upper: ((value + divisor - 1) as nat) / divisor", "upper: value / divisor")
    authenticate()
    return {"verified": count, "rejected": [control], "strict_flags": strict,
            "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-v2-residual-probability-brackets-") as tmp:
        print(json.dumps(check(Path(tmp)), indent=2, sort_keys=True))
