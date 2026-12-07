"""Verify deterministic partial-campaign unit and row credit."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RANK = HERE.parent / "padded-rank-joint-law/check.py"
REJECT = HERE.parent / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "credit.rs"


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("distinct_pass_credit", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    pins = {
        str(path.relative_to(ROOT)): rank["sha"](path)
        for path in (SOURCE, HERE / "check.py", RANK, REJECT, rank["BOUNDARY_CHECK"])
    }

    local = work / SOURCE.name
    shutil.copyfile(SOURCE, local)
    strict = ["--no-cheating", "--compile"]
    flags = [verifier, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent"]
    count = driver.strict([*flags, *strict, local], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    controls = [
        reject(driver, [*flags, "--verify-root", "--verify-function", target, local],
               work, local, label, target, old, new)
        for label, target, old, new in (
            ("credit_flagged_or_unresolved_observations", "campaign_passes_sound",
             "if last.outcome is Passed { before.insert(last.unit) } else { before }",
             "before.insert(last.unit)"),
            ("count_repeated_passing_units_as_distinct", "count_distinct_observations",
             "requires scoped_passes(observations, candidates, good), passing_units_distinct(observations),",
             "requires scoped_passes(observations, candidates, good),"),
            ("count_row_units_already_credited", "nonoverlapping_row_gain",
             "rows.difference(observed)", "rows"),
        )
    ]
    for name, digest in pins.items():
        if rank["sha"](ROOT / name) != digest:
            raise ValueError(f"changed proof source: {name}")
    return {"verified": count, "rejected": controls, "strict_flags": strict,
            "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-v2-distinct-pass-credit-") as tmp:
        print(json.dumps(check(Path(tmp)), indent=2, sort_keys=True))
