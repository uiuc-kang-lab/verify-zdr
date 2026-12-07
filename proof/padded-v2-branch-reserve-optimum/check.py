"""Verify the finite branch reserve optimum."""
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
SOURCE = HERE / "optimum.rs"
READOUT = HERE / "readout.rs"
LAW = HERE.parent / "response-token-budget/adaptive_law.rs"
DEPENDENCY = HERE.parent / "padded-v2-transport-columns/evidence.json"
RELEASE = HERE.parent / "padded-v2-serial-release-bound/branch_audit.py"
RELEASE_SHA256 = "e31aee5b4a7da616388a7996b04d29568878f1f0fdfc06b2a17e84a8cdf83515"


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("branch_reserve_optimum", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    pins = {
        str(path.relative_to(ROOT)): rank["sha"](path)
        for path in (SOURCE, READOUT, HERE / "check.py", RANK, REJECT, rank["BOUNDARY_CHECK"], DEPENDENCY, RELEASE)
    }

    if pins[str(RELEASE.relative_to(ROOT))] != RELEASE_SHA256:
        raise ValueError("changed reviewed branch audit source")
    strict = ["--no-cheating", "--compile"]
    previous = json.loads(DEPENDENCY.read_bytes())
    if previous["strict_flags"] != strict or previous["toolchain"] != identity or previous["verified"] <= 0:
        raise ValueError("unqualified original weighted law")
    law_name = str(LAW.relative_to(ROOT))
    pins[law_name] = previous["inputs_sha256"][law_name]
    if rank["sha"](LAW) != pins[law_name]:
        raise ValueError("changed original weighted law source")
    local = work / SOURCE.name
    shutil.copyfile(SOURCE, local)
    shutil.copyfile(LAW, work / LAW.name)
    shutil.copyfile(READOUT, work / READOUT.name)
    lib = work / "lib.rs"
    lib.write_text("pub mod adaptive_law;\npub mod optimum;\npub mod readout;\n")
    flags = [verifier, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent"]
    count = driver.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    controls = [
        reject(driver, [*flags, "--verify-only-module", "optimum", "--verify-function", target, lib],
               work, local, label, target, old, new)
        for label, target, old, new in (
            ("use_the_most_favorable_legal_action", "minimum_at_action",
             "if before<=last {before} else {last}", "if before>=last {before} else {last}"),
            ("award_credit_when_action_authority_is_missing", "boundary_modes",
             "Mode::Missing=>0,", "Mode::Missing=>1,"),
            ("ignore_the_timing_block", "blocked_or_missing_credit_zero",
             "if edge.timely && edge.child.is_some() {edge.weight", "if edge.child.is_some() {edge.weight"),
        )
    ]
    for name, digest in pins.items():
        if rank["sha"](ROOT / name) != digest:
            raise ValueError(f"changed proof source: {name}")
    return {"verified": count, "rejected": controls, "strict_flags": strict,
            "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-v2-branch-reserve-optimum-") as tmp:
        print(json.dumps(check(Path(tmp)), indent=2, sort_keys=True))
