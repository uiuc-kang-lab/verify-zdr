"""Verify the fair two-delay simulator and compare it with the completed pilot observations."""
from collections import Counter
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parents[1]
ROOT = PROOF.parent
CLOCK = "request_send_to_header_return_ns"


def calibrate(rows):
    patterns = Counter(tuple(row["body_returns"]) for row in rows)
    pattern = min(patterns, key=lambda p: (-patterns[p], p))
    shortest = min(row[CLOCK] for row in rows)
    longest = max(row[CLOCK] for row in rows)
    fast = 1 << (shortest.bit_length() - 1) if shortest else 0
    slow = min((1 << (longest - 1).bit_length()) if longest else 0, (1 << 64) - 1)
    return pattern, fast, slow


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    driver = rank["load"]("bracket_verifier", rank["BOUNDARY_CHECK"])
    tool = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](tool)
    target = work / "bracket.rs"
    shutil.copyfile(HERE / target.name, target)
    flags = [tool, "--edition=2021", "--crate-type", "lib"]
    strict = ["--no-cheating", "--compile"]
    verified = driver.strict([*flags, *strict, target], work)
    reject = runpy.run_path(str(PROOF / "padded-prompt-acceptance/check.py"))["require_rejection"]
    control = reject(driver, [*flags, "--verify-root", "--verify-function", "joint_deadline", target],
                     work, target, "credit_more_than_a_fair_coin", "joint_deadline",
                     "else { n };", "else { 2*covered };")
    split_control = reject(driver, [*flags, "--verify-root", "--verify-function", "split_deadline", target],
                           work, target, "split_deadline_excess_credit", "split_deadline",
                           "4*accepted <= n*k + 3*n", "4*accepted <= n*k + 2*n")
    compare = runpy.run_path(str(HERE / "compare.py"))
    measure = runpy.run_path(str(HERE / "check.py"))["measure"]
    folders = [HERE.parent / name for name in compare["HISTORICAL"]]
    historical = [measure(folder) for folder in folders]
    pattern, fast, slow = calibrate(historical)
    simulator = [{"body_returns": list(pattern), CLOCK: t} for t in (fast, slow)]
    pilot = json.loads((HERE / "evidence.json").read_bytes())
    if [r["trial"] for r in pilot] != [1, 2, 3, 4] or any(r["outcome"] != "completed" for r in pilot):
        raise ValueError("expected the four original completed trials")
    matched = sum(tuple(r["body_returns"]) == pattern and fast <= r[CLOCK] <= slow for r in pilot)
    coverage = Fraction(matched, len(pilot))
    ceiling = 1 - min(coverage, Fraction(1, 2))
    exact = compare["deadline_gaps"](simulator, pilot)["deadline_bit_and_body_pattern"]
    if Fraction(exact["maximum_gap"]) > ceiling:
        raise ValueError("exact enumeration exceeds the proved bound")
    sources = [HERE / name for name in ("bracket.rs", "bracket.py", "compare.py", "check.py", "evidence.json")]
    sources.extend(folder / name for folder in folders for name in ("public-frames.bin", "socket-returns.json"))
    return {"toolchain": identity, "verified": verified, "strict_flags": strict, "rejected_control": control,
            "split_deadline_upper": "3/4", "split_deadline_rejected_control": split_control,
            "calibration_rows": len(historical), "pattern": list(pattern), "delays_ns": [fast, slow],
            "pilot_covered_fraction": str(coverage), "joint_gap_upper": str(ceiling), "exact_joint": exact,
            "inputs_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
