"""Evaluate a conditional first-positive deadline witness on the archived x86 clock."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NATIVE_RECEIPT = ROOT / "proof/padded-admitted-dialogue/deadline-evidence.json"
NATIVE_SHA256 = "e47f0a9753ec0aac7bc9c0d77e3e928e1e38dc228741b325c66528a3de6cb02d"


def bound(fast_lower, late_lower, outside_upper):
    """Return the guaranteed gap for qualified whole-arm mass fractions."""
    for value in (fast_lower, late_lower, outside_upper):
        if not isinstance(value, (int, Fraction)) or isinstance(value, bool) or not 0 <= value <= 1:
            raise ValueError("expected an exact mass fraction between zero and one")
    if fast_lower + late_lower > 1:
        raise ValueError("disjoint early and late lower bounds exceed the real population")
    return max(Fraction(0), min(Fraction(fast_lower), Fraction(late_lower)) - outside_upper)


def archived_thresholds():
    raw = NATIVE_RECEIPT.read_bytes()
    if hashlib.sha256(raw).hexdigest() != NATIVE_SHA256:
        raise ValueError("native deadline receipt changed")
    receipt = json.loads(raw)
    for name, digest in receipt["inputs_sha256"].items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"native deadline input changed: {name}")
    elapsed = [run["first_response_read_sample_ns"] - run["request_sent_sample_ns"] for run in receipt["runs"]]
    early, slow = sorted(elapsed)
    late = slow - 1
    if early >= late or elapsed != [run["elapsed_ns"] for run in receipt["runs"]]:
        raise ValueError("expected two distinct qualified elapsed samples")
    return {"early_deadline_ns": early, "late_deadline_ns": late, "max_band_width_ns": late - early,
            "runs": elapsed, "native_receipt_sha256": NATIVE_SHA256}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast-lower", type=Fraction, help="original real mass certain to vote yes at the early deadline")
    parser.add_argument("--late-lower", type=Fraction, help="original real mass certain to vote no at the late deadline")
    parser.add_argument("--outside-upper", type=Fraction, help="original ideal mass outside one eligible finite time band")
    args = parser.parse_args()
    masses = (args.fast_lower, args.late_lower, args.outside_upper)
    report = archived_thresholds()
    if any(value is not None for value in masses):
        if None in masses:
            parser.error("provide all three original mass fractions together")
        try:
            lower = bound(*masses)
        except ValueError as exc:
            parser.error(str(exc))
        report["assumed_original_masses"] = dict(zip(("fast_lower", "late_lower", "outside_upper"), map(str, masses)))
        report["conditional_deadline_gap_lower"] = str(lower)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
