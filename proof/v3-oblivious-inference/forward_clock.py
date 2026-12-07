"""Forecast forwarding times from a frozen public calibration and score a fresh launch."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import tempfile

from compare_public_timing import profile
from development_profiles import FIXTURE_CASES
from replay_session import NAMES


def observations(row):
    done = row["returns_since_challenge_forward_ns"]
    received = row["complete_receives_since_challenge_forward_ns"] + [done[-1]]
    if len(done) != len(NAMES)+1 or len(received) != len(NAMES) or done[0] != 0:
        raise ValueError("incomplete normalized phase history")
    return [(arrival-previous, arrival, end) for previous, arrival, end in zip(done[:-1], received, done[1:])]


def forecast(calibration):
    rows = calibration["sessions"]
    phases = (*NAMES[1:], "client_eof")
    samples = [observations(row) for row in rows]
    point = low = high = 0
    plan = {}
    for i, name in enumerate(phases):
        target = (0 if name == "client_eof" else
                  calibration["forwarding_after_complete_receive"]["phases"][name]["target_ns"])
        stage = [sample[i] for sample in samples]
        gaps = [gap for gap, _, _ in stage]
        residuals = [done-max(arrival,target) for _,arrival,done in stage]
        if min(gaps) < 0 or any(done < arrival for _,arrival,done in stage):
            raise ValueError("out-of-order calibration observations")
        early = max(0, -min(residuals))
        late = max(0, max(residuals))
        low_ready, high_ready = low+min(gaps), high+max(gaps)
        point_ready = point+(min(gaps)+max(gaps))//2
        point = max(point_ready, target)
        low = max(low_ready, target-early)
        high = max(high_ready,target)+late
        plan[name] = dict(target_ns=target, transit_range_ns=[min(gaps),max(gaps)], early_ns=early, late_ns=late,
                          predicted_receive_ns=point_ready, predicted_ns=point, interval_ns=[low,high])
    return plan


def evaluate(plan, observed):
    result = {}
    for (name, phase), (gap, arrival, done) in zip(plan.items(), observations(observed)):
        lo, hi = phase["interval_ns"]
        d = done-max(arrival,phase["target_ns"])
        result[name] = dict(arrival_error_ns=arrival-phase["predicted_receive_ns"],
                            forwarding_error_ns=done-phase["predicted_ns"], outside_interval_ns=max(lo-done,done-hi,0),
                            outside_transit_range_ns=max(phase["transit_range_ns"][0]-gap,gap-phase["transit_range_ns"][1],0),
                            outside_residual_range_ns=max(-phase["early_ns"]-d,d-phase["late_ns"],0))
    return result


def freeze(comparison):
    raw = comparison.read_bytes()
    data = json.loads(raw)
    training = data["sessions"]
    ids = [row["signed_module_id"] for row in training]
    policies = {row["policy_sha256"] for row in training}
    if len(ids) < 2 or len(set(ids)) != len(ids) or len(policies) != 1:
        raise ValueError("calibration requires distinct sessions under one policy")
    return dict(calibration_sha256=hashlib.sha256(raw).hexdigest(), training_module_ids=ids,
                policy_sha256=policies.pop(), phases=forecast(data))


def check(verifier, frozen, archive, case):
    raw = frozen.read_bytes()
    model = json.loads(raw)
    plan = {name:model["phases"][name] for name in (*NAMES[1:], "client_eof")}
    helper = runpy.run_path(str(Path(__file__).resolve().parents[1]/"padded-x86-nitro/replay_session.py"))
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        observed = profile(verifier, archive, case, work, helper["observer"](work), helper["modules"].launch_key)
    if observed["signed_module_id"] in model["training_module_ids"]:
        raise ValueError("held-out launch was used in calibration")
    if observed["policy_sha256"] != model["policy_sha256"]:
        raise ValueError("held-out launch uses a different policy")
    return dict(frozen_plan_sha256=hashlib.sha256(raw).hexdigest(),
                held_out=observed, phase_errors=evaluate(plan,observed))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    commands.add_parser("freeze").add_argument("comparison", type=Path)
    score = commands.add_parser("score")
    for name in ("verifier", "frozen", "archive"):
        score.add_argument(name, type=Path)
    score.add_argument("--case", choices=FIXTURE_CASES, required=True)
    args = vars(parser.parse_args())
    fn = freeze if args.pop("action") == "freeze" else check
    print(json.dumps(fn(**args), indent=2))
