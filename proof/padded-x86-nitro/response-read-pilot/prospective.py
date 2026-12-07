"""Score the predeclared eight Qwen launches and the public two-delay simulator."""
import argparse
from fractions import Fraction
import json
import math
import subprocess
from pathlib import Path
import tempfile

from check import HERE, VERIFIER_SHA256, measure, native, session

SLOTS = 8
DEADLINE_NS = 2_200_000_000


def event(pattern, delay):
    return len(pattern) != 1 or delay > DEADLINE_NS


def score(client, verifier, captures):
    simulator_path = HERE / "bracket-evidence.json"
    if native.sha(simulator_path) != "701e419d9d5219ba2f8fa333cbe486c8abd2ce69635e72102e52ebce313e42e4":
        raise ValueError("changed predeclared simulator")
    if native.sha(HERE / "prospective-deadline.md") != "9091a120f0deb2786d412940f2f822b8978819552495d5f9cc0f384a82d8c05b":
        raise ValueError("changed prospective measurement plan")
    simulator = json.loads(simulator_path.read_bytes())
    simulated = [event(simulator["pattern"], delay) for delay in simulator["delays_ns"]]
    if len(simulated) != 2 or any(simulated):
        raise ValueError("different reference simulator")
    trials = verified_trials(client, verifier, captures)
    count = sum(row["event"] for row in trials)
    observed = Fraction(count, SLOTS)
    upper = min(1.0, float(observed) + math.sqrt(math.log(20) / (2 * SLOTS)))
    return {"plan_commit": "01173afe9ba99da2477e77e78d1ddce575c9f66b", "deadline_ns": DEADLINE_NS, "trials": trials,
            "simulator_event_by_coin": simulated, "real_event_count": count, "observed_gap": str(observed),
            "conditional_mean_gap_upper_95_percent": upper}


def verified_trials(client, verifier, captures):
    if not captures.is_dir():
        raise ValueError("missing capture directory")
    digest = native.selected_client(client)
    if native.sha(verifier) != VERIFIER_SHA256:
        raise ValueError("different offer verifier")
    trials = []
    launches = set()
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        observer = session.observer(work)
        for index in range(1, SLOTS + 1):
            folder = captures / f"trial-{index}"
            row = {"slot": index, "event": True}
            trials.append(row)
            if not folder.exists():
                row["outcome"] = "unperformed"
                continue
            result_path = folder / "result.json"
            if not result_path.is_file():
                row["outcome"] = "missing_result"
                continue
            row["result_sha256"] = native.sha(result_path)
            result = json.loads(result_path.read_bytes())
            if result.get("passed") is not True:
                row["outcome"] = "incomplete"
                continue
            try:
                run = session.replay(work, verifier, VERIFIER_SHA256, observer, folder, client_sha256=digest)
                proc = json.loads((folder / "native-process.json").read_bytes())
                pins = json.loads((folder / "launch-inputs.json").read_bytes())
                if proc != {"machine": "x86_64", "checks": [[stage, digest] for stage in ("offer", "second", "response")]}:
                    raise ValueError("different native process")
                if pins != dict(client_sha256=digest, image_sha256=run["image_sha256"],
                                policy_sha256=native.sha(folder / "policy.json")):
                    raise ValueError("different launch inputs")
                if run["module_id"] in launches:
                    raise ValueError("repeated launch")
                launches.add(run["module_id"])
                obs = measure(folder)
                delay = obs["request_send_to_header_return_ns"]
                if delay < 0:
                    raise ValueError("nonmonotone header clock")
            except (ValueError, KeyError, FileNotFoundError, subprocess.CalledProcessError) as exc:
                row.update(outcome="unverified", reason=str(exc))
                continue
            row.update(outcome="completed", body_returns=obs["body_returns"], header_delay_ns=delay,
                       public_capture_sha256=run["public_capture_sha256"], event=event(obs["body_returns"], delay))
    return trials


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("client", "verifier", "captures"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    print(json.dumps(score(args.client.resolve(), args.verifier.resolve(), args.captures.resolve()), indent=2))
