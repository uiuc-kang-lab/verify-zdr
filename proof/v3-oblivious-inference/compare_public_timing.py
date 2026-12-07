"""Fit one constant phase schedule to independently replayed public test runs."""
import argparse
from datetime import datetime
import json
from pathlib import Path
import runpy
import subprocess
import tempfile

from development_profiles import FIXTURE_CASES
from replay_session import NAMES, packets, read_frames, replay


def profile(verifier, folder, case, work, extractor, launch_key):
    report = replay(verifier, folder, require_public_eof=True, fixture_case=case)
    if "target_randomness" in report["staged_output"]:
        raise ValueError("calibration requires the deterministic public-EOF recipient profile")
    from observer_tcp_returns import replay as replay_calls
    wire = read_frames((folder/"public-frames.bin").read_bytes())
    launch = json.loads((folder/"result.json").read_bytes())
    summary = json.loads((folder/"summary.json").read_bytes())
    start, end = (int(datetime.fromisoformat(launch[k]).timestamp()) for k in ("started_utc","finished_utc"))
    if not start <= summary["offer_observed_at"] <= summary["first_flight_observed_at"] <= end:
        raise ValueError("offer outside launch interval")
    offer = work/"offer.bin"
    offer.write_bytes(wire["offer"])
    module = subprocess.check_output([extractor, offer]).decode("ascii")
    if launch_key(module, True) != launch_key(launch["launch"]["EnclaveID"], False):
        raise ValueError("signed offer belongs to a different enclave launch")
    calls = replay_calls(json.loads((folder/"socket-returns.json").read_bytes()), packets(wire))
    brackets = calls["observer_monotonic_brackets_ns"]
    times = []
    received = []
    idx = 0
    for phase in calls["phases"]:
        idx += sum(len(phase[k]) for k in ("header_recv_returns", "payload_recv_returns", "frame_send_returns"))
        times.append(brackets[idx-1][1])
        received.append(brackets[idx-len(phase["frame_send_returns"])-1][1])
    times.append(brackets[idx][1])
    return dict(archive=folder.name, case=case, signed_module_id=module, policy_sha256=report["approval"]["policy_sha256"],
                prompt_bytes=len(report["public_prompt"].encode()), answer_bytes=report["staged_output"]["answer_bytes"],
                frame_payload_bytes=report["observed_payload_bytes"], socket_calls=len(brackets),
                complete_receives_since_challenge_forward_ns=[t-times[0] for t in received[1:]],
                returns_since_challenge_forward_ns=[t-times[0] for t in times],
                request_send_start_to_first_response_return_ns=report["request_send_start_to_response_read_return_ns"])


def fit(rows):
    phases = {}
    for i, name in enumerate((*NAMES, "client_eof")):
        points = [row["returns_since_challenge_forward_ns"][i] for row in rows]
        lo, hi = min(points), max(points)
        center = (lo+hi)//2
        phases[name] = dict(min_ns=lo, max_ns=hi, center_ns=center, radius_ns=hi-center)
    return phases


def causal_fit(rows):
    phases = {}
    for i, name in enumerate(NAMES[1:]):
        points = [(row["complete_receives_since_challenge_forward_ns"][i],
                   row["returns_since_challenge_forward_ns"][i+1]) for row in rows]
        first = min(done for _, done in points)
        radius = max(min(done-ready, (done-first+1)//2) for ready, done in points)
        phases[name] = dict(earliest_forward_ns=first, minimum_radius_ns=radius)
    common = max(phase["minimum_radius_ns"] for phase in phases.values())
    for phase in phases.values():
        phase["target_ns"] = phase["earliest_forward_ns"]+common
    return dict(minimum_uniform_radius_ns=common, phases=phases)


def compare(verifier, folders, cases):
    if len(folders) != len(cases) or len(folders) < 2:
        raise ValueError("provide a public case for each of at least two sessions")
    legacy = runpy.run_path(str(Path(__file__).resolve().parents[1]/"padded-x86-nitro/replay_session.py"))
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        extractor = legacy["observer"](work)
        rows = [profile(verifier, folder, case, work, extractor, legacy["modules"].launch_key)
                for folder, case in zip(folders, cases)]
    if len({row["signed_module_id"] for row in rows}) != len(rows):
        raise ValueError("comparison requires distinct signed launches")
    if len({row["policy_sha256"] for row in rows}) != 1:
        raise ValueError("different client policies")
    phases = fit(rows)
    repeated = {}
    for case in dict.fromkeys(cases):
        base = [row for row in rows if row["case"] == case]
        if len(base) >= 2:
            envelope = fit(base)
            repeated[case] = dict(samples=len(base), phases=envelope,
                pooled_extension_ns={k:max(q["min_ns"]-phases[k]["min_ns"], phases[k]["max_ns"]-q["max_ns"])
                                     for k,q in envelope.items()})
    return dict(sessions=rows, phases=phases, minimum_uniform_radius_ns=max(p["radius_ns"] for p in phases.values()),
                repeated_case_envelopes=repeated, forwarding_after_complete_receive=causal_fit(rows))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("verifier", type=Path)
    cli.add_argument("folders", type=Path, nargs="+")
    cli.add_argument("--case", action="append", choices=FIXTURE_CASES, dest="cases", required=True)
    print(json.dumps(compare(**vars(cli.parse_args())), indent=2))
