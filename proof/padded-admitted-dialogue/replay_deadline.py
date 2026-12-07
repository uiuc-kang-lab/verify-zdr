"""Recover the first positive response-read time from the two qualified native traces."""
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
NATIVE = HERE.parent / "padded-x86-nitro"
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE.parent / "padded-successor-nitro"))
import replay_returns
import observer_tcp_returns


def measurement(archive, qualification, program):
    def checked(name):
        data = (archive / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != qualification["archive_sha256"][name]:
            raise ValueError(f"{archive.name}/{name} differs from the qualified session")
        return data

    trace = json.loads(checked("socket-returns.json"))
    frames = replay_returns.frames(checked("public-frames.bin"))
    observed = observer_tcp_returns.replay(trace, frames)
    events = []
    index = 0
    send = response = None
    for phase in observed["phases"]:
        reads = len(phase["header_recv_returns"]) + len(phase["payload_recv_returns"])
        writes = len(phase["frame_send_returns"])
        events.extend(["read" if phase["phase"] == "response" else "other"] * reads)
        events.extend(["other"] * writes)
        if phase["phase"] == "request":
            events[-1] = "send"
            send = index + reads + writes - 1
        elif phase["phase"] == "response":
            response = index
        index += reads + writes
    if send is None or response != send + 1:
        raise ValueError("missing adjacent request send and response header read")
    rows = trace["calls"]
    if rows[send][:2] != ["upstream_relay", "send"] or rows[response][:2] != ["upstream_relay", "recv"]:
        raise ValueError("wrong endpoint for the clock observation")
    start, finish = rows[send][5], rows[response][5]
    events.append("other")  # trailing EOF from the client
    if len(events) != len(rows):
        raise ValueError("clock replay did not cover every return")
    cuts = [f"{row[5]} {event} {row[3]} {'returned' if i >= response else 'pending'}"
            for i, (event, row) in enumerate(zip(events, rows))]
    subprocess.run([program, str(finish - start)], input="\n".join(cuts), text=True, check=True)
    return dict(stopped_returns=len(cuts), launch=qualification["launch_id"], request_sent_sample_ns=start,
                first_response_read_sample_ns=finish, elapsed_ns=finish-start)


def main():
    qualification_path = NATIVE / "native-client-session-evidence.json"
    qualification = json.loads(qualification_path.read_bytes())
    names = ("native-client-session", "native-client-repeat")
    if len(qualification["runs"]) != len(names):
        raise ValueError("expected both qualified native launches")
    inputs = [qualification_path, HERE / "deadline.rs", HERE / "replay_clock.rs", Path(__file__).resolve(),
              Path(replay_returns.__file__), Path(observer_tcp_returns.__file__),
              Path(replay_returns.observer.__file__), Path(replay_returns.padded.__file__),
              Path(replay_returns.padded.legacy_offer.__file__)]
    for name in names:
        inputs.extend(NATIVE / name / file for file in ("socket-returns.json", "public-frames.bin"))
    pins = {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest() for path in inputs}
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        verus = Path(os.environ["ZDR_VERUS"]).resolve()
        toolkit = Path(os.environ.get("ZDR_VERUS_TOOLS", verus.parent)).resolve()
        verifier = subprocess.check_output([verus, "--version"], cwd=work, text=True).splitlines()
        library = work / "libdeadline.rlib"
        flags = [verus, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent"]
        verification = subprocess.run(
            [*flags, "--no-cheating", "--compile", "-o", library, HERE / "deadline.rs"],
            cwd=work, check=True, capture_output=True, text=True,
        )
        count = re.search(r"^verification results:: ([1-9]\d*) verified, 0 errors$",
                          verification.stdout + verification.stderr, re.M)
        if not count:
            raise ValueError(verification.stdout + verification.stderr)
        program = work / "replay-clock"
        subprocess.run(["rustc", "--edition=2021", "-L", f"dependency={toolkit}",
                        "--extern", f"deadline={library}", HERE / "replay_clock.rs", "-o", program], check=True)
        runs = [measurement(NATIVE / name, run, program) for name, run in zip(names, qualification["runs"])]
        source = (HERE / "deadline.rs").read_text()
        old = "let gap = votes(view.source,d) * ideal_mass - votes(view.ideal,d) * real_mass;"
        new = "let gap = votes(view.source,d) * mass(view.ideal) - votes(view.ideal,d) * mass(view.source);"
        if source.count(old) != 1:
            raise ValueError("view scoring mutation anchor changed")
        mutant = work / "local_mass.rs"
        mutant.write_text(source.replace(old, new))
        control = subprocess.run(
            [*flags, "--verify-root", "--verify-function", "score_step", mutant],
            cwd=work, capture_output=True, text=True,
        )
        failure = control.stdout + control.stderr
        if (control.returncode != 1 or "postcondition not satisfied" not in failure
                or re.search(r"resource limit|timed out|internal error|^error\[E", failure, re.I | re.M)):
            raise ValueError(f"expected rejection when a view uses its local masses:\n{failure}")
    if any(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest for name, digest in pins.items()):
        raise ValueError("deadline replay inputs changed")
    cutoff = min(run["elapsed_ns"] for run in runs)
    votes = sum(run["elapsed_ns"] <= cutoff for run in runs)
    if votes != 1:
        raise ValueError("expected two distinct elapsed observations")
    return dict(runs=runs, empirical_deadline_ns=cutoff, accepted=votes, total=len(runs),
                verified=int(count[1]), strict_flags=["--no-cheating", "--compile"],
                verifier=verifier,
                semantic_control={"mutation": "normalize by each view's local masses",
                                  "target": "score_step", "error": "postcondition not satisfied"},
                inputs_sha256=pins)


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
