"""Replay one signed session and the parent's observations before requesting cleanup."""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile

import replay_session as session

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "shutdown-session"


def capacity(pages):
    if set(pages) != {"2048", "1048576"} or any(type(v) is not int or v < 0 for v in pages.values()):
        raise ValueError("invalid node 0 hugepage sample")
    return sum(int(k) * v // 1024 for k, v in pages.items())


def observations(report):
    before = capacity(report["free_before_launch"])
    running = capacity(report["free_during_launch"])
    if before - running != report["requested_mib"]:
        raise ValueError("pool change differs from launched memory size")
    rows = report["shutdown_observations"]
    previous = 0
    for i, row in enumerate(rows):
        start, end = row["before_ns"], row["after_ns"]
        if type(start) is not int or type(end) is not int or not previous <= start <= end:
            raise ValueError("invalid observation brackets")
        capacity(row["free_pages"])
        if row["state"] is None and i != len(rows) - 1:
            raise ValueError("observations continued after disappearance")
        if row["state"] is not None and not isinstance(row["state"], str):
            raise ValueError("invalid enclave state")
        previous = end
    if not rows:
        raise ValueError("missing pre-cleanup observation")
    end = rows[-1]
    return {"samples": len(rows), "running_samples": sum(row["state"] == "RUNNING" for row in rows),
            "samples_with_running_pool_counts": sum(row["free_pages"] == report["free_during_launch"] for row in rows), "first_bracket_ns": [rows[0]["before_ns"], rows[0]["after_ns"]],
            "last_bracket_ns": [end["before_ns"], end["after_ns"]],
            "last_state": end["state"], "absent_before_parent_cleanup": end["state"] is None,
            "last_free_pages_equal_prelaunch": end["free_pages"] == report["free_before_launch"],
            "prelaunch_free_mib": before, "running_free_mib": running,
            "last_free_mib": capacity(end["free_pages"])}


def verify(verifier, pin):
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        signed = session.replay(work, verifier, pin, session.observer(work), ARCHIVE)
    report = json.loads((ARCHIVE / "result.json").read_bytes())
    own = [e for e in report["state_after_request"] if e["EnclaveID"] == signed["launch_id"]]
    terminator = ARCHIVE / "cleanup.log"
    if own:
        reply, _ = json.JSONDecoder().raw_decode(terminator.read_text().lstrip())
        if (len(own) != 1 or reply.get("Terminated") is not True
                or reply.get("EnclaveID") != signed["launch_id"]
                or reply.get("EnclaveName") != report["launch"]["EnclaveName"]):
            raise ValueError("cleanup did not confirm termination of the observed launch")
    elif terminator.exists():
        raise ValueError("unexpected parent termination record")
    sources = ("host_capture.py", "capture.py", "replay_session.py", "shutdown_capture.py", "shutdown_session.py")
    return {"session": signed, "shutdown": observations(report), "parent_termination_confirmed": bool(own),
            "inputs_sha256": {name: hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in sources}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("verifier", type=Path)
    cli.add_argument("expected_verifier_sha256")
    args = cli.parse_args()
    print(json.dumps(verify(args.verifier, args.expected_verifier_sha256), indent=2, sort_keys=True))
