"""Compute pselect6 clock brackets for a completed, strictly replayed cover wait."""
import argparse
import json
from pathlib import Path

from sender_exit_trace import check, extract


def summarize(run):
    def load(name):
        return json.loads((run / "session" / name).read_bytes())

    reader = load("notification-reader.json")
    if (run / "control.json").is_file():
        from check_arm64_direct_checkpoint import replay

        replay(run)
        control = json.loads((run / "control.json").read_bytes())
        checkpoint = control["checkpoint"]
        addressed = control["addressed"]
    else:
        checkpoint = load("checkpoint.json")
        from addressed_reference import read_addressed_report
        addressed = read_addressed_report(run / "session/addressed-reference.json", checkpoint)
    events = addressed["events"]
    seen = events["client_success_seen_ns"]
    direct = checkpoint.get("joined_handoff") == "direct-slot-v1"
    if direct != (addressed.get("joined_handoff") == "direct-slot-v1"):
        raise ValueError("inconsistent addressed handoff")
    published = events["slot_published_ns" if direct else "private_send_return_ns"]
    if type(seen) is not int or type(published) is not int or seen > published:
        raise ValueError("invalid child success and addressed publication ordering")

    replay = check(extract(run), reader, checkpoint, addressed_send=True, require_read_set=True)
    wait = replay["read_set"]
    gate = replay["gate_ns"]
    requests = wait["requested_ns"]
    budget, request = requests[0], requests[-1]
    left = wait["remaining_ns"]

    # The first request uses the full budget. Each subsequent request uses
    # the same userspace deadline and its own clock sample at reissue.
    earliest_setup = gate + budget - request
    outer = seen - earliest_setup
    floor = max(0, request - outer)
    if outer < 0 or not floor <= left <= request:
        raise ValueError("remaining timeout conflicts with the observed enclosing bracket")
    elapsed_floor = request - left
    return dict(
        attempts=len(requests),
        returned_remaining_ns=left,
        possible_remaining_ns=[floor, request],
        kernel_elapsed_ns=[elapsed_floor, elapsed_floor if left else outer],
        setup_ns=[earliest_setup, seen - elapsed_floor],
        finish_ns=[earliest_setup + elapsed_floor, seen],
        gate_to_success_ns=seen - gate,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("run", type=Path)
    print(json.dumps(summarize(cli.parse_args().run), indent=2))
