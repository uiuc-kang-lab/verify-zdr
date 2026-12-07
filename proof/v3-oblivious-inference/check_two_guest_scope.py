"""Derive lifetime-specific instruction-accounting domains from a verified v2 pair."""
import argparse
import json
from pathlib import Path

from check_recipient_pair import check, epoch


def domain(module):
    # Canonicalize the optional leading zero in the NSM's enclave number.
    # A nonzero leading byte, NUL separator and fixed-width suffix retain
    # every byte of the instance ID and all 64 bits of the enclave lifetime.
    instance, number = epoch(module)
    key = b"\x01" + instance.encode("ascii") + b"\0" + number.to_bytes(8, "big")
    return int.from_bytes(key, "big")


def scope(run, identity, recipient_verifier, service_verifier, lifecycle=None):
    replay = check(run, identity, recipient_verifier, service_verifier)
    if replay["service_epoch_association"] != "signed-service-challenge-and-offer":
        raise ValueError("receipt must bind the independently verified service offer")
    service = domain(replay["service_epoch"])
    recipient = domain(replay["recipient_epoch"])
    if not service or not recipient or service == recipient:
        raise ValueError("distinct signed guest domains required")
    challenge = bytes.fromhex(replay["public_challenge"])
    # Prefix 2 gives the host adapter a separate per-experiment namespace.
    host = int.from_bytes(b"\x02" + challenge, "big")
    result = dict(host=host, service=service, recipient=recipient,
                  service_module=replay["service_epoch"], recipient_module=replay["recipient_epoch"],
                  completion_sha256=replay["completion_sha256"])
    if lifecycle is not None:
        from host_task_lifecycle import replay as check_tree, summarize
        record = json.loads(lifecycle.read_bytes())
        tasks = check_tree(record)
        launch = json.loads((run / "host.json").read_bytes())
        summary = summarize(record, dict(public_challenge=replay["public_challenge"],
                               host_lifecycle_root_tid=launch["host_lifecycle_root_tid"]))
        # The lifecycle verifier rejects missing creators, repeated births and
        # duplicate live TIDs. The Verus host_member recursion uses exactly
        # this birth serial, including when a numeric TID is reused later.
        def key(birth):
            return [host, tasks[birth]["tid"], birth]
        result["host_tree"] = dict(boot_id=record["boot_id"], pid_namespace=record["pid_namespace"],
                                   enrolled=[key(1)], background=[],
                                   creator=[[key(i), key(t["parent"])] for i,t in tasks.items() if i != 1])
        if "host_tree_user_instructions" in summary:
            readings = [dict(task=key(i), retired=row["instructions"], enabled=row["enabled_ns"],
                             running=row["running_ns"]) for i,row in tasks.items()]
            total = sum(r["retired"] for r in readings)
            if total != summary["host_tree_user_instructions"]:
                raise ValueError("host register sum differs from lifecycle replay")
            result["host_pmu_readings"] = readings
            result["host_user_instructions"] = total
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("run", "identity", "recipient_verifier", "service_verifier"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--lifecycle", type=Path, help="full lifecycle record of the host adapter")
    print(json.dumps(scope(**vars(cli.parse_args())), indent=2))
