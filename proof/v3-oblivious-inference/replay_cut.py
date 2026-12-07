"""Replay a stopped V3 receipt on the addressed relay and the private client."""
import argparse
from datetime import datetime
import json
from pathlib import Path

from check_receipt_read import SERVICE, check as check_reader
from check_timed_receipt import SERVICE as TIMED_SERVICE, check as check_timed_reader
from check_empty_receipt import SERVICE as SPLIT_SERVICE, check as check_empty_reader
from development_profiles import FIXTURE_CASES, TIMED_REQUEST_CLIENT
from replay_session import replay
from relay_extent import extent

def check(verifier, archive, service, z3, fixture_case="hello", require_target_jitter=False, require_public_wakes=False, require_slot_draw=False, require_wake_order=False, require_adaptive_probes=False, require_clock_probes=False, require_clock_trace=False):
    policy = json.loads((archive/"policy.json").read_bytes())
    service_hash = policy["manifest"]["executable_sha256"]
    split = service_hash == SPLIT_SERVICE
    forwarded_limit = 0 if split else 35
    readers = {SERVICE: check_reader, TIMED_SERVICE: check_timed_reader, SPLIT_SERVICE: check_empty_reader}
    readers[service_hash](service,z3)
    result = replay(verifier, archive, require_public_eof=split, fixture_case=fixture_case, require_target_jitter=require_target_jitter)
    if require_public_wakes and "public_wakes" not in result.get("staged_output", {}):
        raise ValueError("public wake schedule required")
    if require_slot_draw and "release_word_hex" not in result.get("staged_output", {}):
        raise ValueError("fixed-width release word required")
    if require_wake_order or require_adaptive_probes:
        from replay_wake_order import replay as replay_order
        result["public_wake_order"] = replay_order(archive)
        if require_adaptive_probes and "adaptive_probes" not in result["public_wake_order"]:
            raise ValueError("kernel evidence for adaptive wake probes required")
    if require_clock_probes or require_clock_trace:
        from replay_clock_probes import replay as clock_replay
        result["clock_recipient"] = clock_replay(archive, require_kernel=require_clock_trace)
    summary = json.loads((archive/"summary.json").read_bytes())
    launch = json.loads((archive/"launch.json").read_bytes())
    run = json.loads((archive/"result.json").read_bytes())
    live, = run["running"]
    if (summary["client_sha256"] != TIMED_REQUEST_CLIENT or run["launch"] != launch or
            any(live[k] != v for k,v in launch.items()) or live["Flags"] != "NONE" or
            live["State"] != "RUNNING" or run["initial_enclaves"] or run["remaining_enclaves"] or
            run["final_small_hugepages"] != run["initial_small_hugepages"] or
            run["passed"] is not True or run["relay_exit"] != 0 or run["answer"] != summary["answer"] or
            run["forwarded_receipt_bytes"] != forwarded_limit or
            any(live["Measurements"][k] != policy[k.lower()] for k in ("PCR0","PCR1","PCR2"))):
        raise ValueError("different launch, stream cut or cleanup")
    start, end = (int(datetime.fromisoformat(run[k]).timestamp()) for k in ("started_utc","finished_utc"))
    if not start <= summary["offer_observed_at"] <= summary["first_flight_observed_at"] <= end:
        raise ValueError("signed offer outside launch bracket")
    result.update(extent(archive,launch,forwarded_limit))
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("verifier",type=Path)
    cli.add_argument("archive",type=Path)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    cli.add_argument("--fixture-case", choices=FIXTURE_CASES, default="hello")
    cli.add_argument("--require-target-jitter",action="store_true")
    cli.add_argument("--require-public-wakes",action="store_true")
    cli.add_argument("--require-slot-draw",action="store_true")
    cli.add_argument("--require-wake-order",action="store_true")
    cli.add_argument("--require-adaptive-probes",action="store_true")
    cli.add_argument("--require-clock-probes",action="store_true")
    cli.add_argument("--require-clock-trace",action="store_true")
    args = cli.parse_args()
    print(json.dumps(check(args.verifier.resolve(),args.archive.resolve(),args.service.resolve(),args.z3.resolve(),args.fixture_case,args.require_target_jitter,args.require_public_wakes,args.require_slot_draw,args.require_wake_order,args.require_adaptive_probes,args.require_clock_probes,args.require_clock_trace),indent=2))
