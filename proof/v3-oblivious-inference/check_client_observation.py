"""Replay a completed framed observation using only evidence at the trusted client."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from addressed_reference import digest, read_addressed_report
from canonical_candidate_profile import candidate, POSTFORK_PROFILES, DIRECT_FRAME_PROFILES
from canonical_candidate_replay import enrollment
from check_dispatcher_epochs import check_approval
from check_public_deadlines import check_details, check_receipt_timer, enrolled_reader
from direct_joined_trace import check as check_receiver, extract
from dispatcher_reads import check as check_reads
from genuine_frame_decoder import check_trace
from pipe_probe_windows import observed_close, writer_close_lag
from replay_session import checkpoint_result, packets, read_frames, VERIFIER
from staged_dispatch import check as check_stage, check_closed_source_trace
from writer_retirement import check as check_guard


def check(session, verifier, profile, role, *, trace_dir=None):
    """The operator supplies the client clock and the files captured on that client."""
    if profile not in POSTFORK_PROFILES or role not in ("genuine", "cover"):
        raise ValueError("expected a postfork framed client role")
    verifier = verifier.resolve(strict=True)
    pins = candidate(profile)
    def load(name):
        return json.loads((session/name).read_bytes())
    summary = load("summary.json")
    if digest(verifier) != VERIFIER or digest(session/"policy.json") != pins.policy:
        raise ValueError("different enrolled verifier or policy")
    frames = read_frames((session/"public-frames.bin").read_bytes())
    at = summary["offer_observed_at"]
    if (type(at) is not int or type(summary.get("first_flight_observed_at")) is not int
            or not 0 < at <= summary["first_flight_observed_at"]
            or summary["observed_payload_bytes"] != {k:len(b) for k,b in frames.items()}
            or summary["receipt_matches_observed_response"] is not True):
        raise ValueError("invalid client offer clock or completed exchange")
    approval = json.loads(subprocess.check_output([verifier, session/"policy.json",
            frames["challenge"].hex(), str(at)], input=frames["offer"]))
    check_approval(approval, frames, at, pins.policy)
    cover = role == "cover"
    event = checkpoint_result(summary, addressed=cover, dispatcher_clients=(pins.client,))
    row = load("candidate-enrollment.json")
    enrollment(row, role, summary, event, profile)
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"tee/release"))
    from observer_tcp_returns import replay
    from checkpoint_observer import request_brackets
    trace = replay(load("socket-returns.json"), packets(frames))
    request_brackets(summary, trace)
    if summary["stage"] != "forward_receipt" or type(summary["client_exit"]) is not int or summary["client_exit"] != 0:
        raise ValueError("incomplete client exchange")
    from addressed_reference import BALANCED_GATE, framed_gate
    from genuine_frame_decoder import check_image
    gate_pin = framed_gate(profile)[1]
    source = read_addressed_report(session/"addressed-reference.json",event) if cover else summary
    if cover:
        if source.get("addressed_exit_sha256") != gate_pin:
            raise ValueError("different enrolled cover decoder")
    else:
        check_image(summary["genuine_frame_decoder"], gate_pin)
    answer = source["answer"].encode()
    reads = check_reads(source["private_output_reads"],answer,event["start_ns"],event["observed_ns"])
    guard = check_guard(summary["writer_retirement"],event["deadline_ns"],reads)
    from native_closed_stage import completion_source, replay_events
    reader = load("notification-reader.json") if trace_dir is not None else None
    events = replay_events(summary["staged_publication"],profile,reads,trace_dir,reader["pid"] if reader else None)
    stage = check_stage(events, event["deadline_ns"], reads,
                        guard["acquired_ns"], guard, event, require_sender=not cover)
    result = dict(profile=profile,role=role,clock_domain="observer-host",readiness=event["bit"],
                  enrolled_client_sha256=pins.client, policy_sha256=pins.policy,
                  offer_sha256=approval["offer_sha256"],challenge_sha256=hashlib.sha256(frames["challenge"]).hexdigest(),
                  observed_payload_bytes=summary["observed_payload_bytes"],recipient_bytes=stage["bytes"],
                  cumulative_recipient_bytes=reads["cumulative_bytes"],physical_placement_verified=False)
    if "native_stage_sha256" in stage:
        result["enrolled_stage_sha256"] = stage["native_stage_sha256"]
    if "upstream_observer" in summary:
        from trusted_client_relay import check_upstream_observer
        result["upstream_observer"] = check_upstream_observer(summary["upstream_observer"])
    if gate_pin == BALANCED_GATE:
        result["enrolled_gate_sha256"] = gate_pin
    if trace_dir is not None:
        parent = reader["pid"]
        checked_receiver = check_receiver(extract(trace_dir,reader),reader,event,
            addressed_publication=bool(cover and event["bit"]),require_kernel_notification_wait=True)
        if not checked_receiver["sender_wait"]["read_set"]["readable"]:
            raise ValueError("missing observed sender exit")
        if cover:
            report = read_addressed_report(session/"addressed-reference.json", event,
                                           capture=trace_dir, session_dir=session)
            decoder = report["reported_sidecar_pid"]
            if gate_pin == BALANCED_GATE:
                from sidecar_writer_cost import check as check_cost
                rows = (trace_dir/f"checkpoint.timer.{decoder}").read_text().splitlines()
                cost = check_cost(rows, len(answer), report["reported_sidecar_status"], gated=True, balanced=True)
                result["gate_entry_through_exit"] = cost["gate_entry_through_exit"]
        else:
            parent_rows = (trace_dir/f"checkpoint.timer.{parent}").read_text().splitlines()
            checked = check_trace(trace_dir,parent_rows,row["pid"],summary["genuine_frame_decoder"],
                                  stage["bytes"],event["bit"],direct=profile in DIRECT_FRAME_PROFILES,gate_pin=gate_pin)
            if "direct_write" in checked:
                result["direct_write"] = checked["direct_write"]
            if gate_pin == BALANCED_GATE:
                from check_observer_task_scope import check as check_task_scope
                check_task_scope(trace_dir,parent,row["pid"],checked["decoder_pid"])
                result["gate_entry_through_exit"] = checked["decoder_cost"]["gate_entry_through_exit"]
            decoder = checked["decoder_pid"]
        check_closed_source_trace(trace_dir,parent,stage)
        if "native_stage_sha256" in stage:
            from check_native_closed_stage import check as check_stage_counts
            result["native_stage_instructions"] = check_stage_counts()
        physical = enrolled_reader(profile,source,answer,stage,guard)
        checked = check_details(trace_dir,parent,stage,guard,reads["cumulative_bytes"],
            poll_masks=reads["poll_masks"],prelaunched_decoder_pid=decoder,prelaunched_sender_pid=row["pid"],
            fixed_reader=physical)
        if "fixed_pipe_reader" in checked:
            result["fixed_pipe_reader"]=checked["fixed_pipe_reader"]
        result.update(completion_source(profile,checked))
        check_receipt_timer(trace_dir,reader,stage,event["publication_delay_ns"])
        close = observed_close(stage,guard,reads,checked["recipient_raw_poll_masks"])
        result.update(public_pipe_after_sender_fork=checked["public_pipe_after_sender_fork"],
                      writer_close_lag=writer_close_lag(stage,guard,close))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("session", type=Path)
    parser.add_argument("verifier", type=Path)
    parser.add_argument("--profile", choices=POSTFORK_PROFILES, required=True)
    parser.add_argument("--role", choices=("genuine", "cover"), required=True)
    parser.add_argument("--trace-dir", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.session,args.verifier,args.profile,args.role,trace_dir=args.trace_dir),indent=2))
