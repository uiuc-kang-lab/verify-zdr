"""Replay the signed V3 public offer, frame widths, and addressed receipt."""
import argparse
import hashlib
from io import BytesIO
import json
import select
from pathlib import Path
import subprocess
import sys

from development_profiles import DISPATCH_CLIENTS,DISPATCH_COVER,DISPATCH_REAL,FIXTURE_CASES, PROFILES, CHECKPOINT_CLIENTS, PADDED_NOTIFICATION_CLIENT, PREARMED_REAL_CLIENTS, LOCAL_RECEIPT_CLIENTS, COVER_CLIENTS, CLOSE_BEFORE_OUTPUT, TIMED_REQUEST_CLIENT, TIMED_RESPONSE_POLICY, BORROWED_RESPONSE_POLICY, TIMED_POLL_POLICY, ABSOLUTE_POLL_POLICY, SEPARATE_DEADLINES_POLICY, staged_policy

VERIFIER = "b30cf8d9d8a5b30f4526da75d316eb4290e55be5dc425c3a0f6b6546f13f414e"
NAMES = ("challenge", "offer", "first", "second", "request", "response", "receipt")
WIDTHS = ((32, 32), (177, 12438), (48, 48), (48, 48), (1081, 1081), (46, 46), (32, 32))


def read_frames(encoded):
    frames = {}
    with BytesIO(encoded) as stream:
        for name, (lo, hi) in zip(NAMES, WIDTHS):
            length = stream.read(4)
            n = int.from_bytes(length, "big")
            if len(length) != 4 or not lo <= n <= hi:
                raise ValueError("wrong length for " + name)
            frames[name] = stream.read(n)
            if len(frames[name]) != n:
                raise ValueError("truncated " + name)
        if stream.read(1) or frames["receipt"] != hashlib.sha256(frames["response"]).digest():
            raise ValueError("wrong receipt or trailing bytes")
    return frames


def packets(frames):
    return [dict(phase=name, direction="service-to-client" if i%2 else "client-to-service",
                 wire_hex=(len(body).to_bytes(4,"big")+body).hex())
            for i,(name,body) in enumerate(frames.items())]


def poll_interval(start_ns, end_ns, rate_excess_ppm, allowance_ns=0, delay_ns=180_000_000_000):
    """Invert a hypothetical upper envelope on guest elapsed time at a gated event."""
    if any(type(v) is not int for v in (start_ns,end_ns,rate_excess_ppm,allowance_ns,delay_ns)):
        raise ValueError("clock calculation requires integer nanoseconds and ppm")
    if not 0 <= start_ns <= end_ns or rate_excess_ppm < 0 or allowance_ns < 0 or delay_ns < 0:
        raise ValueError("invalid host interval or clock envelope")
    scale = 1_000_000
    rate = scale + rate_excess_ppm
    required = scale * max(0, delay_ns - allowance_ns)
    minimum = (required + rate - 1) // rate
    if start_ns + minimum > end_ns:
        return None
    return {"earliest_ns": start_ns + minimum, "latest_ns": end_ns,
            "width_ns": end_ns - start_ns - minimum,
            "max_guest_lateness_ns": (end_ns-start_ns)*rate//scale + allowance_ns - delay_ns}


def private_pipe_bounds(report, brackets, final_send):
    probe = report["private_pipe"]
    keys = ("bytes_before_drain", "readable_return_ns", "bytes_at_readable_probe",
            "byte_count_return_ns", "atomic_write_limit")
    if any(type(probe.get(key)) is not int for key in keys):
        raise ValueError("missing private pipe observation")
    answer_size = len(report["answer"].encode())
    drain = report["stdout_drain_started_ns"]
    eof = brackets[-1][1]
    observed = probe["byte_count_return_ns"]
    if (not eof <= drain <= probe["readable_return_ns"] <= observed
            or probe["bytes_before_drain"] != report["stdout_capacity_at_socket_eof"]
            or probe["bytes_at_readable_probe"] != answer_size
            or not 0 < answer_size <= probe["atomic_write_limit"]):
        raise ValueError("inconsistent full pipe or post-drain byte count")
    # One hypothetical owner poll at each validated socket return from
    # final response forwarding through EOF, then one at the byte probe.
    polls = len(brackets) - final_send + 1
    result = dict(answer_bytes=answer_size, output_availability_bracket_ns=[drain,observed],
                receipt_completion_to_output_availability_ns=[
                    drain-eof, observed-brackets[final_send][0]],
                conditional_private_poll_replay=dict(
                    polls=polls, ungated_matching_threshold=polls-1, uniform_ticket_count=polls+1,
                    after_observed_eof_matching_thresholds_inclusive=[0,polls-1]))
    if "last_writer" in probe:
        close = probe["last_writer"]
        fields = ("first_poll_start_ns", "first_poll_return_ns", "hup_observed_ns", "buffered_at_hup")
        if (any(type(close.get(key)) is not int for key in fields)
                or type(close.get("first_poll_hup")) is not bool
                or not observed <= close["first_poll_start_ns"] <= close["first_poll_return_ns"] <= close["hup_observed_ns"]
                or close["buffered_at_hup"] != answer_size):
            raise ValueError("inconsistent last-writer observation")
        # An empty immediate poll witnesses an open writer at an instant
        # inside the syscall. Its start bounds closure from below.
        already = close["first_poll_hup"]
        low = drain if already else close["first_poll_start_ns"]
        high = close["first_poll_return_ns"] if already else close["hup_observed_ns"]
        result["last_writer"] = dict(
            close_bracket_ns=[low, high], answer_bytes_buffered_at_hup=answer_size,
            admission_to_last_close_ns=[max(0, low-observed), high-drain],
            writer_open_at_first_poll=not already)
    if "output_writer_gate" in report:
        gate = report["output_writer_gate"]
        keys = ("armed_ns", "target_ns", "close_start_ns", "close_return_ns", "child_wait_return_ns")
        if "last_writer" not in probe or any(type(gate.get(key)) is not int for key in keys):
            raise ValueError("missing retained writer observations")
        close = probe["last_writer"]
        if (not eof <= gate["armed_ns"] <= drain
                or gate["target_ns"] != gate["armed_ns"] + 1_000_000_000
                or not gate["target_ns"] <= gate["close_start_ns"] <= gate["close_return_ns"]
                or not observed <= gate["child_wait_return_ns"] <= close["first_poll_start_ns"]
                or close["first_poll_hup"]
                or not close["first_poll_return_ns"] <= gate["close_start_ns"] <= close["hup_observed_ns"]):
            raise ValueError("retained descriptor did not witness a public release after client exit")
        # HUP cannot precede release of this writer. Other references,
        # if any, must also be gone by the observed HUP return.
        high = min(gate["close_return_ns"], close["hup_observed_ns"])
        result["writer_gate"] = dict(
            target_ns=gate["target_ns"], holder_close_bracket_ns=[gate["close_start_ns"], high],
            last_close_bracket_ns=[gate["close_start_ns"], close["hup_observed_ns"]],
            release_lateness_ns=[gate["close_start_ns"]-gate["target_ns"], high-gate["target_ns"]],
            client_exit_lead_at_least_ns=gate["close_start_ns"]-gate["child_wait_return_ns"])
    return result


def staged_bounds(report, eof):
    stage = report["staged_output"]
    if "collection_timed_out" in stage:
        raise ValueError("successful session reported a collection timeout")
    size = len(report["answer"].encode())
    scalar = ("armed_ns", "target_ns", "close_target_ns", "staged_ns", "pipe_buf")
    if any(type(stage.get(key)) is not int for key in scalar):
        raise ValueError("missing staged output observation")
    for name, count in (("before", 3), ("after", 3), ("final", 3), ("write_ns", 2), ("close_ns", 2)):
        values = stage.get(name)
        if not isinstance(values, list) or len(values) != count or any(type(x) is not int for x in values):
            raise ValueError("incomplete staged pipe probe")
    before, after, final = (stage[k] for k in ("before", "after", "final"))
    start, end = stage["write_ns"]
    closing, closed = stage["close_ns"]
    armed, target, last, staged, limit = (stage[k] for k in scalar)
    if "target_anchor" in report and (report["target_anchor"] != "public_client_eof_return"
            or armed != eof):
        raise ValueError("staged deadline anchor differs from the public EOF return")
    expected_write = armed + 1_000_000_000
    expected_close = expected_write + 100_000_000
    if "target_randomness" in report:
        draw = report["target_randomness"]
        if (not isinstance(draw, dict) or set(draw) != {"tick_ns", "width", "write_ticket", "close_ticket"}
                or any(type(x) is not int for x in draw.values())
                or not 0 <= draw["write_ticket"] < draw["width"]
                or not 0 <= draw["close_ticket"] < draw["width"]):
            raise ValueError("invalid target tickets or clock resolution")
        if "release_word_hex" in report:
            raw = report["release_word_hex"]
            if (type(raw) is not str or len(raw) != 6 or any(c not in "0123456789abcdef" for c in raw)
                    or report.get("public_wake_step_ns") != 250_000
                    or (draw["tick_ns"], draw["width"]) != (250_000, 1024)):
                raise ValueError("invalid fixed-width public-slot draw")
            word = int(raw, 16)
            if (draw["write_ticket"], draw["close_ticket"]) != (word & 1023, (word >> 10) & 1023):
                raise ValueError("release slots differ from entropy word")
        elif (draw["tick_ns"], draw["width"]) != (1, 256_000_000):
            raise ValueError("unexpected legacy ticket scale")
        expected_write += draw["write_ticket"] * draw["tick_ns"]
        expected_close = armed + 1_400_000_000 + draw["close_ticket"] * draw["tick_ns"]
    elif "release_word_hex" in report:
        raise ValueError("missing tickets for recorded release word")
    consuming = "recipient_reads" in report
    final_state = [0,select.POLLHUP] if consuming else [size,select.POLLIN | select.POLLHUP]
    if (stage.get("write_attempted", True) is not True or not 0 < size <= 256 <= limit or before[:2] != [0, 0]
            or after[:2] != [size, select.POLLIN] or final[:2] != final_state
            or target != expected_write or last != expected_close
            or not eof <= armed <= staged <= before[2] < target <= start <= end <= after[2] < last
            or not last <= closing <= closed <= final[2]):
        raise ValueError("staged answer or deadline sequence differs")
    result = {}
    if "public_wake_step_ns" in report:
        step = report["public_wake_step_ns"]
        if (type(step) is not int or step != 250_000 or "target_randomness" not in report
                or report.get("target_anchor") != "public_client_eof_return"):
            raise ValueError("invalid public wake schedule")
        def wake(base, ticket):
            return base + ((ticket + step - 1) // step) * step
        write_wake = wake(armed + 1_000_000_000, draw["write_ticket"] * draw["tick_ns"])
        close_wake = wake(armed + 1_400_000_000, draw["close_ticket"] * draw["tick_ns"])
        if start < write_wake or closing < close_wake:
            raise ValueError("release preceded its selected public wake")
        result["public_wakes"] = dict(step_ns=step, selected_ns=[write_wake, close_wake],
                                      write_lateness_ns=[start-write_wake, end-write_wake],
                                      close_lateness_ns=[closing-close_wake, closed-close_wake])
    if "release_word_hex" in report:
        result["release_word_hex"] = report["release_word_hex"]
    if consuming:
        from consuming_reads import check_reads
        result["recipient_read_fit"] = check_reads(report)
    return dict(**result, answer_bytes=size, staged_before_target_ns=target-staged,
                **({"target_anchor": report["target_anchor"]} if "target_anchor" in report else {}),
                **({"target_randomness": report["target_randomness"]} if "target_randomness" in report else {}),
                admission_bracket_ns=[start,end], admission_lateness_ns=[start-target,end-target],
                close_bracket_ns=[closing,closed], close_lateness_ns=[closing-last,closed-last])


def read_before_eof(report, brackets):
    call = report["private_read_before_eof"]
    start, end = call["start_ns"], call["end_ns"]
    if (type(start) is not int or type(end) is not int or type(call["demand"]) is not int
            or not brackets[-2][1] <= start <= end <= brackets[-1][0]
            or call["demand"] != 256 or call["returned_hex"] != report["answer"].encode().hex()):
        raise ValueError("private answer read differs from the reported pre-EOF cut")
    return dict(read_bracket_ns=[start,end], returned_bytes=len(report["answer"].encode()),
                read_return_to_eof_call_start_ns=brackets[-1][0]-end,
                read_return_to_eof_return_ns=brackets[-1][1]-end)


def check_launch(session, policy, policy_hash, client, prompt, answer):
    launch = json.loads((session / "result.json").read_bytes())
    image = json.loads((session / "image-replay.json").read_bytes())
    expected, = (p for p in PROFILES if p.policy == policy_hash and p.client == client)
    active, = (e for e in launch["running"] if e["EnclaveID"] == launch["launch"]["EnclaveID"])
    approved_policy = json.loads(policy.read_bytes())
    if (image["image_sha256"] != expected.image or active["Flags"] != "NONE"
            or active["State"] != "RUNNING" or not launch["passed"]
            or launch["remaining_enclaves"] or launch["initial_enclaves"]
            or (launch["prompt"], launch["answer"], launch["token_limit"]) != (prompt, answer, 2)
            or launch["initial_small_hugepages"] != launch["final_small_hugepages"]
            or any(approved_policy[key.lower()] != value or active["Measurements"][key] != value
                   for key,value in image["pcrs"].items())
            or set(image["pcrs"]) != {"PCR0","PCR1","PCR2"}):
        raise ValueError("different timed service image, launch or cleanup")
    return active["EnclaveID"]


def checkpoint_result(report, addressed=False, *, dispatcher_clients=DISPATCH_CLIENTS):
    event = report["readiness"]
    keys = {"bit", "start_ns", "deadline_ns", "observed_ns"}
    absent=(report["client_sha256"]==DISPATCH_REAL and event.get("bit") is None and event.get("observed_ns") is None)
    if "sender_pid" in event:
        pid = event["sender_pid"]
        if (absent or report["client_sha256"] not in dispatcher_clients or type(pid) is not int
                or pid <= 0 or type(report.get("checkpoint_client_pid")) is not int
                or pid != report["checkpoint_client_pid"]):
            raise ValueError("different notification sender")
        keys.add("sender_pid")
    if "enrolled_inode" in event or "sender_inode" in event:
        inode = event.get("enrolled_inode")
        if ("sender_pid" not in event or type(inode) is not int or not 0 < inode < 2**64
                or type(event.get("sender_inode")) is not int or inode != event["sender_inode"]):
            raise ValueError("different notification process identity")
        keys.update(("enrolled_inode", "sender_inode"))
    if "publication_delay_ns" in event:
        from checkpoint_observer import PUBLICATION_DELAY_NS
        if ("sender_inode" not in keys or type(event["publication_delay_ns"]) is not int
                or event["publication_delay_ns"]!=PUBLICATION_DELAY_NS):
            raise ValueError("invalid dispatcher publication delay")
        keys.add("publication_delay_ns")
    if "joined_handoff" in event:
        from direct_joined_trace import PROFILE
        from sender_exit_readset import PROFILE as READ_SET
        if ("publication_delay_ns" not in keys or event["joined_handoff"] != PROFILE
                or event.get("sender_exit_wait") != READ_SET):
            raise ValueError("invalid direct joined handoff profile")
        keys.add("joined_handoff")
    if "notification_wait" in event:
        from notification_receiver import KERNEL_NOTIFICATION_WAIT
        if "joined_handoff" not in keys or event["notification_wait"] != KERNEL_NOTIFICATION_WAIT:
            raise ValueError("invalid kernel notification wait profile")
        keys.add("notification_wait")
    if "sender_exit_wait" in event:
        from sender_exit_trace import READ_SET_PROFILE
        if ("publication_delay_ns" not in keys or event["sender_exit_wait"] != READ_SET_PROFILE):
            raise ValueError("invalid dispatcher sender exit wait profile")
        keys.add("sender_exit_wait")
    if "sender_exit_receipts" in event:
        if "sender_exit_wait" not in keys or event["sender_exit_receipts"] != "both":
            raise ValueError("invalid sender exit receipt selection")
        keys.add("sender_exit_receipts")
    if "publication_ns" in event:
        span = event["publication_ns"]
        if (absent or "sender_inode" not in keys or not isinstance(span,list) or len(span)!=2
                or type(event["observed_ns"]) is not int or any(type(t) is not int for t in span)
                or not event["observed_ns"]<=span[0]<=span[1]):
            raise ValueError("invalid dispatcher publication bracket")
        keys.add("publication_ns")
    if "publication_poll_ns" in event:
        from checkpoint_observer import RECEIPT_POLL_NS
        if ("publication_delay_ns" not in keys or "publication_signal_ns" in event
                or type(event["publication_poll_ns"]) is not int or event["publication_poll_ns"]!=RECEIPT_POLL_NS):
            raise ValueError("invalid caller-timed receipt wait")
        keys.add("publication_poll_ns")
    if "publication_signal_ns" in event:
        span = event["publication_signal_ns"]
        if (not {"publication_ns","publication_delay_ns"}<=keys or not isinstance(span,list)
                or len(span)!=2 or any(type(t) is not int for t in span)
                or not max(event["publication_ns"][1],event["observed_ns"]+event["publication_delay_ns"])<=span[0]<=span[1]):
            raise ValueError("invalid gated publication signal bracket")
        keys.add("publication_signal_ns")
    numeric={"start_ns","deadline_ns"} if absent else keys-{"publication_ns","publication_signal_ns","sender_exit_wait","sender_exit_receipts","joined_handoff","notification_wait"}
    if set(event) != keys or any(type(event[k]) is not int for k in numeric):
        raise ValueError("malformed checkpoint observation")
    bit = event["bit"]
    seconds = report.get("checkpoint_seconds",210 if bit and (report["client_sha256"] not in COVER_CLIENTS or addressed) else 30)
    if type(seconds) is not int or not 1<=seconds<=210:
        raise ValueError("invalid public checkpoint budget")
    if ((not absent and bit not in (0, 1)) or event["start_ns"] < 0 or
            event["deadline_ns"] - event["start_ns"] != seconds * 10**9 or
            (not absent and event["observed_ns"] < event["deadline_ns"])):
        raise ValueError("checkpoint bit or observation time differs from fixture")
    return event


def check_immutable_direct_checkpoint(client, checkpoint, reference):
    expected = {"executable": "sealed-memfd", "checkpoint": "immutable-fd"}
    if (client != DISPATCH_COVER or not checkpoint or "publication_delay_ns" not in checkpoint
            or "standby_worker" in reference or reference.get("reference_images") != expected
            or reference.get("immutable_checkpoint_recomputed") is not True):
        raise ValueError("gated direct reference with an immutable authenticated checkpoint required")


def replay(verifier, session, require_private_pipe=False, require_read_before_eof=False, require_last_writer=False,
           require_writer_gate=False, require_staged_output=False, require_target_jitter=False, require_public_eof=False, fixture_case="hello",
           require_notification_entry=False, require_prearmed_entry=False, require_checkpoint_queue=False, require_addressed_reference=False,private_prompt=None,reference_binary=None,require_joined_delivery=False,require_private_read_chunks=False,
           require_prestarted_decoder=False,require_request_gated_decoder=False,require_async_startup=False,require_standby_worker=False,require_disjoint_domains=False,require_local_worker_memory=False,
           require_preadmission_placement=False,require_retirement_wait=False,require_eof_retirement=False,require_scheduled_retirement=False,require_cleanup_residency=False,require_count_before_wait=False,disclose_notification_receipt_time=False,require_receipt_sender=False,require_receipt_process=False,require_dispatcher_send_census=False,require_ticket_endpoint=False,require_ticket_stream=False,require_ticket_vfs=False,require_dispatch_enqueue=False,require_receipt_queue=False,assume_exclusive_notification_channel=False,require_publication_bracket=False,require_publication_gate=False,require_publication_signal=False,require_caller_timed_wait=False,
           require_publication_timer=False, require_sender_exit_trace=False, require_sender_exit_read_set=False,
           require_immutable_direct_checkpoint=False, reference_checkpoint=None, require_direct_joined_handoff=False,
           require_kernel_notification_wait=False, require_receipt_gated_output=False, require_common_receipt_wait=False):
    require_receipt_gated_output = require_receipt_gated_output or require_common_receipt_wait
    require_direct_joined_handoff = require_direct_joined_handoff or require_kernel_notification_wait
    require_immutable_direct_checkpoint = require_immutable_direct_checkpoint or reference_checkpoint is not None
    policy = session / "policy.json"
    policy_hash = hashlib.sha256(policy.read_bytes()).hexdigest()
    if hashlib.sha256(verifier.read_bytes()).hexdigest() != VERIFIER:
        raise ValueError("wrong verifier")
    report = json.loads((session / "summary.json").read_bytes())
    if (report["policy_sha256"] != policy_hash or
            (policy_hash,report["client_sha256"]) not in {(p.policy,p.client) for p in PROFILES}):
        raise ValueError("wrong client and policy pairing")
    frames = read_frames((session / "public-frames.bin").read_bytes())
    prompt, answer = FIXTURE_CASES[fixture_case]
    checkpoint = None
    expected_exit = 0
    if report["client_sha256"] in CHECKPOINT_CLIENTS:
        checkpoint = checkpoint_result(report,(session/"addressed-reference.json").is_file())
        expected_exit = int(not checkpoint["bit"])
        if report["client_sha256"] in COVER_CLIENTS and fixture_case!="hello":
            raise ValueError("cover transport requires its public hello request")
        if expected_exit or report["client_sha256"] in COVER_CLIENTS:
            answer = ""
    elif "readiness" in report:
        raise ValueError("readiness evidence requires the checkpoint client")
    staged = report.get("staged_publication", {})
    marked_writer = "receipt_gate" in staged
    from staged_dispatch import RECEIPT_GATE, LEGACY_RECEIPT_GATE
    if require_common_receipt_wait and staged.get("receipt_gate") != RECEIPT_GATE:
        raise ValueError("shared staged receipt wait required")
    if marked_writer and (report["client_sha256"] not in DISPATCH_CLIENTS or
            (staged["receipt_gate"] == LEGACY_RECEIPT_GATE and report["client_sha256"] != DISPATCH_REAL)):
        raise ValueError("genuine staged writer evidence requires the enrolled genuine dispatcher")
    if require_receipt_gated_output or marked_writer:
        if (not staged or not checkpoint or not checkpoint.get("publication_delay_ns")
                or (report["client_sha256"] == DISPATCH_REAL and not marked_writer)):
            raise ValueError("receipt-gated staged output evidence required")
        require_direct_joined_handoff = True
    handoff = session / "direct-joined-trace.json"
    if (require_direct_joined_handoff or "joined_handoff" in (checkpoint or {})) and not handoff.is_file():
        raise ValueError("complete enrolled dispatcher direct-handoff trace required")
    if require_caller_timed_wait and (checkpoint is None or "publication_poll_ns" not in checkpoint):
        raise ValueError("caller-timed receipt wait required")
    if require_publication_signal and (checkpoint is None or "publication_signal_ns" not in checkpoint):
        raise ValueError("measured post-gate publisher signal required")
    if require_publication_gate and (checkpoint is None or "publication_delay_ns" not in checkpoint):
        raise ValueError("receipt-relative publication gate required")
    if require_publication_bracket and (checkpoint is None or "publication_ns" not in checkpoint):
        raise ValueError("measured receipt publication required")
    if (report["client_exit"] != expected_exit or report["answer"] != answer or report["prompt"] != prompt
            or report["token_limit"] != 2):
        raise ValueError("unexpected fixture result")
    if report["observed_payload_bytes"] != {k:len(v) for k,v in frames.items()}:
        raise ValueError("observer length summary differs from capture")
    at = report["offer_observed_at"]
    if at > report["first_flight_observed_at"]:
        raise ValueError("observer clock moved backwards")
    def verify(challenge, offer):
        return subprocess.run([verifier, policy, challenge.hex(), str(at)], input=offer, capture_output=True)
    offer, nonce = frames["offer"], frames["challenge"]
    approved = verify(nonce, offer)
    approved.check_returncode()
    receipt = json.loads(approved.stdout)
    if (receipt["max_request_bytes"], receipt["max_response_bytes"]) != (1052, 16):
        raise ValueError("unexpected approved dimensions")
    def flip(data):
        return data[:-1] + bytes([data[-1] ^ 1])
    for challenge, evidence in ((flip(nonce), offer), (nonce, flip(offer))):
        if verify(challenge, evidence).returncode != 1:
            raise ValueError("mutated approval control did not reject normally")
    result = dict(approval=receipt, observed_payload_bytes={k:len(v) for k,v in frames.items()},
                public_prompt=report["prompt"], private_client_output_on_fixture=report["answer"],
                receipt_sha256_of_response=frames["receipt"].hex(), rejected_controls=["different nonce","modified signed offer"])
    if checkpoint is not None:
        enclave_id = check_launch(session, policy, policy_hash, report["client_sha256"], prompt, answer)
        sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"tee/release"))
        from observer_tcp_returns import replay as replay_calls
        trace = replay_calls(json.loads((session/"socket-returns.json").read_bytes()), packets(frames))
        if "checkpoint_clock_origin_ns" in report:
            if report["checkpoint_clock_origin_ns"] != checkpoint["start_ns"] or "checkpoint_seconds" not in report:
                raise ValueError("cutoff differs from the public forwarding clock")
            from commit_observer import response_prefix, send_indices
            cap = response_prefix(trace,checkpoint["deadline_ns"]-checkpoint["start_ns"])
            if cap < 4+len(frames["response"]) and checkpoint["bit"]:
                raise ValueError("positive checkpoint before a complete response could reach its worker")
            result["response_byte_upper_bound_at_cutoff"] = cap
            result["public_clock_send_returns_ns"] = {
                phase: trace["observer_monotonic_brackets_ns"][send_indices(trace,phase)[1]][1]
                for phase in ("challenge","offer","request","response","receipt")
            }
        consumed=session/"eof-retirement-consumed.json"
        if "eof_retirement" in report or consumed.exists():
            real=report["client_sha256"]==DISPATCH_REAL
            event=report["eof_retirement"]
            anchor=report["public_eof_ns" if real else "public_eof_before_private_join_ns"]
            join=report["post_eof_join_entry_ns" if real else "private_join_entry_ns"]
            origin=report.get("request_trace_origin_ns",report.get("checkpoint_clock_origin_ns"))
            eof_end=trace["observer_monotonic_brackets_ns"][-1][1]
            if (report["client_sha256"] not in DISPATCH_CLIENTS or consumed.exists()!=real
                    or set(event)!={"begin_ns","end_ns","bytes"} or event["bytes"]!=1
                    or any(type(n) is not int for n in (anchor,join,*event.values()))
                    or not origin+eof_end<=anchor<=event["begin_ns"]<=event["end_ns"]<=join):
                raise ValueError("retirement write outside the public EOF and join interval")
            if real:
                receipt=json.loads(consumed.read_bytes())
                if receipt["command"]!=2 or receipt["seen_ns"]<join:
                    raise ValueError("genuine retirement command not observed")
                topology_file=session/"reserved-core-topology.json"
                placement_file=session/"relay-placement.json"
                if topology_file.is_file() or placement_file.is_file():
                    from standby_worker import verify_relay_domains
                    topology=json.loads(topology_file.read_bytes())
                    cpus=json.loads(placement_file.read_bytes())
                    relay=set(cpus["relay_affinity"])
                    core=set(topology["siblings"])
                    launch=json.loads((session/"result.json").read_bytes())["launch"]
                    if (not relay or cpus["relay_affinity"]!=sorted(relay) or relay & core
                            or cpus["collector_cgroup_cpus"]!=sorted(relay) or cpus["cid"]!=launch["EnclaveCID"]
                            or topology["cpu"] not in core or not core<=set(topology["last_cache_cpus"])
                            or not core<=set(topology["numa_cpus"])
                            or not 0<topology["seen_ns"]<=cpus["relay_seen_ns"]<=cpus["seen_ns"]<checkpoint["start_ns"]):
                        raise ValueError("invalid genuine relay CPU reservation or sample order")
                    verify_relay_domains(topology,relay)
                    if (receipt["reader_cpu"]!=topology["cpu"] or receipt["read_bytes"]!=1
                            or not topology["seen_ns"]<=receipt["armed_ns"]<=cpus["relay_seen_ns"]
                            or not event["begin_ns"]<=receipt["received_ns"]<=receipt["seen_ns"]):
                        raise ValueError("genuine retirement reader differs from its armed read")
                    result["genuine_retirement_reader"]=dict(
                        armed_before_clock_ns=checkpoint["start_ns"]-receipt["armed_ns"],
                        read_return_seen_after_eof_ns=receipt["received_ns"]-(origin+eof_end))
                    result["genuine_relay_placement"]=dict(relay_cpus=sorted(relay),reserved_core=sorted(core))
            elif not (session/"isolated-worker.json").is_file():
                raise ValueError("cover retirement missing retained worker")
            result["eof_retirement"]=dict(write_after_eof_return_ns=event["begin_ns"]-(origin+eof_end),
                                          write_duration_ns=event["end_ns"]-event["begin_ns"])
            if (session/"eof-retirement-entry.json").exists() or (session/"eof-retirement.trace").exists():
                from eof_retirement_trace import check as check_retirement_write
                result["eof_retirement"].update(check_retirement_write(session,event["begin_ns"]))
        if "cleanup_anchor_sent_ns" in report or (session/"scheduled-retirement.json").exists():
            from scheduled_retirement import check as check_schedule
            from standby_worker import replay as replay_reservation
            real=report["client_sha256"]==DISPATCH_REAL
            anchor=report["public_eof_ns" if real else "public_eof_before_private_join_ns"]
            join=report["post_eof_join_entry_ns" if real else "private_join_entry_ns"]
            origin=report.get("request_trace_origin_ns",report.get("checkpoint_clock_origin_ns"))
            if (report["client_sha256"] not in DISPATCH_CLIENTS or "eof_retirement" in report
                    or not origin+trace["observer_monotonic_brackets_ns"][-1][1]<=anchor<=report["cleanup_anchor_sent_ns"]<=join):
                raise ValueError("cleanup anchor outside public EOF and join interval")
            result["scheduled_retirement"]=check_schedule(session,anchor)
            if real:
                wake=report["request_wake"]
                shadow="standby_signal_ns" in wake
                role="shadow_reservation" if shadow else "idle_reservation"
                result[role]=replay_reservation(session,wake,report,trace,idle=not shadow,shadow=shadow)
        if "request_wake" in report:
            from checkpoint_observer import request_brackets
            wake=report["request_wake"]
            sent,response_read,eof=request_brackets(report,trace)
            fields={"request_forwarded_ns","startup_wake_ns"}
            if "shadow_reservation" in result:
                fields.add("standby_signal_ns")
                if "standby_return_ns" in wake:
                    fields.add("standby_return_ns")
            if (report["client_sha256"]!=DISPATCH_REAL or not isinstance(wake,dict)
                    or set(wake)!=fields
                    or any(type(v) is not int for v in wake.values())
                    or not sent<=wake["request_forwarded_ns"]<=response_read
                    or not wake["request_forwarded_ns"]<=wake["startup_wake_ns"]<=eof):
                raise ValueError("invalid genuine request wake")
            result["request_wake"]=dict(signal_after_send_ns=wake["request_forwarded_ns"]-sent,
                wait_return_after_send_ns=wake["startup_wake_ns"]-sent)
        result.update(checkpoint=checkpoint, observer_lateness_ns=(None if checkpoint["observed_ns"] is None else checkpoint["observed_ns"]-checkpoint["deadline_ns"]),
                      enclave_id=enclave_id, tcp_commitment=trace["calls_and_public_bytes_sha256"])
    if report["client_sha256"] == PADDED_NOTIFICATION_CLIENT:
        from notification_trace import check as check_notification
        result["notification"] = check_notification(session, report)
    if report["client_sha256"] in (*PREARMED_REAL_CLIENTS,*COVER_CLIENTS):
        from prearmed_trace import check as check_prearmed
        result["prearmed"] = check_prearmed(session, report)
        if "forwarding_origin_ns" in report or (session/"worker-exit.json").is_file():
            from commit_observer import bounds
            if report["client_sha256"] not in (*PREARMED_REAL_CLIENTS,*LOCAL_RECEIPT_CLIENTS):
                raise ValueError("different worker for receipt commit bracket")
            result["commit_bracket"] = bounds(session,report,result["prearmed"],trace)
    if report["client_sha256"] in CLOSE_BEFORE_OUTPUT:
        sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"tee/release"))
        from observer_tcp_returns import replay as replay_calls
        wire = packets(frames)
        trace = replay_calls(json.loads((session/"socket-returns.json").read_bytes()),wire)
        if "staged_output" in report:
            if not staged_policy(policy_hash, report.get("target_anchor") == "public_client_eof_return") or any(k in report for k in
                    ("private_pipe", "private_read_before_eof", "stdout_drain_started_ns",
                     "socket_eof_before_stdout_drain", "stdout_capacity_at_socket_eof", "output_writer_gate")):
                raise ValueError("inconsistent staged capture mode")
            result["staged_output"] = staged_bounds(report, trace["observer_monotonic_brackets_ns"][-1][1])
        elif "private_read_before_eof" in report:
            if policy_hash != TIMED_POLL_POLICY or any(k in report for k in
                    ("private_pipe", "stdout_capacity_at_socket_eof", "socket_eof_before_stdout_drain",
                     "stdout_drain_started_ns")):
                raise ValueError("inconsistent private output capture mode")
            result["private_read_before_eof"] = read_before_eof(report,trace["observer_monotonic_brackets_ns"])
        else:
            capacity = report["stdout_capacity_at_socket_eof"]
            drain = report["stdout_drain_started_ns"]
            if (report["socket_eof_before_stdout_drain"] is not True or type(capacity) is not int or
                    capacity < len(report["answer"].encode()) or type(drain) is not int or
                    drain < trace["observer_monotonic_brackets_ns"][-1][1]):
                raise ValueError("inconsistent socket EOF and stdout drain observations")
            result.update(stdout_capacity_at_socket_eof=capacity, socket_eof_before_stdout_drain=True)
        result["tcp_commitment"] = trace["calls_and_public_bytes_sha256"]
        if report["client_sha256"] == TIMED_REQUEST_CLIENT:
            from receipt_cursor import receipt_cuts
            result["local_receipt_cursor_at_peer_returns"] = receipt_cuts(trace)
            # Index the calls in the validated trace. Each leg can fragment
            # and each phase includes header reads, payload reads and writes.
            previous_calls = sum(len(phase[field]) for phase in trace["phases"][:4]
                                 for field in ("header_recv_returns","payload_recv_returns","frame_send_returns"))
            brackets = trace["observer_monotonic_brackets_ns"]
            result["second_forward_to_first_request_read_return_ns"] = (
                brackets[previous_calls][1] - brackets[previous_calls-1][1])
            # The observer and its native client child use the same host
            # monotonic clock. Sending the last handshake bytes can race
            # client authentication, so enclose it with the send *start*.
            second_send_start = brackets[previous_calls-1][0]
            first_request_read = brackets[previous_calls][1]
            earliest_release = second_send_start + 1_000_000_000
            if first_request_read < earliest_release:
                raise ValueError("client request preceded its host-clock release bound")
            result["client_request_release"] = {
                "final_second_flight_send_start_ns": second_send_start,
                "release_return_bracket_ns": [earliest_release, first_request_read],
                "combined_excess_ns": first_request_read - earliest_release,
            }
            if policy_hash in (TIMED_RESPONSE_POLICY, BORROWED_RESPONSE_POLICY, TIMED_POLL_POLICY, ABSOLUTE_POLL_POLICY, SEPARATE_DEADLINES_POLICY):
                check_launch(session, policy, policy_hash, report["client_sha256"], prompt, answer)
                request = trace["phases"][4]
                if request["phase"] != "request" or trace["phases"][5]["phase"] != "response":
                    raise ValueError("different request/response phase order")
                last = previous_calls + sum(len(request[field]) for field in (
                    "header_recv_returns","payload_recv_returns","frame_send_returns")) - 1
                # Observable host returns on the relay leg. The guest's clock
                # sample and the time bytes became available are not observed.
                result["request_forward_to_first_response_read_return_ns"] = (
                    brackets[last+1][1] - brackets[last][1])
                # These brackets enclose both the final guest read and first
                # guest write even if the read raced the host send return.
                enclosing = brackets[last+1][1] - brackets[last][0]
                result["request_send_start_to_response_read_return_ns"] = enclosing
                response_delay_ns = 181_000_000_000 if policy_hash == SEPARATE_DEADLINES_POLICY else 180_000_000_000
                if policy_hash == SEPARATE_DEADLINES_POLICY:
                    start, end = brackets[last][0], brackets[last+1][1]
                    result["guest_response_elapsed_lower_bound_ns"] = response_delay_ns
                    result["response_gate_intervals_by_assumed_excess_ppm"] = {
                        str(ppm): poll_interval(start, end, ppm, delay_ns=response_delay_ns)
                        for ppm in (0, 12, 13, 20, 100)
                    }
                result["min_guest_minus_host_elapsed_ns_on_armed_path"] = max(
                    0, response_delay_ns - enclosing)
                if policy_hash in (TIMED_POLL_POLICY, ABSOLUTE_POLL_POLICY, SEPARATE_DEADLINES_POLICY):
                    response = trace["phases"][5]
                    response_calls = sum(len(response[field]) for field in (
                        "header_recv_returns","payload_recv_returns","frame_send_returns"))
                    # The client needs the final response byte before writing its
                    # receipt. Kernel visibility can precede the sender's return.
                    # Full receipt followed by orderly EOF establishes local
                    # completion under the checked close-before-output client.
                    result["client_receipt_completion_bracket_ns"] = [
                        brackets[last+response_calls][0], brackets[-1][1]]
                    if "private_read_before_eof" in report:
                        # Positive private output follows the client's completed receipt
                        # write even when the peer deliberately delays its EOF call.
                        result["client_receipt_completion_bracket_ns"][1] = report["private_read_before_eof"]["end_ns"]
                    if "private_pipe" in report:
                        result["private_output"] = private_pipe_bounds(report,brackets,last+response_calls)
                    start, end = brackets[last][0], brackets[last+1][1]
                    # Least nonnegative integer ppm consistent with *this
                    # bracket* at zero additive allowance. A zero span
                    # cannot contain a positive guest wait at any finite rate.
                    span = end - start
                    deficit = max(0, 180_000_000_000 - span)
                    minimum_ppm = (deficit * 1_000_000 + span - 1) // span if span else None
                    result["poll_clock_sensitivity"] = {
                        "host_origin": "relay observer monotonic origin",
                        "final_request_send_start_ns": start,
                        "first_response_recv_return_ns": end,
                        "guest_elapsed_lower_bound_ns": 180_000_000_000,
                        "assumed_additive_allowance_ns": 0,
                        "minimum_compatible_excess_ppm": minimum_ppm,
                        "conditional_intervals_by_assumed_excess_ppm": {
                            str(ppm): poll_interval(start,end,ppm) for ppm in (12,13,20,100)
                        },
                    }
    if report["client_sha256"] in COVER_CLIENTS:
        result["role"] = "public transport simulator"
        result["cover_client_stdout"] = result.pop("private_client_output_on_fixture")
    if (private_prompt is not None or reference_binary is not None) and not (session/"addressed-reference.json").is_file():
        raise ValueError("missing private reference evidence")
    if (session/"addressed-reference.json").is_file():
        from addressed_reference import check as check_addressed_reference
        result["addressed_reference"] = check_addressed_reference(session,result,report,private_prompt,reference_binary,trace,reference_checkpoint)
        launch = json.loads((session/"result.json").read_bytes())
        if "forwarded_receipt_bytes" in launch:
            from relay_extent import extent
            if launch["forwarded_receipt_bytes"]!=0 or launch["relay_exit"]!=0:
                raise ValueError("different addressed transport interruption")
            result["interruption"] = extent(session,launch["launch"],0)
    if "held_receipt_clock_origin_ns" in report:
        origin = report["held_receipt_clock_origin_ns"]
        from commit_observer import send_indices
        first,_ = send_indices(trace,"receipt")
        receive = origin + trace["observer_monotonic_brackets_ns"][first-1][1]
        send = origin + trace["observer_monotonic_brackets_ns"][first][0]
        event = result["checkpoint"]
        if not (report["client_sha256"] in (*PREARMED_REAL_CLIENTS,*LOCAL_RECEIPT_CLIENTS) and event["bit"] == 1
                and report.get("forwarding_origin_ns",origin) == origin
                and 0 <= origin <= event["start_ns"] <= receive < event["deadline_ns"]
                and event["observed_ns"] <= send):
            raise ValueError("receipt forwarding began before positive public checkpoint")
        result["receipt_received_before_cutoff_ns"] = event["deadline_ns"] - receive
        result["receipt_forwarding_after_notification_ns"] = send - event["observed_ns"]
    if (session/"simulator.json").is_file() and "queue_gate" in result.get("prearmed", {}):
        from check_gated_simulator import compare
        result["queue_comparison"] = compare(result,json.loads((session/"simulator.json").read_bytes()))
    if "private_output_reads" in report:
        if report["client_sha256"]!=DISPATCH_REAL or checkpoint is None:
            raise ValueError("private output reads require genuine dispatcher evidence")
        from dispatcher_reads import check as check_reads
        result["private_output_reads"]=check_reads(report["private_output_reads"],report["answer"].encode(),
            checkpoint["start_ns"],result["prearmed"]["target_ns"])
    if "private_output_reads" in result.get("addressed_reference",{}):
        result["private_output_reads"]=result["addressed_reference"]["private_output_reads"]
    if "writer_retirement" in report:
        from writer_retirement import check as check_retirement
        if checkpoint is None or "private_output_reads" not in result:
            raise ValueError("writer retirement requires measured pipe reads")
        result["writer_retirement"]=check_retirement(report["writer_retirement"],checkpoint["deadline_ns"],result["private_output_reads"])
    if "staged_publication" in report:
        from staged_dispatch import check as check_staged
        if "writer_retirement" not in result:
            raise ValueError("staged publication requires retained writer")
        reads=result["private_output_reads"]
        earliest=result["writer_retirement"]["acquired_ns"]
        addressed=result.get("addressed_reference")
        if addressed is not None:
            earliest=max(earliest,addressed.get("addressed_record_received_ns",checkpoint["observed_ns"]))
        elif reads["cumulative_bytes"]:
            earliest=max(earliest,result["prearmed"]["target_ns"])
        result["staged_publication"]=check_staged(report["staged_publication"],checkpoint["deadline_ns"],reads,earliest,
                                                  retirement=result["writer_retirement"], checkpoint=checkpoint if marked_writer else None)
    if require_count_before_wait and not {"queued_before_wait","poll_masks"} <= result.get("private_output_reads",{}).keys():
        raise ValueError("missing counted dispatcher waits")
    if require_private_read_chunks and "private_output_reads" not in result:
        raise ValueError("missing dispatcher private pipe reads")
    if require_cleanup_residency:
        reservation=result.get("shadow_reservation") or result.get("idle_reservation") or result.get("addressed_reference",{}).get("standby_worker",{})
        if "locked_at_cleanup_opportunity_bytes" not in reservation:
            raise ValueError("worker reservation not measured at the fixed cleanup opportunity")
    if require_scheduled_retirement and "scheduled_retirement" not in result:
        raise ValueError("publicly scheduled cleanup evidence required")
    if "scheduled_retirement" in result and report["client_sha256"]!=DISPATCH_REAL:
        if "scheduled_retirement" not in result.get("addressed_reference",{}).get("standby_worker",{}):
            raise ValueError("scheduled cleanup lacks enrolled addressed reservation")
    if "eof_retirement" in result and report["client_sha256"]!=DISPATCH_REAL:
        standby=result.get("addressed_reference",{}).get("standby_worker",{})
        if "worker_exit_seen_after_eof_ns" not in standby:
            raise ValueError("EOF command requires observed successful retained worker exit")
    if require_eof_retirement and result.get("eof_retirement",{}).get("accepted_bytes")!=1:
        raise ValueError("traced public EOF retirement write required")
    if require_retirement_wait:
        standby=result.get("addressed_reference",{}).get("standby_worker",{})
        if "retirement_wait_before_public_eof_ns" not in standby:
            raise ValueError("live retirement wait and post-EOF worker release evidence required")
    if require_preadmission_placement:
        standby=result.get("addressed_reference",{}).get("standby_worker",{})
        if "placement_before_public_clock_ns" not in standby or not standby.get("relay_domains_sampled"):
            raise ValueError("pre-admission CPU placement evidence required")
    if require_local_worker_memory:
        standby=result.get("addressed_reference",{}).get("standby_worker",{})
        if not standby.get("worker_memory_on_cpu_node"):
            raise ValueError("local worker memory placement evidence required")
    if require_disjoint_domains:
        standby=result.get("addressed_reference",{}).get("standby_worker")
        if (standby is None or not standby.get("relay_domains_sampled")
                or standby["relay_cpus_sharing_last_level_cache"]
                or standby["relay_cpus_sharing_numa_node"]):
            raise ValueError("disjoint cache and NUMA CPU placement not observed")
    if require_standby_worker and "standby_worker" not in result.get("addressed_reference",{}):
        raise ValueError("missing isolated standby worker")
    if require_async_startup and "startup_wake_after_request_ns" not in result.get("addressed_reference",{}):
        raise ValueError("missing protected startup wake observation")
    if require_request_gated_decoder and "decoder_started_after_request_ns" not in result.get("addressed_reference",{}):
        raise ValueError("missing private startup after forwarded request")
    if require_prestarted_decoder and "prestarted_decoder" not in result.get("addressed_reference", {}):
        raise ValueError("missing independent pre-cutoff private decoder observation")
    reference = result.get("addressed_reference", {})
    publication = "client_success_seen_before_slot_published_ns" in reference
    joined_delivery = publication or "client_success_seen_before_private_send_return_ns" in reference
    if require_joined_delivery and not joined_delivery:
        raise ValueError("positive private delivery after observed dispatcher client success required")
    if require_immutable_direct_checkpoint:
        check_immutable_direct_checkpoint(report["client_sha256"], checkpoint, result.get("addressed_reference", {}))
    if require_addressed_reference and "addressed_reference" not in result:
        raise ValueError("live private reference and addressed delivery evidence required")
    if require_checkpoint_queue and not ({"queue_gate","queue_miss"} & result.get("prearmed", {}).keys()):
        raise ValueError("checkpoint queue gate evidence required")
    if require_prearmed_entry and result.get("prearmed", {}).get("read_seen_before_cutoff_ns", 0) <= 0:
        raise ValueError("independent observation of timer read before cutoff required")
    if require_notification_entry and not result.get("notification", {}).get("observed_before_target"):
        raise ValueError("independent observation of entry before the notification target required")
    if require_read_before_eof and "private_read_before_eof" not in result:
        raise ValueError("private read before EOF evidence required")
    if require_private_pipe and "private_output" not in result:
        raise ValueError("timed-poll private pipe evidence required")
    if require_last_writer and "last_writer" not in result.get("private_output", {}):
        raise ValueError("last output writer observation required")
    if require_writer_gate and "writer_gate" not in result.get("private_output", {}):
        raise ValueError("retained writer observation required")
    if require_staged_output and "staged_output" not in result:
        raise ValueError("staged answer evidence required")
    if require_public_eof and result.get("staged_output", {}).get("target_anchor") != "public_client_eof_return":
        raise ValueError("public EOF deadline anchor required")
    if require_target_jitter and "target_randomness" not in result.get("staged_output", {}):
        raise ValueError("independent target ticket evidence required")
    endpoint = session / "ticket-endpoint.json"
    if require_ticket_endpoint or endpoint.exists():
        if (report["client_sha256"] not in COVER_CLIENTS or checkpoint is None
                or "enrolled_inode" not in checkpoint or "cover_transport" not in result.get("prearmed", {})
                or not endpoint.is_file()):
            raise ValueError("credentialed ticket endpoint evidence required")
        from ticket_endpoint import check as check_endpoint
        result["ticket_endpoint"] = check_endpoint(json.loads(endpoint.read_bytes()),
            report["checkpoint_client_pid"], checkpoint["enrolled_inode"])
    writes = session / "ticket-writes.json"
    if require_ticket_endpoint or writes.exists():
        if "ticket_endpoint" not in result or not writes.is_file():
            raise ValueError("cover ticket write census required")
        from ticket_endpoint import check_writes
        dispatch = result["prearmed"]
        result["ticket_writes"] = check_writes(json.loads(writes.read_bytes()),
            report["checkpoint_client_pid"],dispatch,dispatch["cover_transport"]["ticket_fd"])
    census = session / "dispatcher-sends.json"
    if require_dispatcher_send_census or census.exists():
        if report["client_sha256"] not in DISPATCH_CLIENTS or not census.is_file():
            raise ValueError("dispatcher sendto census required")
        from dispatcher_sends import check as check_sends
        result["dispatcher_sends"] = check_sends(json.loads(census.read_bytes()),
            report["checkpoint_client_pid"],result["prearmed"])
    enqueue = session / "dispatch-enqueue.json"
    if require_dispatch_enqueue or enqueue.exists():
        if (not enqueue.is_file() or "dispatcher_sends" not in result
                or not ((session/"notification-endpoint.json").is_file() or "ticket_endpoint" in result)
                or checkpoint is None or "sender_inode" not in checkpoint):
            raise ValueError("dispatcher enqueue requires enrolled receiver, process identity and send census")
        from dispatch_enqueue import check as check_enqueue, enrollment
        result["dispatch_enqueue"] = check_enqueue(json.loads(enqueue.read_bytes()),
            enrollment(session),result["prearmed"],checkpoint,result["dispatcher_sends"])
    queue = session / "receipt-queue.json"
    if require_receipt_queue or queue.exists():
        reader = session / "notification-reader.json"
        if not queue.is_file() or not reader.is_file() or "dispatch_enqueue" not in result:
            raise ValueError("selected receiver copy and dispatch enqueue evidence required")
        from receipt_queue import check as check_queue
        result["receipt_queue"] = check_queue(json.loads(queue.read_bytes()),json.loads(reader.read_bytes()),
            enrollment(session),json.loads(enqueue.read_bytes()))
    vfs = session / "ticket-vfs.json"
    if require_ticket_vfs or vfs.exists():
        if not vfs.is_file() or "ticket_writes" not in result:
            raise ValueError("resolved ticket write and coordinator census required")
        from ticket_vfs import check as check_vfs
        result["ticket_vfs"] = check_vfs(json.loads(vfs.read_bytes()),
            json.loads(endpoint.read_bytes()),result["ticket_writes"])
    stream = session / "ticket-stream.json"
    if require_ticket_stream or stream.exists():
        if (not stream.is_file() or checkpoint is None or "sender_inode" not in checkpoint
                or "ticket_endpoint" not in result
                or require_ticket_stream and ("ticket_writes" not in result or "dispatcher_sends" not in result)):
            raise ValueError("credentialed ticket stream and client call censuses required")
        from ticket_endpoint import check_stream
        result["ticket_stream"] = check_stream(json.loads(stream.read_bytes()),
            json.loads((session / "local-ticket.json").read_bytes()),checkpoint,result["prearmed"])
        if require_ticket_stream and not result["ticket_stream"]["observed_before_dispatch_target"]:
            raise ValueError("ticket receipt strictly before dispatcher target required")
    if require_receipt_process and (checkpoint is None or "sender_inode" not in checkpoint):
        raise ValueError("pidfd receipt evidence required")
    if require_receipt_sender and (checkpoint is None or "sender_pid" not in checkpoint):
        raise ValueError("credentialed notification receipt required")
    timer = session / "publication-timer.json"
    if require_publication_timer or timer.exists():
        reader = session / "notification-reader.json"
        if not timer.is_file() or not reader.is_file() or checkpoint is None:
            raise ValueError("enrolled publication timer evidence required")
        from publication_timer import check as check_timer
        success = None
        if joined_delivery:
            from addressed_reference import read_addressed_report
            success = read_addressed_report(session / "addressed-reference.json", checkpoint)["events"]["client_success_seen_ns"]
        result["publication_timer"] = check_timer(json.loads(timer.read_bytes()),
            json.loads(reader.read_bytes()), checkpoint, success)
    exit_trace = session / "sender-exit-trace.json"
    if require_sender_exit_trace or require_sender_exit_read_set or exit_trace.exists():
        reader = session / "notification-reader.json"
        if (report["client_sha256"] not in DISPATCH_CLIENTS or checkpoint is None
                or not exit_trace.is_file() or not reader.is_file()):
            raise ValueError("enrolled dispatcher sender exit trace required")
        from sender_exit_trace import check as check_exit_trace
        wait = check_exit_trace(json.loads(exit_trace.read_bytes()),
            json.loads(reader.read_bytes()), checkpoint, joined_delivery, require_sender_exit_read_set)
        if ("publication_timer" in result and
                wait["gate_interruptions"] != result["publication_timer"]["interruptions"]):
            raise ValueError("different gate retries in sender exit and publication traces")
        result["sender_exit_trace"] = wait
    if handoff.exists():
        from direct_joined_trace import PROFILE, check as check_direct_trace, check_available_sources
        reader = session / "notification-reader.json"
        if (report["client_sha256"] not in DISPATCH_CLIENTS or checkpoint is None
                or not handoff.is_file() or not reader.is_file()):
            raise ValueError("complete enrolled dispatcher direct-handoff trace required")
        if report["client_sha256"] == DISPATCH_COVER and (
                reference.get("joined_handoff") != PROFILE or publication != bool(checkpoint["bit"])):
            raise ValueError("direct cover handoff and its qualifying slot outcome required")
        handoff_record = json.loads(handoff.read_bytes())
        enrollment = json.loads(reader.read_bytes())
        direct = check_direct_trace(handoff_record, enrollment, checkpoint, addressed_publication=publication,
                                    require_kernel_notification_wait=require_kernel_notification_wait)
        check_available_sources(handoff_record, session, enrollment)
        if "sender_exit_trace" in result and direct["sender_wait"] != result["sender_exit_trace"]:
            raise ValueError("different waits in direct handoff and sender exit records")
        if ("publication_timer" in result and
                direct["sender_wait"]["gate_interruptions"] != result["publication_timer"]["interruptions"]):
            raise ValueError("different gate retries in direct handoff and publication timer records")
        result["direct_joined_handoff"] = direct
    if require_receipt_gated_output or marked_writer:
        if report["client_sha256"] == DISPATCH_COVER and result["staged_publication"]["bytes"] > 0:
            take = reference.get("addressed_record_received_ns")
            buffered = result["staged_publication"].get("buffered_ns")
            if (type(take) is not int or type(buffered) is not int
                    or not checkpoint["observed_ns"] + checkpoint["publication_delay_ns"] <= take <= buffered):
                raise ValueError("cover staged output requires a post-gate slot take")
    if disclose_notification_receipt_time or assume_exclusive_notification_channel:
        if report["client_sha256"] not in DISPATCH_CLIENTS or checkpoint is None:
            raise ValueError("receipt-time leakage replay requires a measured dispatcher")
        stamp=checkpoint["observed_ns"]
        result["notification_receipt_time_profile"]={
            "clock":"CLOCK_MONOTONIC", "additional_releases":[] if stamp is None else
                [{"event":"notification_received","observed_ns":stamp}],
        }
        if assume_exclusive_notification_channel:
            if ({"queue_gate","queue_miss"} & result.get("prearmed",{}).keys()
                    or result.get("receipt_queue",{}).get("queue_insertions",0)>1):
                raise ValueError("recorded additional queue insertions contradict exclusive ownership")
            result["exclusive_notification_channel"] = {
                "ownership":"assumed_from_enrollment_through_teardown",
                "conditional_receipt_origin":"enrolled_dispatcher" if stamp is not None else None,
            }
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("verifier", "session"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--fixture-case", choices=FIXTURE_CASES, default="hello")
    parser.add_argument("--private-prompt",type=Path)
    parser.add_argument("--reference-binary",type=Path)
    parser.add_argument("--require-sender-exit-trace", action="store_true")
    parser.add_argument("--require-kernel-notification-wait", action="store_true",
                        help="require one completed blocking notification recvmsg in the direct handoff")
    parser.add_argument("--require-common-receipt-wait", action="store_true",
                        help="require the same staged receipt wait used by both dispatcher roles")
    parser.add_argument("--require-receipt-gated-output", action="store_true",
                        help="verify the genuine writer gate or the staged cover slot at the qualified receipt")
    parser.add_argument("--require-direct-joined-handoff", action="store_true")
    parser.add_argument("--require-sender-exit-read-set", action="store_true")
    parser.add_argument("--reference-checkpoint", type=Path, help="immutable model path or inherited /proc/self/fd/N for strict replay")
    parser.add_argument("--require-immutable-direct-checkpoint", action="store_true")
    parser.add_argument("--require-publication-timer", action="store_true")
    parser.add_argument("--require-caller-timed-wait",action="store_true")
    parser.add_argument("--require-publication-signal",action="store_true")
    parser.add_argument("--require-publication-gate",action="store_true")
    parser.add_argument("--require-publication-bracket",action="store_true",
                        help="require a credentialed receive with publication clock evidence")
    parser.add_argument("--assume-exclusive-notification-channel",action="store_true",
                        help="apply the receipt-time profile assuming enforced per-epoch channel ownership")
    parser.add_argument("--require-receipt-queue",action="store_true",
                        help="require the selected recvmsg to copy the dispatcher's queue insertion")
    parser.add_argument("--require-dispatch-enqueue",action="store_true",
                        help="require the dispatcher to enqueue to the enrolled notification socket")
    parser.add_argument("--require-ticket-vfs",action="store_true",
                        help="require a successful coordinator write to the pinned kernel file")
    parser.add_argument("--require-ticket-stream",action="store_true",
                        help="require a complete credentialed ticket stream observed before dispatcher eligibility")
    parser.add_argument("--require-ticket-endpoint",action="store_true",
                        help="require the cover client stdin and socket identity evidence")
    parser.add_argument("--require-dispatcher-send-census",action="store_true",
                        help="require a three-task trace with a unique one-byte sendto candidate")
    parser.add_argument("--require-receipt-process",action="store_true",
                        help="require matching enrolled and received pidfd inode IDs")
    parser.add_argument("--require-receipt-sender",action="store_true",
                        help="require a received notification carrying the enrolled client PID")
    parser.add_argument("--disclose-notification-receipt-time",action="store_true",
                        help="report the additional online release for the V3 receipt-time profile")
    parser.add_argument("--require-count-before-wait",action="store_true")
    parser.add_argument("--require-private-read-chunks",action="store_true")
    parser.add_argument("--require-cleanup-residency",action="store_true")
    parser.add_argument("--require-scheduled-retirement",action="store_true")
    parser.add_argument("--require-eof-retirement",action="store_true")
    parser.add_argument("--require-retirement-wait",action="store_true")
    parser.add_argument("--require-preadmission-placement",action="store_true")
    parser.add_argument("--require-local-worker-memory",action="store_true")
    parser.add_argument("--require-disjoint-domains",action="store_true")
    parser.add_argument("--require-standby-worker",action="store_true")
    parser.add_argument("--require-async-startup", action="store_true")
    parser.add_argument("--require-request-gated-decoder", action="store_true")
    parser.add_argument("--require-prestarted-decoder", action="store_true")
    parser.add_argument("--require-joined-delivery", action="store_true")
    parser.add_argument("--require-addressed-reference", action="store_true")
    parser.add_argument("--require-checkpoint-queue", action="store_true")
    parser.add_argument("--require-prearmed-entry", action="store_true")
    parser.add_argument("--require-notification-entry", action="store_true")
    parser.add_argument("--require-private-pipe", action="store_true")
    parser.add_argument("--require-read-before-eof", action="store_true")
    parser.add_argument("--require-last-writer", action="store_true")
    parser.add_argument("--require-writer-gate", action="store_true")
    parser.add_argument("--require-staged-output", action="store_true")
    parser.add_argument("--require-public-eof", action="store_true")
    parser.add_argument("--require-target-jitter", action="store_true")
    args = parser.parse_args()
    print(json.dumps(replay(**vars(args)), indent=2))
