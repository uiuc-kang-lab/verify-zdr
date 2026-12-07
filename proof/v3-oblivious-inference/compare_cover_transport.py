"""Replay genuine and cover runs under the same public cutoff policy."""
import argparse
import json
from pathlib import Path

from development_profiles import PREARMED_REAL_CLIENTS, COVER_CLIENTS, FIXTURE_CASES
from replay_session import packets, read_frames, replay
from commit_observer import send_indices


def presence_windows(lo, hi, low, high):
    first, last = min(lo, low), max(hi, high)
    return dict(genuine_ns=[lo,hi], cover_ns=[low,high],
                possible_presence_difference_ns=[first,last-1] if first<last else [],
                certain_presence_difference_ns=([hi,low-1] if hi<low else [high,lo-1] if high<lo else []))


def compare(verifier, actual, cover, cutoff_seconds=None, require_forwarding_clock=False, fixture_case="boundary64",
            private_prompt=None, reference_binary=None, require_private_read_chunks=False, require_paired_request_wake=False,require_eof_retirement=False,require_matching_relay_cpus=False,require_paired_retirement_wait=False,require_prearmed_retirement=False,require_scheduled_retirement=False,require_matched_grants=False,require_grant_before_wake=False,require_fixed_rounds=False,require_public_grant=False,require_integer_divider=False,require_count_before_wait=False,require_forwarded_reader=False,require_writer_retirement=False,require_staged_publication=False,require_prebuffered_publication=False,disclose_notification_receipt_time=False,require_publication_bracket=False,require_publication_gate=False,require_publication_signal=False,require_caller_timed_wait=False,
            assume_exclusive_notification_channel=False, require_publication_timer=False, require_sender_exit_trace=False, require_sender_exit_read_set=False,
            require_immutable_direct_checkpoint=False, reference_checkpoint=None, require_direct_joined_handoff=False,
            require_kernel_notification_wait=False, require_receipt_gated_output=False, require_common_receipt_wait=False):
    require_receipt_gated_output = require_receipt_gated_output or require_common_receipt_wait
    require_direct_joined_handoff = require_direct_joined_handoff or require_kernel_notification_wait or require_receipt_gated_output
    require_immutable_direct_checkpoint = require_immutable_direct_checkpoint or reference_checkpoint is not None
    budgets = []
    summaries = []
    for path, expected in ((actual,PREARMED_REAL_CLIENTS),(cover,COVER_CLIENTS)):
        summary = json.loads((path/"summary.json").read_bytes())
        summaries.append(summary)
        budgets.append(summary.get("checkpoint_seconds"))
        if summary["client_sha256"] not in expected:
            raise ValueError("different client role")
    if budgets[0] != budgets[1]:
        raise ValueError("different public cutoff selection")
    if cutoff_seconds is not None and budgets[0] != cutoff_seconds:
        raise ValueError("different requested cutoff budget")
    measured = budgets[0] is not None
    left = replay(verifier,actual,fixture_case=fixture_case,require_prearmed_entry=True,
                  disclose_notification_receipt_time=disclose_notification_receipt_time,
                  assume_exclusive_notification_channel=assume_exclusive_notification_channel,
                  require_publication_timer=require_publication_timer, require_sender_exit_trace=require_sender_exit_trace,
                  require_sender_exit_read_set=require_sender_exit_read_set, require_direct_joined_handoff=require_direct_joined_handoff,
                  require_kernel_notification_wait=require_kernel_notification_wait, require_receipt_gated_output=require_receipt_gated_output,
                  require_common_receipt_wait=require_common_receipt_wait,
                  require_publication_bracket=require_publication_bracket,require_publication_gate=require_publication_gate,require_publication_signal=require_publication_signal,require_caller_timed_wait=require_caller_timed_wait,
                  require_count_before_wait=require_count_before_wait,require_private_read_chunks=require_private_read_chunks or require_forwarded_reader,require_eof_retirement=require_eof_retirement,require_scheduled_retirement=require_scheduled_retirement)
    from addressed_reference import private_input
    protected_input=private_input(private_prompt) if private_prompt is not None else None
    right = replay(verifier,cover,fixture_case="hello",require_prearmed_entry=True,
                   private_prompt=protected_input,reference_binary=reference_binary,
                   require_immutable_direct_checkpoint=require_immutable_direct_checkpoint, reference_checkpoint=reference_checkpoint,
                   disclose_notification_receipt_time=disclose_notification_receipt_time,
                  assume_exclusive_notification_channel=assume_exclusive_notification_channel,
                  require_publication_timer=require_publication_timer, require_sender_exit_trace=require_sender_exit_trace,
                  require_sender_exit_read_set=require_sender_exit_read_set, require_direct_joined_handoff=require_direct_joined_handoff,
                  require_kernel_notification_wait=require_kernel_notification_wait, require_receipt_gated_output=require_receipt_gated_output,
                  require_common_receipt_wait=require_common_receipt_wait,
                  require_publication_bracket=require_publication_bracket,require_publication_gate=require_publication_gate,require_publication_signal=require_publication_signal,require_caller_timed_wait=require_caller_timed_wait,
                  require_count_before_wait=require_count_before_wait,require_private_read_chunks=require_private_read_chunks or require_forwarded_reader,require_eof_retirement=require_eof_retirement,require_scheduled_retirement=require_scheduled_retirement)
    from staged_dispatch import RECEIPT_GATE
    shared_waits = [arm.get("staged_publication", {}).get("receipt_gate") == RECEIPT_GATE
                    for arm in (left, right)]
    if shared_waits[0] != shared_waits[1]:
        raise ValueError("different staged receipt waits in the paired runs")
    if require_prebuffered_publication and not all("buffered_ns" in arm.get("staged_publication",{}) for arm in (left,right)):
        raise ValueError("both prebuffered publications required")
    if require_staged_publication and not all("staged_publication" in arm for arm in (left,right)):
        raise ValueError("both staged publications required")
    if require_writer_retirement and not all("writer_retirement" in arm for arm in (left,right)):
        raise ValueError("both public writer retirements required")
    if require_forwarded_reader and not right.get("addressed_reference",{}).get("reader_after_forward"):
        raise ValueError("missing forwarded cover reader")
    if "addressed_reference" in right:
        if protected_input is None:
            protected_input=FIXTURE_CASES["boundary64"][0].encode()
        if left["public_prompt"].encode()!=protected_input:
            raise ValueError("different genuine inputs across the paired runs")
    if ("dispatcher_tid" in left["prearmed"]) != ("dispatcher_tid" in right["prearmed"]):
        raise ValueError("different public dispatchers")
    if ("cutoff_timer_fd" in left["prearmed"]) != ("cutoff_timer_fd" in right["prearmed"]):
        raise ValueError("different timer enrollment profiles")
    if ("public_clock_send_returns_ns" in left) != ("public_clock_send_returns_ns" in right):
        raise ValueError("different checkpoint clock origins")
    if any((key in left) != (key in right) for key in ("interruption","receipt_forwarding_after_notification_ns")):
        raise ValueError("different public interruption profiles")
    if require_forwarding_clock and "public_clock_send_returns_ns" not in left:
        raise ValueError("expected a common forwarding-clock origin")
    a,b = left["checkpoint"],right["checkpoint"]
    if ((not measured and a["bit"]!=b["bit"]) or a["deadline_ns"]-a["start_ns"]!=b["deadline_ns"]-b["start_ns"]
            or left["approval"]["policy_sha256"]!=right["approval"]["policy_sha256"]
            or left["approval"]["challenge"]==right["approval"]["challenge"]
            or left["enclave_id"]==right["enclave_id"]):
        raise ValueError("public checkpoint profiles or independent launch evidence differ")
    phases = ("first","second","request","response","receipt")
    sizes = [[r["observed_payload_bytes"][p] for p in phases] for r in (left,right)]
    if sizes[0]!=sizes[1]:
        raise ValueError("different post-offer frame widths")
    from observer_tcp_returns import replay as replay_calls
    paths = (actual,cover)
    archives = [json.loads((p/"socket-returns.json").read_bytes()) for p in paths]
    calls = [archive["calls"] for archive in archives]
    traces = [replay_calls(archive,packets(read_frames((p/"public-frames.bin").read_bytes())))
              for p,archive in zip(paths,archives)]
    forwarding = [t["phases"] for t in traces]
    private = {}
    delay=a.get("publication_delay_ns",0)
    if a.get("publication_poll_ns")!=b.get("publication_poll_ns"):
        raise ValueError("different receiver wait schedules")
    if "publication_poll_ns" in a:
        private["publication_poll_ns"] = a["publication_poll_ns"]
    if delay!=b.get("publication_delay_ns",0):
        raise ValueError("different receipt publication gates")
    if "publication_ns" in a and "publication_ns" in b:
        lo,hi = (t-a["observed_ns"] for t in a["publication_ns"])
        low,high = (t-b["observed_ns"] for t in b["publication_ns"])
        if delay:
            private["receipt_relative_installation_ns"] = dict(genuine=[lo,hi],cover=[low,high])
            private["publication_delay_ns"] = delay
            lo,hi,low,high = (max(t,delay) for t in (lo,hi,low,high))
        private["receipt_relative_publication"] = presence_windows(lo,hi,low,high)
    if "publication_signal_ns" in a and "publication_signal_ns" in b:
        genuine = [t-a["observed_ns"] for t in a["publication_signal_ns"]]
        cover_signal = [t-b["observed_ns"] for t in b["publication_signal_ns"]]
        private["receipt_relative_publisher_signal"] = presence_windows(*genuine,*cover_signal)
    if require_immutable_direct_checkpoint:
        private["cover_reference_images"] = right["addressed_reference"]["reference_images"]
    if require_publication_timer:
        private["publication_timer"] = {"genuine": left["publication_timer"], "cover": right["publication_timer"]}
    if a.get("notification_wait") != b.get("notification_wait"):
        raise ValueError("different notification receive profiles")
    if a.get("joined_handoff") != b.get("joined_handoff"):
        raise ValueError("different joined handoff profiles")
    if require_direct_joined_handoff:
        private["direct_joined_handoff"] = {"genuine": left["direct_joined_handoff"], "cover": right["direct_joined_handoff"]}
    if (a.get("sender_exit_wait") != b.get("sender_exit_wait")
            or a.get("sender_exit_receipts") != b.get("sender_exit_receipts")):
        raise ValueError("different sender exit wait profiles")
    if require_sender_exit_trace or require_sender_exit_read_set:
        private["sender_exit_trace"] = {"genuine": left["sender_exit_trace"], "cover": right["sender_exit_trace"]}
    if assume_exclusive_notification_channel:
        private["exclusive_notification_channel"] = {
            "genuine": left["exclusive_notification_channel"],
            "cover": right["exclusive_notification_channel"],
        }
    if disclose_notification_receipt_time or assume_exclusive_notification_channel:
        receipt_views={}
        for role,arm in (("genuine",left),("cover",right)):
            releases=arm["notification_receipt_time_profile"]["additional_releases"]
            view={"additional_releases":releases}
            if releases:
                stamp=releases[0]["observed_ns"]
                staged=arm.get("staged_publication")
                if staged is not None:
                    view["write_call_after_receipt_ns"]=[staged["begin_ns"]-stamp,staged["end_ns"]-stamp]
                if "private_output_reads" in arm:
                    view["payload_read_returns_after_receipt_ns"]=[
                        t-stamp for t in arm["private_output_reads"]["read_return_ns"]]
            receipt_views[role]=view
        if all("payload_read_returns_after_receipt_ns" in view for view in receipt_views.values()):
            from dispatcher_reads import receipt_cursor_windows, receipt_schedule_fit
            read_args = (left["private_output_reads"], receipt_views["genuine"]["additional_releases"][0]["observed_ns"],
                         right["private_output_reads"], receipt_views["cover"]["additional_releases"][0]["observed_ns"])
            receipt_views["returned_byte_count_difference"] = receipt_cursor_windows(*read_args)
            receipt_views["returned_read_widths_and_eof_difference"] = receipt_cursor_windows(*read_args, return_prefix=True)
            receipt_views["read_return_schedule_fit"] = receipt_schedule_fit(*read_args)
        private["notification_receipt_time_profile"]=receipt_views
    if "scheduled_retirement" in left or "scheduled_retirement" in right:
        if not all("scheduled_retirement" in r for r in (left,right)):
            raise ValueError("different public cleanup rule")
        schedules=[r["scheduled_retirement"] for r in (left,right)]
        placements=[json.loads((path/"relay-placement.json").read_bytes())["relay_affinity"] for path in paths]
        genuine=left.get("shadow_reservation") or left["idle_reservation"]
        active=right["addressed_reference"]["standby_worker"]
        if (schedules[0]["offset_ns"]!=schedules[1]["offset_ns"] or placements[0]!=placements[1]
                or genuine["worker_core"]!=active["worker_core"] or genuine["worker_cpu"]!=active["worker_cpu"]):
            raise ValueError("different reserved CPUs or cleanup opportunity")
        if "shadow_reservation" in left:
            # The pre-write and pre-response-read clocks bracket grant acceptance.
            # Actual request return precedes its post-call clock by up to the
            # entire width of the final successful request-send bracket.
            samples=[]
            intervals=[]
            for r,trace in zip((genuine,active),traces):
                _,last=send_indices(trace,"request")
                begin,end=trace["observer_monotonic_brackets_ns"][last]
                lo=r["grant_after_request_ns"]
                hi=r.get("grant_return_after_request_ns",lo+r["relay_read_after_grant_ns"])
                samples.append([lo,hi])
                intervals.append([lo,hi+end-begin])
            (a0,a1),(b0,b1)=intervals
            private["matched_work_grants"]=dict(acceptance_after_post_send_sample_ns=samples,
                acceptance_after_request_ns=intervals,
                count_matches_from_ns=max(a1,b1),count_matches_before_ns=min(a0,b0),
                certain_count_disagreement_intervals_ns=[[x,y] for x,y in ((a1,b0),(b1,a0)) if x<y],
                genuine_minus_cover_acceptance_delay_ns=[a0-b1,a1-b0])
        private["scheduled_cleanup_comparison"]=dict(offset_ns=schedules[0]["offset_ns"],
            syscall_acceptance_after_target_ns=[s["syscall_acceptance_after_target_ns"] for s in schedules],
            real_command_lateness_ns=schedules[0]["command_entry_lateness_ns"],
            cover_command_lateness_ns=schedules[1]["command_entry_lateness_ns"],
            real_exit_observation_minus_acceptance_ns=schedules[0]["exit_observation_minus_public_acceptance_ns"],
            cover_exit_observation_minus_acceptance_ns=schedules[1]["exit_observation_minus_public_acceptance_ns"])
        if "shadow_reservation" in left and all("grant_return_after_request_ns" in r for r in (genuine,active)):
            private["grant_before_wake"]=dict(
                    observed_return_after_request_sample_ns=[r["grant_return_after_request_ns"] for r in (genuine,active)],
                    wake_after_observed_return_ns=[left["request_wake"]["wait_return_after_send_ns"]-genuine["grant_return_after_request_ns"],
                        right["addressed_reference"]["startup_wake_after_request_ns"]-active["grant_return_after_request_ns"]])
        if "public_grant" in genuine or "public_grant" in active:
            if genuine.get("public_grant")!=active.get("public_grant"):
                raise ValueError("different public grant policy or observed outcome")
            private["public_grant"]=genuine["public_grant"]
        if all(r.get("scheduled_decoder_rounds")==262 for r in (genuine,active)):
            private["reserved_decoder_rounds"]=262
        if all(r.get("integer_division") is True for r in (genuine,active)):
            private["integer_division"]=True
    if require_integer_divider and "integer_division" not in private:
        raise ValueError("both reservations must use the integer-divider worker")
    if require_public_grant and "public_grant" not in private:
        raise ValueError("both arms require public grant outcome observations")
    if require_fixed_rounds and "reserved_decoder_rounds" not in private:
        raise ValueError("both reservations must use the fixed-round worker")
    if require_grant_before_wake and "grant_before_wake" not in private:
        raise ValueError("both arms must observe the grant write return before startup wake")
    if require_matched_grants and "matched_work_grants" not in private:
        raise ValueError("both reservations must receive the public request grant")
    if "eof_retirement" in left or "eof_retirement" in right:
        if not all("eof_retirement" in r for r in (left,right)):
            raise ValueError("retirement command present on only one arm")
        brackets=[]
        for result in (left,right):
            write=result["eof_retirement"]
            lo=write["write_after_eof_return_ns"]
            brackets.append([lo,lo+write["write_duration_ns"]])
        real,cover_write=brackets
        private["eof_retirement_comparison"]=dict(
            real_write_after_eof_ns=real,cover_write_after_eof_ns=cover_write,
            cover_minus_real_acceptance_ns=[cover_write[0]-real[1],cover_write[1]-real[0]])
        # The actual EOF return can occur earlier than its observer's final
        # clock sample. Include the complete EOF syscall width in the upper bound.
        widths=[t["observer_monotonic_brackets_ns"][-1][1]-t["observer_monotonic_brackets_ns"][-1][0]
                for t in traces]
        real_hi=real[1]+widths[0]
        cover_hi=cover_write[1]+widths[1]
        private["eof_retirement_comparison"].update(real_accept_after_syscall_eof_ns=[real[0],real_hi],
            cover_accept_after_syscall_eof_ns=[cover_write[0],cover_hi],
            cover_minus_real_syscall_relative_ns=[cover_write[0]-real_hi,cover_hi-real[0]])
    if "genuine_relay_placement" in left:
        placement=left["genuine_relay_placement"]
        standby=right.get("addressed_reference",{}).get("standby_worker",{})
        cover_mask=json.loads((cover/"relay-placement.json").read_bytes())
        if (placement["relay_cpus"]!=cover_mask["relay_affinity"]
                or placement["reserved_core"]!=standby.get("worker_core")
                or "placement_before_public_clock_ns" not in standby):
            raise ValueError("different observed relay CPU masks or reserved cores")
        private["matched_relay_placement"]=placement
        reader=left.get("genuine_retirement_reader")
        if reader and "retirement_wait_before_public_eof_ns" in standby:
            consumed=json.loads((actual/"eof-retirement-consumed.json").read_bytes())
            if consumed["reader_cpu"]!=standby["worker_cpu"]:
                raise ValueError("different retirement reader CPUs")
            private["paired_retirement_wait"]=dict(reader_cpu=consumed["reader_cpu"],
                genuine_wait_seen_before_clock_ns=reader["armed_before_clock_ns"],
                cover_wait_seen_before_eof_anchor_ns=standby["retirement_wait_before_public_eof_ns"])
            if "retirement_armed_before_clock_ns" in standby:
                private["prearmed_retirement_ns_before_clock"]=dict(
                    genuine=reader["armed_before_clock_ns"],cover=standby["retirement_armed_before_clock_ns"])
    if require_prearmed_retirement and "prearmed_retirement_ns_before_clock" not in private:
        raise ValueError("both retirement readers must be armed before their public clocks")
    if require_paired_retirement_wait and "paired_retirement_wait" not in private:
        raise ValueError("both live retirement waits required")
    if require_matching_relay_cpus and "matched_relay_placement" not in private:
        raise ValueError("both pre-admission CPU placement samples required")
    if "addressed_reference" in right:
        response = right["addressed_reference"]
        if ((a["bit"]==b["bit"] and response["decoded_private_answer"]!=left["private_client_output_on_fixture"])
                or response["genuine_prompt_bytes"]!=len(left["public_prompt"].encode())):
            raise ValueError("addressed recipient differs from the real bounded execution")
        if a["bit"] == b["bit"]:
            private["matched_addressed_private_answer"] = response["decoded_private_answer"]
        else:
            private["addressed_private_answers"] = [left["private_client_output_on_fixture"],response["decoded_private_answer"]]
    if "commit_bracket" in left and "committed_before_cutoff_ns" in right.get("addressed_reference",{}) and a["bit"]:
        bracket=left["commit_bracket"]
        lo=bracket["earliest_ns"]-a["start_ns"]
        hi=bracket["latest_ns"]-a["start_ns"]
        cut=b["deadline_ns"]-b["start_ns"]
        ref=cut-right["addressed_reference"]["committed_before_cutoff_ns"]
        # Closed integer cutoff intervals for fixed observed commit times.
        def intervals(pairs):
            return [[x+1,y] for x,y in pairs if x<y]
        possible=intervals(((lo,ref),(ref,hi)))
        certain=intervals(((hi,ref),(ref,lo)))
        private["commit_comparison"]=dict(real_elapsed_bracket_ns=[lo,hi],reference_elapsed_ns=ref,
            reference_minus_real_ns=[ref-hi,ref-lo],maximum_absolute_skew_ns=max(abs(ref-hi),abs(ref-lo)),
            possible_disagreement_cutoffs_ns=possible,certain_disagreement_cutoffs_ns=certain,
            sampled_cutoff_guaranteed_match=not any(x<=cut<=y for x,y in possible))
    if "public_clock_send_returns_ns" in right:
        offsets = [r["prearmed"]["offset_ns"] for r in (left,right)]
        lags = [r["prearmed"]["received_after_target_ns"] for r in (left,right)]
        if "dispatcher_tid" in left["prearmed"]:
            private["dispatcher_waiting_before_cutoff_ns"] = [
                r["prearmed"]["dispatcher_waiting_before_cutoff_ns"] for r in (left,right)]
            if None not in lags:
                # Entry follows timer expiry and precedes receipt of its byte.
                # Each arm's timestamp is relative to its own absolute target.
                private["cover_minus_genuine_send_entry_interval_ns"] = [-lags[0], lags[1]]
        elif "cutoff_timer_fd" in left["prearmed"]:
            private["preparation_margin_lower_bounds_ns"] = dict(
                genuine_snapshot=left["prearmed"].get("minimum_snapshot_margin_ns"),
                cover_validated_reply=right["prearmed"]["cover_transport"].get("minimum_reply_margin_ns"))
        private["notification_timing"] = dict(
            target_after_cutoff_ns=offsets,observed_after_target_ns=lags,
            cover_minus_genuine_target_offset_ns=offsets[1]-offsets[0],
            cover_minus_genuine_post_target_ns=None if None in lags else lags[1]-lags[0])
        private["response_byte_upper_bound_at_cutoff"] = [r["response_byte_upper_bound_at_cutoff"] for r in (left,right)]
        private["public_clock_send_returns_ns"] = [r["public_clock_send_returns_ns"] for r in (left,right)]
    if "private_output_reads" in left and "private_output_reads" in right:
        reads=[r["private_output_reads"] for r in (left,right)]
        targets=[r["prearmed"]["target_ns"] for r in (left,right)]
        times=[[t-target for t in r["read_return_ns"]] for r,target in zip(reads,targets)]
        ends=[r["cumulative_bytes"] for r in reads]
        private["private_stream"]=dict(cumulative_bytes=ends,
            filled_positive_reads=[r["filled_positive_reads"] for r in reads],
            same_byte_chunks=(ends[0]==ends[1] and "matched_addressed_private_answer" in private),
            read_returns_after_target_ns=times)
        private["private_stream"]["publication_upper_after_target_ns"]=[
            r["publication_upper_ns"]-target if "publication_upper_ns" in r else None
            for r,target in zip(reads,targets)]
        private["private_stream"]["byte_publication_upper_after_target_ns"]=[
            [t-target for t in r["byte_publication_upper_ns"]] for r,target in zip(reads,targets)]
        private["private_stream"]["final_writer_close_upper_after_target_ns"]=[
            r["final_writer_close_upper_ns"]-target for r,target in zip(reads,targets)]
        if all("staged_publication" in arm for arm in (left,right)):
            events=[arm["staged_publication"] for arm in (left,right)]
            brackets=[None if e["publication_bracket_ns"] is None else
                      [t-e["target_ns"] for t in e["publication_bracket_ns"]] for e in events]
            stream=private["private_stream"]
            stream["atomic_publication_minus_public_target_ns"]=brackets
            if all("buffered_ns" in e for e in events):
                stream["buffered_minus_public_target_ns"]=[e["buffered_ns"]-e["target_ns"] for e in events]
                stream["write_entry_after_gate_sample_ns"]=[e["begin_ns"]-e["gate_ns"] for e in events]
            stream["write_call_minus_public_target_ns"]=[
                [e["begin_ns"]-e["target_ns"],e["end_ns"]-e["target_ns"]] for e in events]
            if all(b is not None for b in brackets):
                latest_start=max(b[0] for b in brackets)
                earliest_end=min(b[1] for b in brackets)
                stream["certain_publication_difference_ns"]=[earliest_end,latest_start] if earliest_end<latest_start else []
                stream["possible_publication_difference_ns"]=[min(b[0] for b in brackets),max(b[1] for b in brackets)]
        if all("writer_retirement" in arm for arm in (left,right)):
            guards=[arm["writer_retirement"] for arm in (left,right)]
            stream=private["private_stream"]
            stream["writer_close_call_minus_public_target_ns"]=[
                [w["begin_ns"]-w["target_ns"],w["end_ns"]-w["target_ns"]] for w in guards]
            brackets=[
                [max(w["begin_ns"],r.get("last_open_lower_ns") or 0)-w["target_ns"],
                 r["final_writer_close_upper_ns"]-w["target_ns"]]
                for w,r in zip(guards,reads)]
            for i, arm in enumerate((left, right)):
                close = arm.get("staged_publication", {}).get("final_writer_close_bracket_ns")
                if close is not None:
                    brackets[i] = [t - guards[i]["target_ns"] for t in close]
            stream["last_writer_close_minus_public_target_ns"]=brackets
            # For a common stop offset, both closure states can differ only
            # between the earliest lower bound and the latest upper bound.
            # The interval between separated brackets must differ.
            lo=max(pair[0] for pair in brackets)
            hi=min(pair[1] for pair in brackets)
            stream["certain_hangup_difference_ns"]=[hi,lo] if hi<lo else []
            stream["possible_hangup_difference_ns"]=[
                min(pair[0] for pair in brackets),max(pair[1] for pair in brackets)]
            if "buffered_minus_public_target_ns" in stream and "possible_publication_difference_ns" in stream:
                from dispatcher_reads import merge_windows
                # Both channels now use the publication target as time zero.
                # A non-consuming poll can see either flag on a nonempty answer.
                shifts=[guard["target_ns"]-event["target_ns"] for guard,event in zip(guards,events)]
                if shifts[0]!=shifts[1]:
                    raise ValueError("different publication-to-retirement intervals")
                for kind in ("certain","possible"):
                    pub=stream[f"{kind}_publication_difference_ns"]
                    close=stream[f"{kind}_hangup_difference_ns"]
                    intervals=[pub] if pub else []
                    if close:
                        intervals.append([t+shifts[0] for t in close])
                    stream[f"{kind}_unconsumed_poll_windows_after_publication_target_ns"]=merge_windows(intervals)
        if any("select_start_ns" in r for r in reads):
            private["private_stream"]["first_pre_wait_sample_minus_cutoff_ns"]=[
                r["select_start_ns"][0]-c["deadline_ns"] if "select_start_ns" in r else None
                for r,c in zip(reads,(a,b))]
        if right.get("addressed_reference",{}).get("reader_after_forward"):
            offsets=[]
            for read,summary,trace in zip(reads,summaries,traces):
                origin=summary.get("request_trace_origin_ns",summary.get("checkpoint_clock_origin_ns"))
                last=send_indices(trace,"receipt")[1]
                sent=origin+trace["observer_monotonic_brackets_ns"][last][1]
                if "select_start_ns" not in read or read["select_start_ns"][0]<sent:
                    raise ValueError("missing sample after public forwarding")
                offsets.append(read["select_start_ns"][0]-sent)
            private["private_stream"]["first_wait_sample_after_receipt_ns"]=offsets
        if any("certified_ready_at_entry" in r for r in reads):
            private["private_stream"]["certified_ready_at_entry"]=[r.get("certified_ready_at_entry") for r in reads]
        if any("queued_before_wait" in r for r in reads):
            stream=private["private_stream"]
            stream["queued_before_wait"]=[r.get("queued_before_wait") for r in reads]
            for field in ("count_start_ns","select_start_ns","byte_publication_lower_ns"):
                stream[field[:-3]+"_after_target_ns"]=[
                    [None if t is None else t-target for t in r[field]] if field in r else None
                    for r,target in zip(reads,targets)]
        if "matched_addressed_private_answer" in private:
            from dispatcher_reads import publication_lead
            stream=private["private_stream"]
            upper=stream["byte_publication_upper_after_target_ns"]
            floor=right["addressed_reference"].get("addressed_record_received_ns")
            lower=[]
            for r,target in zip(reads,targets):
                ticks=r.get("byte_publication_lower_ns",[None]*len(r["byte_publication_upper_ns"]))
                lower.append([None if t is None else t-target for t in ticks])
            if floor is not None:
                gate=floor-targets[1]
                lower[1]=[gate if x is None else max(gate,x) for x in lower[1]]
            stream["guaranteed_publication_lead_after_target_ns"]={
                "genuine":publication_lead(upper[0],lower[1]),
                "cover":publication_lead(upper[1],lower[0])}
        if any("poll_masks" in r for r in reads):
            private["private_stream"]["poll_masks"]=[r.get("poll_masks") for r in reads]
            private["private_stream"]["hangup_cursor_intervals"]=[r.get("hangup_cursor_interval") for r in reads]
            private["private_stream"]["last_open_lower_after_target_ns"]=[
                None if r.get("last_open_lower_ns") is None else r["last_open_lower_ns"]-target
                for r,target in zip(reads,targets)]
        if ends[0]==ends[1]:
            private["private_stream"]["cover_minus_genuine_read_return_ns"]=[
                b-a for a,b in zip(*times)]
        if private["private_stream"]["same_byte_chunks"]:
            from dispatcher_reads import bracket_windows,stop_windows
            # EOF is a distinct status event and carries no payload.
            windows=stop_windows(times[0][:-1],times[1][:-1])
            brackets=[([t-target for t in r["read_start_ns"][:-1]],end[:-1])
                      for r,target,end in zip(reads,targets,times)]
            certain,possible=bracket_windows(*brackets)
            private["private_stream"].update(guaranteed_return_disagreement_windows_ns=certain,
                possible_return_disagreement_windows_ns=possible,payload_disagreement_windows_after_target_ns=windows,
                total_disagreement_ticks_ns=sum(hi-lo for lo,hi in windows))
            if ("public_clock_send_returns_ns" in left and None not in lags
                    and a["bit"]==b["bit"]):
                from dispatcher_reads import merge_windows
                send_times=[[r["public_clock_send_returns_ns"][phase]+r["checkpoint"]["start_ns"]-target
                             for phase in ("challenge","offer","request","response","receipt")]
                            for r,target in zip((left,right),targets)]
                forwarding_windows=stop_windows(*send_times)
                notification_windows=stop_windows([lags[0]],[lags[1]])
                read_and_eof_windows=stop_windows(*times)
                joint=merge_windows(forwarding_windows+notification_windows+read_and_eof_windows)
                entry=[]
                for r,trace,target in zip((left,right),traces,targets):
                    last=send_indices(trace,"request")[1]
                    begin=trace["observer_monotonic_brackets_ns"][last+1][0]
                    entry.append(begin+r["checkpoint"]["start_ns"]-target)
                entry_windows=stop_windows([entry[0]],[entry[1]])
                joint_with_entry=merge_windows(joint+entry_windows)
                relative=[e-ts[2] for e,ts in zip(entry,send_times)]
                comparison=dict(entry_after_request_ns=relative,
                    cover_minus_genuine_entry_delay_ns=relative[1]-relative[0],
                    entry_after_dispatch_target_ns=entry,
                    joint_including_response_entry_ticks_ns=sum(hi-lo for lo,hi in joint_with_entry))
                ref=right.get("addressed_reference",{})
                if "request_signal_after_send_ns" in ref:
                    signal=ref["request_signal_after_send_ns"]
                    if relative[1]!=ref["request_to_response_read_ns"]:
                        raise ValueError("different request-relative response read")
                    comparison.update(request_signal_after_send_ns=signal,
                        signal_only_floor_ns=max(0,signal-relative[0]))
                    if "decoder_started_after_request_ns" in ref:
                        comparison["synchronous_decoder_floor_ns"]=max(0,ref["decoder_started_after_request_ns"]-relative[0])
                    else:
                        comparison["decoder_started_before_request_ns"]=ref["decoder_started_before_request_ns"]
                    if "startup_wake_after_request_ns" in ref:
                        comparison["protected_worker_wake_after_send_ns"]=ref["startup_wake_after_request_ns"]
                if "request_wake" in left and "startup_wake_after_request_ns" in ref:
                    delays=[left["request_wake"]["wait_return_after_send_ns"],ref["startup_wake_after_request_ns"]]
                    wake=[ts[2]+delay for ts,delay in zip(send_times,delays)]
                    wake_windows=stop_windows([wake[0]],[wake[1]])
                    combined=merge_windows(joint_with_entry+wake_windows)
                    private["paired_request_wake"]=dict(wait_return_after_send_ns=delays,
                        wait_return_after_target_ns=wake,
                        wake_seen_disagreement_windows_ns=wake_windows,
                        positive_without_pre_cutoff_wait=[
                            r["checkpoint"]["bit"]==1 and w>=r["checkpoint"]["deadline_ns"]-target
                            for r,w,target in zip((left,right),wake,targets)],
                        additional_snapshot_ticks_from_wake_ns=sum(hi-lo for lo,hi in combined)
                            -comparison["joint_including_response_entry_ticks_ns"],
                        joint_disagreement_windows_ns=combined,
                        joint_disagreement_ticks_ns=sum(hi-lo for lo,hi in combined))
                private["response_read_entry"]=comparison
                # Once a labelled, unequal completion time is recorded, later
                # matching counts cannot erase it from a retained history.
                labels=[(phase,a,b) for phase,a,b in zip(
                    ("challenge","offer","request","response","receipt"),*send_times)]
                labels.append(("notification",*lags))
                labels.extend((f"private_read_{i}",x,y) for i,(x,y) in enumerate(zip(*times)))
                first=min(((min(x,y),label) for label,x,y in labels if x!=y),default=None)
                private["joint_stopped_observation"]=dict(
                    first_persistent_timestamp_difference=None if first is None else
                        dict(after_target_ns=first[0],event=first[1]),
                    forwarding_phase_windows_ns=forwarding_windows,
                    notification_windows_ns=notification_windows,
                    private_payload_and_eof_windows_ns=read_and_eof_windows,
                    disagreement_windows_after_target_ns=joint,
                    total_disagreement_ticks_ns=sum(hi-lo for lo,hi in joint))
            if ends[0]:
                gate=right["addressed_reference"]["addressed_record_received_ns"]-targets[1]
                first=times[0][0]
                floor=max(0,gate-first)
                private["private_stream"]["addressed_handoff"]=dict(
                    cover_record_received_after_target_ns=gate,
                    cover_first_text_after_record_ns=times[1][0]-gate,
                    unavoidable_disagreement_ticks_ns=floor,
                    observed_ticks_above_floor=sum(hi-lo for lo,hi in windows)-floor)
    if "receipt_forwarding_after_notification_ns" in right:
        private["receipt_forwarding_after_notification_ns"] = [
            r["receipt_forwarding_after_notification_ns"] for r in (left,right)]
        private["receipt_received_before_cutoff_ns"] = [
            r["receipt_received_before_cutoff_ns"] for r in (left,right)]
    if ("commit_bracket" in left and "commit_bracket" in right
            and "prepared_before_cutoff_ns" in right.get("addressed_reference",{})):
        # Readiness on the cover path needs both independent prerequisites.
        # The record preparation time is measured under its publication lock.
        record = b["deadline_ns"] - right["addressed_reference"]["prepared_before_cutoff_ns"]
        lo,hi = (left["commit_bracket"][k]-a["start_ns"] for k in ("earliest_ns","latest_ns"))
        x,y = (max(record,right["commit_bracket"][k])-b["start_ns"] for k in ("earliest_ns","latest_ns"))
        possible = [[i+1,j] for i,j in ((lo,y),(x,hi)) if i<j]
        certain = [[i+1,j] for i,j in ((hi,x),(y,lo)) if i<j]
        private["local_receipt_comparison"] = dict(real_elapsed_bracket_ns=[lo,hi],
            cover_joint_elapsed_bracket_ns=[x,y],cover_minus_real_ns=[x-hi,y-lo],
            possible_disagreement_cutoffs_ns=possible,certain_disagreement_cutoffs_ns=certain,
            sampled_cutoff_guaranteed_match=not any(i<=a["deadline_ns"]-a["start_ns"]<=j for i,j in possible))
        anchors = []
        for trace,summary,event in zip(traces,summaries,(a,b)):
            _,last = send_indices(trace,"request")
            origin = summary.get("forwarding_origin_ns",summary.get("held_receipt_clock_origin_ns"))
            anchors.append(origin+trace["observer_monotonic_brackets_ns"][last][1]-event["start_ns"])
        delta = anchors[1]-anchors[0]
        private["request_forwarding_comparison"] = dict(
            request_send_return_elapsed_ns=anchors,cover_minus_real_request_return_ns=delta,
            real_commit_after_request_return_ns=[lo-anchors[0],hi-anchors[0]],
            cover_joint_commit_after_request_return_ns=[x-anchors[1],y-anchors[1]],
            cover_minus_real_post_request_ns=[x-hi-delta,y-lo-delta])
    if require_paired_request_wake and "paired_request_wake" not in private:
        raise ValueError("both request wake histories required for the stopped comparison")
    return dict(**private, **({"checkpoint_bits":[a["bit"],b["bit"]]} if measured else {"bit":a["bit"]}), cutoff_after_start_ns=a["deadline_ns"]-a["start_ns"],
                real_public_fixture_bytes=len(left["public_prompt"].encode()),
                simulator_cover_bytes=len(right["public_prompt"].encode()),
                post_offer_widths=dict(zip(phases,sizes[0])),
                real_offer_bytes=left["observed_payload_bytes"]["offer"],
                cover_offer_bytes=right["observed_payload_bytes"]["offer"],
                forwarding_calls=[len(rows) for rows in calls],
                equal_forwarding_demands_and_counts=[r[:4] for r in calls[0]]==[r[:4] for r in calls[1]],
                equal_post_offer_forwarding_returns=forwarding[0][2:]==forwarding[1][2:],
                notification_after_cutoff_ns=[None if x["observed_ns"] is None else x["observed_ns"]-x["deadline_ns"] for x in (a,b)])


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ("verifier","actual","cover"):
        cli.add_argument(name,type=Path)
    cli.add_argument("--fixture-case",choices=FIXTURE_CASES,default="boundary64")
    cli.add_argument("--private-prompt",type=Path)
    cli.add_argument("--reference-binary",type=Path)
    cli.add_argument("--cutoff-seconds",type=int)
    cli.add_argument("--require-public-grant",action="store_true")
    cli.add_argument("--require-integer-divider",action="store_true")
    cli.add_argument("--require-fixed-rounds",action="store_true")
    cli.add_argument("--require-grant-before-wake",action="store_true")
    cli.add_argument("--require-matched-grants",action="store_true")
    cli.add_argument("--require-scheduled-retirement",action="store_true")
    cli.add_argument("--require-prearmed-retirement",action="store_true")
    cli.add_argument("--require-paired-retirement-wait",action="store_true")
    cli.add_argument("--require-matching-relay-cpus",action="store_true")
    cli.add_argument("--require-eof-retirement",action="store_true")
    cli.add_argument("--require-paired-request-wake",action="store_true")
    cli.add_argument("--assume-exclusive-notification-channel", action="store_true",
                     help="apply the per-epoch ownership assumption to both receipt-time replays")
    cli.add_argument("--disclose-notification-receipt-time",action="store_true")
    cli.add_argument("--reference-checkpoint", type=Path, help="immutable cover model path or inherited /proc/self/fd/N")
    cli.add_argument("--require-immutable-direct-checkpoint", action="store_true",
                     help="require the cover direct producer to authenticate its retained model descriptor")
    cli.add_argument("--require-kernel-notification-wait", action="store_true",
                     help="require one completed blocking notification recvmsg in each direct handoff")
    cli.add_argument("--require-common-receipt-wait", action="store_true",
                     help="require the shared staged receipt wait on both arms")
    cli.add_argument("--require-receipt-gated-output", action="store_true",
                     help="require the receipt-gated genuine writer and direct-slot staged cover")
    cli.add_argument("--require-direct-joined-handoff", action="store_true",
                     help="require both dispatcher readers to reach exit with no traced send or write")
    cli.add_argument("--require-sender-exit-read-set", action="store_true",
                     help="require both gated readers to use the single-pidfd pselect6 profile")
    cli.add_argument("--require-sender-exit-trace", action="store_true",
                     help="verify and report each dispatcher reader's credentialed sender wait")
    cli.add_argument("--require-publication-timer", action="store_true")
    cli.add_argument("--require-caller-timed-wait",action="store_true")
    cli.add_argument("--require-publication-signal",action="store_true")
    cli.add_argument("--require-publication-gate",action="store_true")
    cli.add_argument("--require-publication-bracket",action="store_true")
    cli.add_argument("--require-prebuffered-publication",action="store_true")
    cli.add_argument("--require-staged-publication",action="store_true")
    cli.add_argument("--require-writer-retirement",action="store_true")
    cli.add_argument("--require-forwarded-reader",action="store_true")
    cli.add_argument("--require-count-before-wait",action="store_true")
    cli.add_argument("--require-private-read-chunks",action="store_true")
    cli.add_argument("--require-forwarding-clock",action="store_true")
    args=cli.parse_args()
    print(json.dumps(compare(**vars(args)),indent=2))
