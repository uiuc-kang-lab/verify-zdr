import json
from pathlib import Path
import select
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

from canonical_candidate_profile import ALLOCATION_FREE_WITHHELD_RECIPIENT, candidate
from check_public_deadlines import check_details, check_receipt_timer
from dispatcher_reads import check as check_reads, constant_shift_fit, paired_pipe_delays, pipe_return_delays, receipt_schedule_fit
from staged_dispatch import check as check_stage, check_closed_source_trace
from writer_retirement import check as check_retirement


class AllocationFreeFixtureTest(unittest.TestCase):
    def test_four_independent_checkpoints_on_one_client(self):
        self.check_campaign("allocation-free-withheld-fixture", receipt_timer=False)

    def test_four_receipt_timer_checkpoints_on_one_client(self):
        self.check_campaign("receipt-visibility-timer-fixture", receipt_timer=True)

    def test_first_fixed_buffer_poll_relative_to_public_target(self):
        from test_fixed_recipient_fixture import archive_delays
        group = Path(__file__).parent / "fixed-buffer-recipient-fixture"
        arms = [archive_delays(group,role)[1] for role in ("genuine","cover")]
        first, second, eof = paired_pipe_delays(*arms)["genuine_minus_cover_probe_spans_ns"]
        self.assertEqual(first["poll_envelope_ns"],768743946)
        self.assertEqual(first["entry_to_publication_target_ns"],769255685)
        self.assertEqual(first["publication_target_to_poll_sample_ns"],-511739)
        self.assertEqual(first["ready_ns"],[-126008,-36824])
        self.assertEqual(second["unavailable_ns"],[0,0])
        self.assertEqual(eof["unavailable_ns"],[433369,585748])
        self.assertEqual(eof["ready_ns"],[-169586,-17207])
        self.assertEqual(eof["read_envelope_ns"],-6577)

    def test_fixed_buffer_offer_header_wait(self):
        from canonical_candidate_replay import packets, read_frames
        from commit_observer import send_indices
        release = Path(__file__).resolve().parents[2] / "tee/release"
        with patch.object(sys,"path",[str(release),*sys.path]):
            from observer_tcp_returns import replay
        group = Path(__file__).parent / "fixed-buffer-recipient-fixture"
        durations = []
        for role in ("genuine","cover"):
            with tarfile.open(group / f"{role}.tar.gz") as archive:
                def member(name):
                    return archive.extractfile(f"{role}/session/{name}").read()
                trace = replay(json.loads(member("socket-returns.json")),packets(read_frames(member("public-frames.bin"))))
            header = send_indices(trace,"challenge")[1]+1
            self.assertEqual(trace["phases"][1]["phase"],"offer")
            self.assertEqual(trace["phases"][1]["header_recv_returns"],[4])
            begin,end = trace["observer_monotonic_brackets_ns"][header]
            durations.append(end-begin)
        self.assertEqual(durations[0]-durations[1],-753134056)

    def test_request_release_against_authenticated_frame_samples(self):
        from canonical_candidate_replay import packets, read_frames, request_release_timing
        from replay_wake_order import stamp
        release = Path(__file__).resolve().parents[2] / "tee/release"
        with patch.object(sys,"path",[str(release),*sys.path]):
            from observer_tcp_returns import replay
        group = Path(__file__).parent / "receipt-visibility-timer-fixture/admitted"
        for role,expected in (("genuine",434822303),("cover",3926734)):
            with tarfile.open(group / f"{role}.tar.gz") as archive:
                def member(name):
                    return archive.extractfile(f"{role}/session/{name}").read()
                target = stamp(member("prearmed.trace").decode().splitlines()[0])
                origin = json.loads(member("summary.json"))["checkpoint_clock_origin_ns"]
                trace = replay(json.loads(member("socket-returns.json")),packets(read_frames(member("public-frames.bin"))))
            times = request_release_timing(trace,origin,target)
            self.assertEqual(times["target_to_request_send_sample_ns"],expected)
            header = times["target_to_first_header_sample_ns"]
            samples = {"entry":target-12,"return":target+14}
            observed = request_release_timing(trace,origin,target,timer_seen=target+20,samples=samples)
            self.assertEqual(observed["preparation_overrun_ns"],[0,0])
            self.assertEqual(observed["eligible_to_sleep_return_ns"],[0,14])
            self.assertEqual(observed["sleep_return_to_header_sample_ns"],[header-14,header])
            bounded = request_release_timing(trace,origin,target,timer_seen=target+20,owner_before_send=target+9)
            self.assertEqual(bounded["preparation_overrun_ns"],[9,20])
            self.assertEqual(bounded["eligible_to_sleep_return_ns"],[0,11])
            self.assertEqual(bounded["sleep_return_to_header_sample_ns"],[header-20,header-9])
            with self.assertRaisesRegex(ValueError,"owner decision conflicts"):
                request_release_timing(trace,origin,target,timer_seen=target+20,samples=samples,
                                       owner_before_send=target+9)
            # Sender availability can precede the clock sample after its send.
            owner = request_release_timing(trace,origin,target,timer_seen=target+20,
                                          owner_reply=(target-100,target+50),owner_before_send=target+9)
            self.assertEqual(owner["owner_reply"]["availability_overrun_ns"], [9,20])
            self.assertEqual(owner["owner_reply"]["remaining_preparation_overrun_ns"], [0,11])
            with self.assertRaisesRegex(ValueError,"post-authentication clock"):
                request_release_timing(trace,origin,target,timer_seen=target+20,
                                       owner_reply=(target+5,target+4))
            window = request_release_timing(trace,origin,target,timer_seen=target+20,
                    owner_reply=(target-1000,target+15),owner_before_send=target+5,
                    decision_read={"entry":target-12,"return":target+10})["owner_reply"]
            self.assertEqual(window["decision_unavailable_after_read_entry_ns"],[17,1_000_000_010])
            self.assertEqual(window["ready_to_read_completion_ns"],[0,5])
            with self.assertRaisesRegex(ValueError,"owner send conflicts"):
                request_release_timing(trace,origin,target,timer_seen=target+20,
                    owner_reply=(target-1000,target+15),owner_before_send=target+5,
                    decision_read={"entry":target-12,"return":target+4})
            historical = request_release_timing(trace,origin,target,timer_seen=target+20)
            self.assertEqual(historical["preparation_overrun_ns"],[0,20])
            self.assertNotIn("release_trace_samples_relative_to_target_ns",historical)
            for skew in (-1_000_000_000,1_000_000_000):
                with self.assertRaisesRegex(ValueError,"release conflicts"):
                    request_release_timing(trace,origin,target+skew)

    def test_archived_owner_replies_precede_request_deadline(self):
        from canonical_candidate_replay import packets, read_frames, request_release_timing
        from replay_wake_order import stamp
        release = Path(__file__).resolve().parents[2] / "tee/release"
        with patch.object(sys,"path",[str(release),*sys.path]):
            from observer_tcp_returns import replay
        for group, lead in (("receipt-visibility-timer-fixture/admitted",142182946),
                            ("fixed-buffer-recipient-fixture",139760772),
                            ("fixed-encoder-response-fixture/admitted",139961876),
                            ("fixed-encoder-response-fixture/refused",141109602)):
            with self.subTest(group=group), tarfile.open(Path(__file__).parent/group/"cover.tar.gz") as archive:
                def member(name):
                    return archive.extractfile(f"cover/session/{name}").read()
                target = stamp(member("prearmed.trace").decode().splitlines()[0])
                origin = json.loads(member("summary.json"))["checkpoint_clock_origin_ns"]
                trace = replay(json.loads(member("socket-returns.json")),packets(read_frames(member("public-frames.bin"))))
                row = json.loads(member("candidate-owner.json"))
                checked = request_release_timing(trace,origin,target,
                    timer_seen=json.loads(member("timer-entry.json"))["seen_ns"],
                    owner_reply=(row["prompt_query_ns"],row["prompt_decision_ns"]))
                self.assertEqual(checked["owner_reply"]["send_return_sample_relative_to_target_ns"], -lead)
                self.assertEqual(checked["owner_reply"]["availability_overrun_ns"], [0,0])
                self.assertEqual(checked["owner_reply"]["remaining_preparation_overrun_ns"],checked["preparation_overrun_ns"])

    def check_campaign(self, name, *, receipt_timer):
        fixture = Path(__file__).parent / name
        modules = []
        brackets = []
        for case, bit, answer in (("admitted", 1, b"2 +"), ("refused", 0, b"")):
            group = fixture / case
            pair = json.loads((group / "pair.json").read_bytes())
            self.assertEqual(pair["client_sha256"], candidate(ALLOCATION_FREE_WITHHELD_RECIPIENT).client)
            self.assertTrue(pair["prearmed_output_deadlines"] and pair["duplicated_pipe_guard"])
            self.assertEqual(pair.get("receipt_visibility_timer", False), receipt_timer)
            modules.extend(pair["signed_modules"].values())
            delays, observations = {}, {}
            for role in ("genuine", "cover"):
                with self.subTest(case=case, role=role), tarfile.open(group / f"{role}.tar.gz") as archive:
                    def member(name):
                        return archive.extractfile(f"{role}/{name}").read()

                    summary = json.loads(member("session/summary.json"))
                    checkpoint = summary["readiness"]
                    self.assertEqual(checkpoint["bit"], bit)
                    receiver = summary if role == "genuine" else json.loads(member("session/addressed-reference.json"))
                    self.assertEqual(receiver["answer"].encode(), answer)
                    recipient = check_reads(receiver["private_output_reads"], answer,
                                            checkpoint["start_ns"], checkpoint["observed_ns"])
                    observations[role] = (recipient, checkpoint["observed_ns"])
                    reader = json.loads(member("session/notification-reader.json"))
                    supervisor = reader["pid"]
                    stage = summary["staged_publication"]
                    retirement = check_retirement(summary["writer_retirement"], checkpoint["deadline_ns"], recipient)
                    checked = check_stage(stage, checkpoint["deadline_ns"], recipient,
                                          retirement=retirement, checkpoint=checkpoint)
                    delays[role] = pipe_return_delays(recipient, checked)
                    with tempfile.TemporaryDirectory() as tmp:
                        path = Path(tmp)
                        for tid in {supervisor, reader["tid"], stage["closed_source_tid"], stage["retirement_tid"]}:
                            name = f"checkpoint.timer.{tid}"
                            (path / name).write_bytes(member(name))
                        check_closed_source_trace(path, supervisor, stage)
                        verified = check_details(path,supervisor,stage,summary["writer_retirement"],
                                                 recipient["cumulative_bytes"],poll_masks=recipient["poll_masks"])
                        self.assertTrue(verified["duplicated_pipe_guard"])
                        self.assertEqual(verified["recipient_raw_poll_masks"],
                                         [None,select.POLLIN,select.POLLHUP] if bit else [None])
                        if receipt_timer:
                            delay = checkpoint["publication_delay_ns"]
                            check_receipt_timer(path, reader, stage, delay)
                            with self.assertRaises(ValueError):
                                check_receipt_timer(path, reader, stage, delay + 1)
            fit = receipt_schedule_fit(*observations["genuine"], *observations["cover"])
            self.assertEqual(fit, pair["receipt_relative_reads"]["schedule_fit"])
            brackets.extend(fit["genuine_minus_cover_brackets_ns"])
            bounds = paired_pipe_delays(delays["genuine"], delays["cover"])
            if receipt_timer:
                first = bounds["genuine_minus_cover_probe_spans_ns"][0]
                self.assertEqual(first["entry_to_publication_target_ns"],-423516385 if bit else 3702664)
                self.assertEqual(first["publication_target_to_poll_sample_ns"],
                                 first["poll_envelope_ns"]-first["entry_to_publication_target_ns"])
                eof = bounds["genuine_minus_cover_probe_spans_ns"][-1]
                self.assertEqual(eof["unavailable_ns"],[-1184011,-156876] if bit else [3112797,4283609])
                self.assertEqual(eof["read_envelope_ns"],-7331 if bit else 592314)
                self.assertEqual(eof["ready_ns"],bounds["genuine_minus_cover_close_to_eof_poll_sample_ns"])
                if bit:
                    second = bounds["genuine_minus_cover_probe_spans_ns"][1]
                    self.assertEqual(second["unavailable_ns"],[0,0])
                    self.assertEqual(second["ready_ns"],[13016,13016])
                self.assertEqual(bounds["genuine_minus_cover_return_delay_ns"][-1],
                                 [256401,1426959] if bit else [119001,1994047])
                self.assertEqual(bounds["genuine_minus_cover_close_to_eof_poll_sample_ns"],
                                 [331778,1358913] if bit else [174961,1345773])
        self.assertEqual(constant_shift_fit(brackets)["minimum_max_error_with_shift_ns"],
                         34085 if receipt_timer else 819678)
        self.assertEqual(len(set(modules)), 4)
