import hashlib
import json
from pathlib import Path
import select
import tarfile
import tempfile
import unittest

from check_public_deadlines import check_details
from dispatcher_reads import check as check_reads, paired_pipe_delays, pipe_return_delays
from staged_dispatch import check as check_stage
from writer_retirement import check as check_retirement


def archive_delays(group, role, *, expected_answer=b"2 +", raw_masks=None):
    archive_path = group / f"{role}.tar.gz"
    provenance = json.loads((group / f"{role}-supervisor.json").read_bytes())
    if hashlib.sha256(archive_path.read_bytes()).hexdigest() != provenance["archive_sha256"]:
        raise ValueError("capture archive does not match its provenance")
    with tarfile.open(archive_path) as archive:
        def member(name):
            return archive.extractfile(f"{role}/{name}").read()

        summary = json.loads(member("session/summary.json"))
        receiver = summary if role == "genuine" else json.loads(member("session/addressed-reference.json"))
        event = summary["readiness"]
        if event["bit"] != int(bool(expected_answer)) or receiver["answer"].encode() != expected_answer:
            raise ValueError("different receipt or addressed output")
        reads = check_reads(receiver["private_output_reads"], expected_answer, event["start_ns"], event["observed_ns"])
        guard = check_retirement(summary["writer_retirement"], event["deadline_ns"], reads)
        stage = check_stage(summary["staged_publication"], event["deadline_ns"], reads,
                            retirement=guard, checkpoint=event)
        supervisor = json.loads(member("session/notification-reader.json"))["pid"]
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            for tid in (supervisor, stage["closed_source_tid"], stage["retirement_tid"]):
                name = f"checkpoint.timer.{tid}"
                (path / name).write_bytes(member(name))
            checked = check_details(path, supervisor, stage, guard, reads["cumulative_bytes"],
                                    poll_masks=reads["poll_masks"] if raw_masks is None else raw_masks)
    if not checked["duplicated_pipe_guard"]:
        raise ValueError("missing pipe guard")
    delays = pipe_return_delays(reads, stage)
    result = dict(raw_poll_masks=checked["recipient_raw_poll_masks"], reported_poll_masks=reads["poll_masks"],
                  close_to_eof_return_ns=delays["delays_ns"][-1],
                  close_to_eof_poll_sample_ns=delays["close_to_eof_poll_sample_ns"])
    return result, delays


def compare_group(group, expected_answer=b"2 +"):
    results, delays = {}, {}
    for role in ("genuine", "cover"):
        results[role], delays[role] = archive_delays(group, role, expected_answer=expected_answer)
    pair = paired_pipe_delays(delays["genuine"], delays["cover"])
    return dict(roles=results, genuine_minus_cover_return_ns=pair["genuine_minus_cover_return_delay_ns"][-1],
                genuine_minus_cover_poll_sample_ns=pair["genuine_minus_cover_close_to_eof_poll_sample_ns"])


class FixedRecipientFixtureTest(unittest.TestCase):
    def test_close_and_poll_brackets_from_both_role_archives(self):
        parent = Path(__file__).parent
        current = parent / "fixed-buffer-recipient-fixture"
        previous = parent / "receipt-visibility-timer-fixture" / "admitted"
        derived = {"previous": compare_group(previous), "fixed_buffers": compare_group(current)}
        self.assertEqual(derived, json.loads((current / "comparison.json").read_bytes()))
        pair = json.loads((current / "pair.json").read_bytes())
        for role, result in derived["fixed_buffers"]["roles"].items():
            self.assertEqual(result["reported_poll_masks"], [select.POLLIN, select.POLLIN, select.POLLHUP])
            self.assertEqual(result["raw_poll_masks"], pair["recipient_raw_poll_masks"][role])
            self.assertEqual(result["raw_poll_masks"][1:], [select.POLLIN, select.POLLHUP])
            self.assertIn(result["raw_poll_masks"][0], (None, select.POLLIN))
            for wrong in ([select.POLLIN, select.POLLHUP, select.POLLHUP],
                          [select.POLLIN, select.POLLIN, select.POLLIN]):
                with self.subTest(role=role, masks=wrong), self.assertRaisesRegex(ValueError, "mask differs"):
                    archive_delays(current, role, raw_masks=wrong)
        self.assertEqual(derived["fixed_buffers"]["genuine_minus_cover_return_ns"],
                         pair["pipe_return_delays"]["genuine_minus_cover_return_delay_ns"][-1])
        self.assertEqual(derived["fixed_buffers"]["genuine_minus_cover_poll_sample_ns"],
                         pair["pipe_return_delays"]["genuine_minus_cover_close_to_eof_poll_sample_ns"])
