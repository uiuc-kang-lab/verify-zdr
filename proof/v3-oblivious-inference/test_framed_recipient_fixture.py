import hashlib
import json
from pathlib import Path
import tarfile
import tempfile
import unittest

from canonical_candidate_profile import (
    candidate, DIRECT_FRAME_RECIPIENT, FRAMED_RECIPIENT, JOINED_FRAMED_RECIPIENT,
    JOINED_FRAMED_PROFILES, POSTFORK_PROFILES, POSTFORK_RECIPIENT,
)
from genuine_frame_decoder import check_trace


class FramedRecipientTest(unittest.TestCase):
    def test_signed_refused_pair(self):
        self.check_pair("refused", 0, "")

    def test_signed_admitted_pair(self):
        self.check_pair("admitted", 1, "2 +")

    def test_postfork_signed_refused_pair(self):
        self.check_pair("postfork-refused", 0, "", profile=POSTFORK_RECIPIENT)

    def test_postfork_signed_admitted_pair(self):
        self.check_pair("postfork-admitted", 1, "2 +", profile=POSTFORK_RECIPIENT)

    def test_direct_signed_refused_pair(self):
        self.check_pair("direct-refused", 0, "", profile=DIRECT_FRAME_RECIPIENT)

    def test_direct_signed_admitted_pair(self):
        self.check_pair("direct-admitted", 1, "2 +", profile=DIRECT_FRAME_RECIPIENT)

    def test_joined_signed_admitted_pair(self):
        self.check_pair("joined-admitted", 1, "2 +", profile=JOINED_FRAMED_RECIPIENT)

    def test_joined_signed_refused_pair(self):
        self.check_pair("joined-refused", 0, "", profile=JOINED_FRAMED_RECIPIENT)

    def check_pair(self, case, bit, answer, *, profile=FRAMED_RECIPIENT):
        fixture = Path(__file__).with_name("framed-recipient-fixture")/case
        pair = json.loads((fixture/"pair.json").read_bytes())
        provenance = json.loads((fixture/"provenance.json").read_bytes())
        for name in ("private.record","genuine.tar.gz","cover.tar.gz"):
            self.assertEqual(hashlib.sha256((fixture/name).read_bytes()).hexdigest(),provenance["sha256"][name])
        self.assertEqual((fixture/"private.record").read_bytes(),
                         (fixture.parents[1]/"native-gate-fixture"/("admitted" if bit else "refused")/"private.record").read_bytes())
        pins = candidate(profile)
        self.assertEqual((pair["profile"], pair["client_sha256"]), (pins.name, pins.client))
        self.assertTrue(pair["same_observed_outcome"])
        for role in ("genuine", "cover"):
            with tarfile.open(fixture/f"{role}.tar.gz") as archive:
                def read(name):
                    return archive.extractfile(f"{role}/{name}").read()
                run = json.loads(read("result.json"))
                self.assertTrue(run["passed"])
                self.assertEqual(run["running"][0]["Flags"], "NONE")
                self.assertEqual(run["remaining_enclaves"], [])
                enc = lambda value: (value.split("-enc")[0], int(value.split("-enc")[1],16))
                self.assertEqual(enc(run["launch"]["EnclaveID"]), enc(pair["signed_modules"][role]))
                summary = json.loads(read("session/summary.json"))
                self.assertEqual(summary["readiness"]["bit"], bit)
                self.assertEqual(summary["client_sha256"], pins.client)
                self.assertEqual(summary["answer"], answer if role == "genuine" else "")
                self.assertEqual(summary["client_exit"], int(role == "cover" and not bit and profile == FRAMED_RECIPIENT))
                if role == "cover":
                    self.assertEqual(json.loads(read("session/addressed-reference.json"))["answer"], answer)
                if profile in JOINED_FRAMED_PROFILES:
                    pid = summary["checkpoint_client_pid"]
                    rows = read(f"checkpoint.timer.{pid}").decode().splitlines()
                    self.assertRegex(rows[-1], r"^exit_group\(0\)\s+= \?$")
                    self.assertFalse(any(row.startswith(("write(0x2,", "writev(0x2,")) for row in rows))
                    if role == "genuine":
                        stage = summary["staged_publication"]
                        self.assertLessEqual(stage["receipt_checked_ns"], stage["sender_confirmed_ns"])
                        self.assertLessEqual(stage["sender_confirmed_ns"], stage["begin_ns"])
                if profile in POSTFORK_PROFILES:
                    self.check_postfork(read, role, summary, pair)
                if role == "genuine":
                    parent_pid = json.loads(read("session/notification-reader.json"))["pid"]
                    parent = read(f"checkpoint.timer.{parent_pid}").decode().splitlines()
                    sender = summary["checkpoint_client_pid"]
                    decoder = summary["genuine_frame_decoder"]
                    with tempfile.TemporaryDirectory() as temp:
                        path = Path(temp)
                        for pid in (sender, decoder["pid"]):
                            name = f"checkpoint.timer.{pid}"
                            (path/name).write_bytes(read(name))
                        checked = check_trace(path,parent,sender,decoder,len(answer.encode()),bit,
                                              direct=profile == DIRECT_FRAME_RECIPIENT)
                        self.assertEqual(checked,pair["genuine_frame_decoder"])
                        if profile == DIRECT_FRAME_RECIPIENT:
                            self.assertEqual(checked["direct_write"], dict(
                                short_writes=0, interrupted=0, loop_instructions=7))
                        src = path/f"checkpoint.timer.{sender}"
                        original = src.read_text()
                        for invalid in (original.replace(", 0x11) ", ", 0x10) "),
                                        original.replace("exit_group(0)", "exit_group(1)")):
                            src.write_text(invalid)
                            with self.assertRaises(ValueError):
                                check_trace(path,parent,sender,decoder,len(answer.encode()),bit,
                                              direct=profile == DIRECT_FRAME_RECIPIENT)
        self.assertEqual(pair["sidecar_writer_cost"],pair["genuine_frame_decoder"]["decoder_cost"])
        self.assertTrue(pair["prelaunched_sidecar"])

    def check_postfork(self, read, role, summary, pair):
        from check_public_deadlines import check_details
        from pipe_probe_windows import observed_close, writer_close_lag
        from dispatcher_reads import check as check_reads

        source = summary if role == "genuine" else json.loads(read("session/addressed-reference.json"))
        stage = summary["staged_publication"]
        guard = summary["writer_retirement"]
        receipt = summary["readiness"]
        reads = check_reads(source["private_output_reads"], source["answer"].encode(),
                            receipt["start_ns"], receipt["observed_ns"])
        supervisor = json.loads(read("session/notification-reader.json"))["pid"]
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            if role == "cover":
                from addressed_reference import read_addressed_report
                report = path/"addressed-reference.json"
                report.write_bytes(read("session/addressed-reference.json"))
                decoder = read_addressed_report(report, receipt)["reported_sidecar_pid"]
            else:
                decoder = summary["genuine_frame_decoder"]["pid"]
            for tid in (supervisor, stage["closed_source_tid"], stage["retirement_tid"]):
                name = f"checkpoint.timer.{tid}"
                (path/name).write_bytes(read(name))
            checked = check_details(path, supervisor, stage, guard, reads["cumulative_bytes"],
                poll_masks=reads["poll_masks"], prelaunched_decoder_pid=decoder,
                prelaunched_sender_pid=summary["checkpoint_client_pid"])
        self.assertTrue(checked["public_pipe_after_sender_fork"])
        self.assertTrue(pair["public_pipe_after_sender_fork"])
        close = observed_close(stage, guard, reads, checked["recipient_raw_poll_masks"])
        self.assertEqual(writer_close_lag(stage, guard, close), pair["writer_close_lag"][role])
