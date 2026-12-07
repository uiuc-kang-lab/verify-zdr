import hashlib
import json
import os
from pathlib import Path
import re
import tarfile
import tempfile
import unittest

from addressed_reference import SidecarCompletion, sidecar_report
from check_admitted_sidecar_trace import check


class AdmittedSidecarTraceTest(unittest.TestCase):
    def test_balanced_fixed_file_handoff(self):
        from addressed_reference import BALANCED_GATE, GATED_EXIT
        from canonical_candidate_profile import BALANCED_FRAME_RECIPIENT
        from sidecar_writer_cost import check as check_cost

        fixture = Path(__file__).parent/"framed-recipient-fixture/balanced-admitted-cover"
        provenance = json.loads((fixture/"provenance.json").read_bytes())
        for name, digest in provenance["sha256"].items():
            self.assertEqual(hashlib.sha256((fixture/name).read_bytes()).hexdigest(), digest)
        with tempfile.TemporaryDirectory() as tmp, tarfile.open(fixture/"cover.tar.gz") as archive:
            root = Path(tmp)
            for member in archive:
                path = Path(member.name)
                self.assertTrue(path.parts and path.parts[0] == "cover" and ".." not in path.parts)
                if member.isdir():
                    continue
                self.assertTrue(member.isfile())
                target = root/path
                target.parent.mkdir(parents=True,exist_ok=True)
                target.write_bytes(archive.extractfile(member).read())
            capture = root/"cover"
            session = capture/"session"
            handoff = check(capture)
            self.assertEqual(handoff, json.loads((fixture/"handoff.json").read_bytes()))
            self.assertEqual(handoff["decoder_sha256"], BALANCED_GATE)
            expected = json.loads((fixture/"replay.json").read_bytes())
            self.assertEqual(expected["profile"], BALANCED_FRAME_RECIPIENT)
            rows = (capture/f"checkpoint.timer.{handoff['decoder_pid']}").read_text().splitlines()
            cost = check_cost(rows, 3, 0, gated=True, balanced=True)
            self.assertEqual(expected["sidecar_writer_cost"], cost)
            self.assertEqual(cost["gate_entry_through_exit"], 46_107_135)
            verifier = os.environ.get("V3_OFFER_VERIFIER")
            if verifier:
                from check_client_observation import check as check_client
                observed = check_client(session,Path(verifier),BALANCED_FRAME_RECIPIENT,"cover",trace_dir=capture)
                self.assertEqual(observed,json.loads((fixture/"client.json").read_bytes()))
                self.assertEqual(observed["gate_entry_through_exit"], cost["gate_entry_through_exit"])
                self.assertEqual(observed["enrolled_gate_sha256"], BALANCED_GATE)
            path = session/"addressed-reference.json"
            record = json.loads(path.read_bytes())
            record["addressed_exit_sha256"] = GATED_EXIT
            path.write_text(json.dumps(record))
            with self.assertRaisesRegex(ValueError,"different enrolled decoder"):
                check(capture)

    def test_sealed_fixed_file_handoff_and_trace_mutations(self):
        fixture = Path(__file__).parent / "uniform-decode-fixed-file-fixture/admitted-cover"
        expected = json.loads((fixture / "sidecar.json").read_bytes())
        with tarfile.open(fixture / "cover.tar.gz") as archive, tempfile.TemporaryDirectory() as tmp:
            capture = Path(tmp)
            (capture / "session").mkdir()
            for member in archive:
                match = re.fullmatch(r"cover/(checkpoint\.timer\.\d+|session/[a-z-]+\.json)",member.name)
                if member.isfile() and match:
                    (capture / match[1]).write_bytes(archive.extractfile(member).read())
            self.assertEqual(check(capture), expected)
            proc = capture / f"checkpoint.timer.{expected['decoder_pid']}"
            select = capture / f"checkpoint.timer.{expected['consumer_tid']}"
            for path, old, new in (
                    (proc, "= 0x10\n", "= 0xf\n"),
                    (proc, "write(0x1,", "write(0x2,"),
                    (proc, "= 0x3\n", "= 0x2\n"),
                    (proc, "exit_group(0)", "exit_group(65)"),
                    (select, ", 0x10)", ", 0xf)")):
                with self.subTest(change=new):
                    original = path.read_text()
                    self.assertIn(old, original)
                    path.write_text(original.replace(old, new, 1))
                    try:
                        with self.assertRaises(ValueError):
                            check(capture)
                    finally:
                        path.write_text(original)
            path = capture / "session/addressed-reference.json"
            record = json.loads(path.read_bytes())
            # Exercise the common report reader with the archived kernel trace.
            # This capture predates the begin stamp, so use a synthetic in-order
            # stamp only for the format conversion.
            report = json.loads((capture/"session/summary.json").read_bytes())
            events = record["events"].copy()
            stamps = [events.pop(name) for name in ("client_success_seen_ns","slot_published_ns","slot_taken_ns")]
            end = events.pop("decoded_ns")
            completion = SidecarCompletion(True, bytes.fromhex(record["record_hex"]), expected["decoder_pid"], 0,
                                           report["readiness"]["observed_ns"], stamps[-1], end, stamps[-1])
            common = dict(record, events=events, sidecar_slot_ns=stamps, sidecar_report_hex=sidecar_report(completion))
            path.write_text(json.dumps(common))
            self.assertEqual(check(capture),expected)
            common["sidecar_report_hex"] = sidecar_report(completion._replace(status=65))
            path.write_text(json.dumps(common))
            with self.assertRaisesRegex(ValueError,"traced decoder exit"):
                check(capture)
            record["events"]["slot_taken_ns"] = record["events"]["slot_published_ns"] - 1
            path.write_text(json.dumps(record))
            with self.assertRaises(ValueError):
                check(capture)
