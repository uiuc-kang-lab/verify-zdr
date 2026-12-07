import json
from pathlib import Path
import select
import tarfile
import tempfile
import unittest

from addressed_reference import check_refusal_work
from test_fixed_recipient_fixture import compare_group


def cover_refusal(group):
    with tarfile.open(group / "cover.tar.gz") as archive:
        def member(name):
            return archive.extractfile(f"cover/{name}").read()

        reference = json.loads(member("session/addressed-reference.json"))
        event = json.loads(member("session/summary.json"))["readiness"]
        local = json.loads(member("session/local-ticket.json"))
        work = reference["refusal_work"]
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            name = f"checkpoint.timer.{work['decoder_pid']}"
            (path / name).write_bytes(member(name))
            check_refusal_work(reference, event, path)
        return dict(readiness=event["bit"], local_ticket=local["local_receipt"],
                    ticket_reply=local["bit"], gate_observed_ns=work["gate_observed_ns"],
                    receipt_observed_ns=event["observed_ns"], decoder_input_hex=work["input_hex"],
                    decoder_exit=work["exit_code"], answer_hex=reference["answer_hex"],
                    slot_published="slot_published_ns" in reference["events"],
                    slot_taken="slot_taken_ns" in reference["events"])


class ConfirmedGateRefusalFixtureTest(unittest.TestCase):
    def test_strict_empty_reads_and_comparison(self):
        parent = Path(__file__).parent
        current = parent / "confirmed-gate-refused-fixture"
        previous = parent / "receipt-visibility-timer-fixture" / "refused"
        result = {"previous": compare_group(previous, b""), "confirmed_gate": compare_group(current, b"")}
        self.assertEqual(result, json.loads((current / "comparison.json").read_bytes()))
        pair = json.loads((current / "pair.json").read_bytes())
        self.assertEqual(pair["refusal"]["readiness"], {"genuine": 0, "cover": 0})
        self.assertEqual(pair["refusal"]["addressed_bytes"], {"genuine": 0, "cover": 0})
        self.assertEqual(pair["closed_source_reads"], {"genuine": [0, 0], "cover": [0, 0]})
        for role, arm in result["confirmed_gate"]["roles"].items():
            self.assertEqual(arm["reported_poll_masks"], [select.POLLHUP])
            self.assertIn(arm["raw_poll_masks"][0], (select.POLLHUP, None))
            self.assertEqual(arm["raw_poll_masks"], pair["recipient_raw_poll_masks"][role])
        gate = cover_refusal(current)
        self.assertEqual(gate, json.loads((current / "cover-gate.json").read_bytes()))
        self.assertEqual(gate["gate_observed_ns"], gate["receipt_observed_ns"])
        self.assertEqual(gate["local_ticket"], gate["ticket_reply"])
        self.assertEqual(gate["decoder_input_hex"], "56334131" + "00" * 12)
        self.assertEqual((gate["readiness"], gate["ticket_reply"], gate["decoder_exit"], gate["answer_hex"]),
                         (0, 0, 65, ""))
        self.assertFalse(gate["slot_published"] or gate["slot_taken"])
