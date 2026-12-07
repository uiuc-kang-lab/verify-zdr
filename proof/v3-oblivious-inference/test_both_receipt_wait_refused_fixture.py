import json
from pathlib import Path
import tarfile
import unittest

from direct_joined_trace import check as check_joined
from replay_session import checkpoint_result
from sender_exit_trace import check as check_sender, project


def sender_result(fixture, role):
    with tarfile.open(fixture / f"{role}.tar.gz") as archive:
        def read(name):
            return archive.extractfile(f"{role}/{name}").read()

        def session(name):
            return json.loads(read(f"session/{name}.json"))

        summary = session("summary")
        reader = session("notification-reader")
        event = checkpoint_result(summary, addressed=role=="cover", dispatcher_clients=(summary["client_sha256"],))
        if (event["bit"], event["sender_exit_receipts"]) != (0, "both"):
            raise ValueError("different receipt or sender wait selection")
        raw = read(f"checkpoint.timer.{reader['tid']}").decode().splitlines()
        raw_wait = project(reader, raw)
        joined = session("direct-joined-trace")
        if raw_wait != joined["sender_wait"]:
            raise ValueError("sender wait projection differs from raw receiver trace")
        result = check_joined(joined,reader,event,require_kernel_notification_wait=True)
        if role=="cover":
            addressed = session("addressed-reference")
            if (addressed["answer"] != "" or addressed["refusal_work"]["exit_code"] != 65
                    or "slot_published_ns" in addressed["events"] or "slot_taken_ns" in addressed["events"]):
                raise ValueError("refused cover slot, answer or decoder exit mismatch")
        return result, raw_wait, reader, event


class BothReceiptWaitRefusedFixtureTest(unittest.TestCase):
    def test_both_zero_receipts_wait_for_authenticated_sender(self):
        fixture = Path(__file__).resolve().parent / "both-receipt-wait-refused-fixture"
        signed = json.loads((fixture / "pair.json").read_bytes())
        self.assertEqual(signed["closed_source_reads"], {"genuine":[0,0], "cover":[0,0]})
        self.assertTrue(signed["same_observed_outcome"])
        for role in ("genuine", "cover"):
            check, projection, reader, event = sender_result(fixture,role)
            self.assertEqual(check["output_attempts"],0)
            waited = check["sender_wait"]["read_set"]
            self.assertTrue(waited["readable"])
            self.assertEqual(waited, signed["sender_exit_read_set"][role])
            rows = projection["rows"]
            wait, = [i for i,row in enumerate(rows) if row.startswith("pselect6(")]
            changed = rows[:wait]+rows[wait+1:]
            with self.subTest(role=role), self.assertRaises(ValueError):
                check_sender({**projection, "rows":changed},reader,event,require_read_set=True)
