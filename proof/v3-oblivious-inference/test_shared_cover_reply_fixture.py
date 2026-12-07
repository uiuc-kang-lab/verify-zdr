import json
from pathlib import Path
import re
import tarfile
import tempfile
import unittest

from canonical_candidate_replay import owner_receives


class SharedCoverReplyFixtureTest(unittest.TestCase):
    def test_two_socket_replies_use_one_address_on_either_ticket(self):
        fixtures = Path(__file__).parent / "shared-cover-reply-fixture"
        for case, bit in (("admitted", 1), ("refused", 0)):
            group = fixtures / case
            with self.subTest(case=case), tarfile.open(group / "cover.tar.gz") as archive:
                def member(name):
                    return archive.extractfile(f"cover/{name}").read()

                owner = json.loads(member("session/candidate-owner.json"))
                reader = json.loads(member("session/notification-reader.json"))
                actual = json.loads((group / "owner-replies.json").read_bytes())
                signed = json.loads((group / "cover.json").read_bytes())
                ticket = json.loads(member("session/local-ticket.json"))
                self.assertTrue(signed["shared_owner_reply_buffer"])
                self.assertEqual(owner["reply_buffer"], "shared-byte-v1")
                self.assertEqual((ticket["local_receipt"], ticket["bit"], signed["readiness"]), (bit, bit, bit))
                self.assertEqual(actual["prompt_reply_address"], actual["ticket_reply_address"])
                with tempfile.TemporaryDirectory() as temp:
                    capture = Path(temp)
                    for tid in (reader["pid"], owner["owner_tid"]):
                        name = f"checkpoint.timer.{tid}"
                        (capture / name).write_bytes(member(name))
                    owner_receives(capture, owner, reader, bit)
                    trace = capture / f"checkpoint.timer.{owner['owner_tid']}"
                    original = trace.read_text()
                    prefix = f"sendto({owner['port_fd']:#x}, {actual['prompt_reply_address']},"
                    for occurrence in (0, 1):
                        with self.subTest(reply=occurrence):
                            positions = [m.start() for m in re.finditer(re.escape(prefix), original)]
                            self.assertEqual(len(positions), 2)
                            position = positions[occurrence]
                            changed = prefix.replace(actual["prompt_reply_address"], "0x1")
                            trace.write_text(original[:position] + changed + original[position+len(prefix):])
                            with self.assertRaisesRegex(ValueError, "different owner reply buffer"):
                                owner_receives(capture, owner, reader, bit)
