import json
from pathlib import Path
import unittest

from private_completion_hardware import pins
from caller_ready_control import enrollment

HERE=Path(__file__).resolve().parent


class OuterRequestSetup(unittest.TestCase):
    def test_pinned_sender_instruction_ledgers(self):
        proof=json.loads((HERE/"outer-request-setup.json").read_bytes())
        for kind,pin,total,copies in (("historical",pins()["caller"],8447,[291,291]),
                                     ("cooperative",enrollment()["caller_sha256"],8465,[296,312])):
            row=proof[kind]
            self.assertEqual(row["caller_sha256"],pin)
            self.assertEqual(sum(row["by_routine"].values()),row["priced_instructions"])
            self.assertEqual(row["priced_instructions"],total)
            self.assertEqual(row["snow_encrypt_subtotal"],7977)
            self.assertEqual(row["public_placements"],32)
            self.assertEqual(row["bulk_calls"][-2:],[["memcpy",n] for n in copies])
            self.assertEqual([n for name,n in row["bulk_calls"] if name=="calloc"],[138,154,61466,61450])
