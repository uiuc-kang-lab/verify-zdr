import json
import os
from pathlib import Path
import tempfile
import unittest

from guest_exchange_floor import native

IDENTITY=Path(__file__).with_name("recipient-pair-v2-fixture")/"guest-image.json"


class GuestExchangeFloor(unittest.TestCase):
    def test_reject_different_executable(self):
        with tempfile.TemporaryDirectory() as tmp:
            image=Path(tmp)/"origin"
            image.write_bytes(b"not the service-bound executable")
            with self.assertRaisesRegex(ValueError,"different enrolled"):
                native(image,IDENTITY)

    @unittest.skipUnless(os.getenv("V3_ACK_ORIGIN"),"set V3_ACK_ORIGIN and use the native-proof environment")
    def test_enrolled_callback_and_wipe(self):
        origin=Path(os.environ["V3_ACK_ORIGIN"])
        self.assertEqual(native(origin,IDENTITY),dict(admitted=34999,refused=35002))
        with tempfile.TemporaryDirectory() as tmp:
            wrong=json.loads(IDENTITY.read_text())
            wrong["components"][wrong["entry"]]["sha256"]="0"*64
            path=Path(tmp)/"identity.json"
            path.write_text(json.dumps(wrong))
            with self.assertRaisesRegex(ValueError,"different enrolled"):
                native(origin,path)
