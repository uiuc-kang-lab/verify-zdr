"""Check the archived diagnostic quote and reject substituted public evidence."""
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from guest_counter_probe import REPORT_BYTES, verify

FIXTURE = Path(__file__).resolve().with_name("guest-counter-fixture")


@unittest.skipUnless(os.environ.get("V3_GUEST_COUNTER_VERIFIER"), "set the enrolled diagnostic ELF")
class DiagnosticReceiptTest(unittest.TestCase):
    def test_signed_fixture_and_substitutions(self):
        verifier = Path(os.environ["V3_GUEST_COUNTER_VERIFIER"]).resolve()
        image = json.loads((FIXTURE / "guest-image.json").read_bytes())
        launch = json.loads((FIXTURE / "launch.json").read_bytes())
        capture = json.loads((FIXTURE / "run" / "capture.json").read_bytes())
        reply = (FIXTURE / "run" / "reply.bin").read_bytes()
        positive = verify(FIXTURE / "run", FIXTURE / "guest-image.json", FIXTURE / "launch.json", verifier)
        self.assertEqual(positive, json.loads((FIXTURE / "replay.json").read_bytes()))
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            for field in ("challenge", "time", "module", "cid", "pcr", "report", "signature", "truncated"):
                with self.subTest(field=field):
                    altered_capture = copy.copy(capture)
                    altered_launch = copy.deepcopy(launch)
                    altered_image = copy.deepcopy(image)
                    altered_reply = bytearray(reply)
                    if field == "challenge":
                        altered_capture["challenge"] = ("01" if capture["challenge"].startswith("00") else "00") + capture["challenge"][2:]
                    elif field == "time":
                        altered_capture["observed_at"] += 86400
                    elif field == "module":
                        name = launch["EnclaveID"]
                        altered_launch["EnclaveID"] = name[:-1] + ("1" if name[-1] == "0" else "0")
                    elif field == "cid":
                        altered_capture["cid"] += 1
                    elif field == "pcr":
                        altered_image["pcrs"]["PCR0"] = "ef" * 48
                        altered_launch["Measurements"]["PCR0"] = "ef" * 48
                    elif field == "report":
                        altered_reply[REPORT_BYTES-1] ^= 1
                    elif field == "signature":
                        altered_reply[-1] ^= 1
                    else:
                        altered_reply.pop()
                    (work / "identity.json").write_text(json.dumps(altered_image))
                    (work / "launch.json").write_text(json.dumps(altered_launch))
                    (work / "capture.json").write_text(json.dumps(altered_capture))
                    (work / "reply.bin").write_bytes(altered_reply)
                    with self.assertRaises((ValueError, subprocess.CalledProcessError)):
                        verify(work, work / "identity.json", work / "launch.json", verifier)


if __name__ == "__main__":
    unittest.main()
