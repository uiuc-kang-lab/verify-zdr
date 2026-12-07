import json
from pathlib import Path
import re
import tarfile
import unittest

from candidate_owner_handoff import ADMISSION_SHA256
from check_owner_encoder_trace import fixed_response_reads
from test_owner_decision_read_fixture import decision_bounds


def helper_trace(fixture):
    with tarfile.open(fixture / "cover.tar.gz") as archive:
        def read(name):
            return archive.extractfile(f"cover/{name}").read()

        owner = json.loads(read("session/candidate-owner.json"))
        raw = read(f"checkpoint.timer.{owner['owner_tid']}").decode().splitlines()
        port = owner["port_fd"]
        query, = [i for i, line in enumerate(raw) if line.startswith(f"recvmsg({port},") and 'iov_base="P"' in line]
        reply = next(i for i in range(query+1,len(raw)) if raw[i].startswith("sendto("))
        checks = raw[query+1:reply]
        fixed_response_reads(checks, port, 1)
        body, = [m for line in checks if (m := re.fullmatch(r"read\((0x[0-9a-f]+), (0x[0-9a-f]+), 0x2\)\s+= 0x1", line))]
        fd, base = map(lambda x: int(x,16), body.groups())
        eof, = [line for line in checks if re.fullmatch(rf"read\({fd:#x}, {base+1:#x}, 0x1\)\s+= 0", line)]
        if owner["admission_helper_sha256"] != ADMISSION_SHA256 or owner["admission_fd"] == owner["presealed_reference_fd"]:
            raise ValueError("different admission image or reference descriptor")
        return dict(response_pipe_fd=fd, buffer=hex(base), eof_address=hex(base+1),
                    owner_demands=[2,1], owner_returns=[1,0], admission_fd=owner["admission_fd"],
                    reference_fd=owner["presealed_reference_fd"], helper_sha256=ADMISSION_SHA256), checks, eof, port


class OwnerAdmissionHelperFixtureTest(unittest.TestCase):
    def test_one_byte_result_and_wait_bounds(self):
        root = Path(__file__).parent / "owner-admission-helper-fixture"
        modules = []
        for case, bit in (("admitted", 1), ("refused", 0)):
            fixture = root / case
            trace, rows, eof, port = helper_trace(fixture)
            signed = json.loads((fixture / "cover.json").read_bytes())
            checked = json.loads((fixture / "owner-encoder.json").read_bytes())
            self.assertEqual(checked, signed["owner_admission"])
            self.assertEqual((checked["admission_helper_sha256"], checked["record_bytes"], checked["decision_bytes"]),
                             (ADMISSION_SHA256, 65, 1))
            self.assertEqual(trace, json.loads((fixture / "helper-response.json").read_bytes()))
            self.assertEqual(signed["request_release_timing"], decision_bounds(fixture)[0])
            self.assertEqual((checked["admitted"], signed["readiness"], signed["closed_source_reads"]),
                             (bool(bit), bit, [bit*3, 0]))
            modules.append(signed["signed_module"])
            for changed in (eof.replace(trace["eof_address"], trace["buffer"]), eof.replace("= 0", "= 0x1")):
                with self.subTest(case=case, changed=changed), self.assertRaises(ValueError):
                    fixed_response_reads([changed if row == eof else row for row in rows], port, 1)
        self.assertEqual(len(set(modules)), 2)
