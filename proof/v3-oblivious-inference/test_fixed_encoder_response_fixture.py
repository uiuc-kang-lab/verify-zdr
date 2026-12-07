import json
from pathlib import Path
import re
import tarfile
import unittest

from check_owner_encoder_trace import fixed_response_reads


def response_schedule(group):
    with tarfile.open(group / "cover.tar.gz") as archive:
        def member(name):
            return archive.extractfile(f"cover/{name}").read()

        owner = json.loads(member("session/candidate-owner.json"))
        enrolled = json.loads(member("session/candidate-enrollment.json"))
        if owner["encoder_read_buffer"] != "fixed-1053-v1" or owner["profile"] != enrolled["profile"]:
            raise ValueError("unexpected owner buffer or enrollment")
        rows = member(f"checkpoint.timer.{owner['owner_tid']}").decode().splitlines()
        query = next(i for i, row in enumerate(rows)
                     if row.startswith(f"recvmsg({owner['port_fd']},") and 'iov_base="P"' in row)
        decision = next(i for i in range(query + 1, len(rows)) if rows[i].startswith("sendto("))
        checks = rows[query+1:decision]
        fixed_response_reads(checks, owner["port_fd"])
        body, = [m for row in checks if (m := re.fullmatch(
            r"read\((0x[0-9a-f]+), (0x[0-9a-f]+), 0x41d\)\s+= 0x41c", row))]
        fd, base = (int(item, 16) for item in body.groups())
        probe, = [m for row in checks if (m := re.fullmatch(
            rf"read\({fd:#x}, ({base+1052:#x}), 0x1\)\s+= 0", row))]
        return dict(encoder_read_buffer=owner["encoder_read_buffer"], response_pipe_fd=fd,
                    response_address=body[2], eof_address=probe[1], eof_offset=int(probe[1],16)-base,
                    demands=[1053, 1], returns=[1052, 0], prompt_accepted=owner["prompt_accepted"]), checks, owner


class FixedEncoderResponseFixtureTest(unittest.TestCase):
    def test_fixed_response_and_eof_in_both_enrolled_covers(self):
        root = Path(__file__).parent / "fixed-encoder-response-fixture"
        modules = []
        for case, bit in (("admitted", 1), ("refused", 0)):
            fixture = root / case
            schedule, rows, owner = response_schedule(fixture)
            replay = json.loads((fixture / "cover.json").read_bytes())
            modules.append(replay["signed_module"])
            self.assertEqual(schedule, json.loads((fixture / "encoder-response.json").read_bytes()))
            self.assertEqual((schedule["prompt_accepted"], replay["readiness"]), (bool(bit), bit))
            self.assertEqual(replay["closed_source_reads"], [3 if bit else 0, 0])
            self.assertEqual(schedule["eof_offset"], 1052)
            self.assertEqual(schedule["returns"], [1052, 0])
            original = next(row for row in rows if re.fullmatch(
                rf"read\({schedule['response_pipe_fd']:#x}, {schedule['eof_address']}, 0x1\)\s+= 0", row))
            for changed in (original.replace(schedule["eof_address"], schedule["response_address"]),
                            original.replace("0x1)", "0x2)"), original.replace("= 0", "= 0x1")):
                with self.subTest(case=case, mutation=changed):
                    mutated = [changed if row == original else row for row in rows]
                    with self.assertRaises(ValueError):
                        fixed_response_reads(mutated, owner["port_fd"])
        self.assertEqual(len(set(modules)), 2)
