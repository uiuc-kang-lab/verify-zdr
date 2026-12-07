import hashlib
import json
from pathlib import Path
import re
import tarfile
import unittest

from canonical_candidate_profile import candidate, COMMON_REFUSAL_RECIPIENT


def genuine_result(fixture):
    with tarfile.open(fixture/"genuine.tar.gz") as archive:
        def read(name):
            return archive.extractfile(f"genuine/{name}").read()
        def session(name):
            return json.loads(read(f"session/{name}.json"))
        summary = session("summary")
        enrollment = session("candidate-enrollment")
        pins = candidate(COMMON_REFUSAL_RECIPIENT)
        if (enrollment["profile"],enrollment["role"],enrollment["client_sha256"])!=(pins.name,"genuine",pins.client):
            raise ValueError("different client enrollment")
        raw = read(f"checkpoint.timer.{enrollment['pid']}").decode().splitlines()
        bit = summary["readiness"]["bit"]
        cut = next(i for i,row in enumerate(raw) if row.startswith("timerfd_create("))
        writes = [row for row in raw[cut:] if row.startswith(("write(", "writev("))]
        dup = [(i,m) for i,row in enumerate(raw[cut:],cut)
               if (m:=re.fullmatch(r"fcntl\(1, F_DUPFD_CLOEXEC, 3\)\s+= (\d+)",row))]
        if len(writes)!=1 or raw[-1].split("=")[0].strip()!=f"exit_group({1-bit})":
            raise ValueError("unexpected genuine post-cut write count or exit")
        match=re.fullmatch(r"write\((0x[0-9a-f]+), 0x[0-9a-f]+, (0x[0-9a-f]+)\)\s+= (0x[0-9a-f]+)",writes[0])
        if match is None or match[2] != match[3]:
            raise ValueError("unexpected genuine post-cut write")
        target,width=int(match[1],16),int(match[2],16)
        if bit:
            if (len(dup)!=1 or int(dup[0][1][1])!=target or width!=len(summary["answer"].encode()) or
                    not dup[0][0]<raw.index(writes[0],cut)<len(raw)-2 or
                    not re.fullmatch(rf"close\({target}\)\s+= 0",raw[-2])):
                raise ValueError("different authorized stdout write")
        elif dup or target!=2 or summary["answer"]!="":
            raise ValueError("refusal opened stdout or released bytes")
        return dict(client_sha256=pins.client,readiness=bit,client_pid=enrollment["pid"],postcut_write_fd=target,
                    postcut_write_bytes=width,stdout_duplicates=len(dup),exit_code=1-bit,
                    answer_hex=summary["answer"].encode().hex())


class CommonRefusalGenuineFixtureTest(unittest.TestCase):
    def test_signed_genuine_postcut_io(self):
        root=Path(__file__).resolve().parent/"common-refusal-genuine-fixture"
        modules=[]
        for case,bit in (("admitted",1),("refused",0)):
            fixture=root/case
            result=genuine_result(fixture)
            signed=json.loads((fixture/"genuine.json").read_bytes())
            provenance=json.loads((fixture/"genuine-supervisor.json").read_bytes())
            self.assertEqual(result,json.loads((fixture/"postcut.json").read_bytes()))
            self.assertEqual(provenance["archive_sha256"],hashlib.sha256((fixture/"genuine.tar.gz").read_bytes()).hexdigest())
            self.assertEqual((signed["readiness"],signed["closed_source_reads"]),(bit,[bit*3,0]))
            self.assertEqual((result["readiness"],result["answer_hex"],result["stdout_duplicates"]),(bit,"32202b" if bit else "",bit))
            self.assertTrue(signed["sender_exit_read_set"]["readable"])
            self.assertIn("combined_publication_timer",signed)
            cost=signed["genuine_writer_cost"]
            self.assertEqual(cost, (dict(stdout_duplicated=True, write_returns=[3], direct_instructions=48, including_data_write_callees=[110,141])
                                    if bit else dict(stdout_duplicated=False,stderr_bytes=29)))
            modules.append(signed["signed_module"])
        self.assertEqual(len(set(modules)),2)
