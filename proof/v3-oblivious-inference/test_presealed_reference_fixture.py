import json
from pathlib import Path
import re
import tarfile
import unittest

from canonical_candidate_replay import cover_preload
from dispatcher_trace import CLONE


def reference_evidence(fixture):
    with tarfile.open(fixture / "cover.tar.gz") as archive:
        def data(name):
            return archive.extractfile(f"cover/{name}").read()

        def rows(pid):
            return data(f"checkpoint.timer.{pid}").decode().splitlines()

        def session(name):
            return json.loads(data(f"session/{name}.json"))

        owner = session("candidate-owner")
        reference = session("addressed-reference")
        reader = session("notification-reader")
        fd = owner["presealed_reference_fd"]
        parent = rows(reader["pid"])
        birth, = [i for i, row in enumerate(parent) if (m := CLONE.fullmatch(row)) and int(m[1]) == owner["owner_tid"]]
        client, = [i for i, row in enumerate(parent[:birth]) if "CLONE_THREAD" not in row and
                   re.fullmatch(rf"clone(?:3)?\(.*\)\s+= {owner['pid']}", row)]
        args = owner["pid"], owner["port_fd"], birth, fd
        cover_preload(parent, *args)
        seal, = [i for i, row in enumerate(parent[:client]) if row.startswith(f"fcntl({fd}, F_ADD_SEALS,")]
        path = f"cover/checkpoint.timer."
        tasks = [int(name[len(path):]) for name in archive.getnames() if name.startswith(path)]
        duplicates = [(tid, int(m[1])) for tid in tasks for row in rows(tid)
                      if (m := re.fullmatch(rf"fcntl\({fd}, F_DUPFD_CLOEXEC, 0\)\s+= (\d+)", row))]
        duplicate, = duplicates
        children = [int(m[1]) for row in parent if (m := CLONE.fullmatch(row))]
        if (duplicate[0] not in children or duplicate[0] == owner["owner_tid"] or duplicate[1] == fd
                or reference["binary"] != owner["input_encoder_sha256"]):
            raise ValueError("preparation descriptor or sealed executable digest mismatch")
        reseals = [row for row in rows(owner["owner_tid"]) if "F_ADD_SEALS" in row]
        if reseals:
            raise ValueError("unexpected seal in owner thread")
        report = dict(reference_fd=fd, seal_parent_tid=reader["pid"], seal_line=seal+1,
                      client_pid=owner["pid"], client_birth_line=client+1,
                      owner_tid=owner["owner_tid"], owner_birth_line=birth+1,
                      preparation_tid=duplicate[0], preparation_dup_fd=duplicate[1],
                      owner_seals=len(reseals), reference_sha256=reference["binary"],
                      preparation_images=reference["reference_images"], answer=reference["answer"])
        return report, parent, args, seal


class PresealedReferenceFixtureTest(unittest.TestCase):
    def test_prelaunch_seal_and_preparation_duplicate(self):
        fixture = Path(__file__).resolve().parent / "presealed-reference-fixture"
        report, parent, args, seal = reference_evidence(fixture)
        self.assertEqual(report, json.loads((fixture / "reference-descriptor.json").read_bytes()))
        signed = json.loads((fixture / "cover.json").read_bytes())
        self.assertEqual(signed["closed_source_reads"], [3, 0])
        self.assertEqual((signed["readiness"], report["answer"]), (1, "2 +"))
        self.assertIn("release_trace_samples_relative_to_target_ns", signed["request_release_timing"])
        for changed in (parent[seal].replace("F_SEAL_WRITE", "F_SEAL_FUTURE_WRITE"),
                        f"close({args[-1]}) = 0"):
            corrupt = parent.copy()
            corrupt[seal if changed.startswith("fcntl") else seal+1] = changed
            with self.assertRaises(ValueError):
                cover_preload(corrupt, *args)
