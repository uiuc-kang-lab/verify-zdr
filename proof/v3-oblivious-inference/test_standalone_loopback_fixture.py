"""Check the genuine direct framed loopback archives, with optional full signed offer replay."""
import hashlib
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest

from canonical_candidate_profile import BALANCED_FRAME_RECIPIENT, candidate, COMPLETION_STAGE_RECIPIENT, DIRECT_FRAME_RECIPIENT, FIXED_READER_RECIPIENT, NATIVE_STAGE_RECIPIENT
from addressed_reference import BALANCED_GATE
from replay_session import read_frames


FIXTURES = Path(__file__).with_name("framed-recipient-fixture")


def sha(data):
    return hashlib.sha256(data).hexdigest()


class StandaloneLoopbackFixture(unittest.TestCase):
    fixture = FIXTURES/"standalone-loopback-v4"
    profile = DIRECT_FRAME_RECIPIENT

    @classmethod
    def setUpClass(cls):
        cls.provenance = json.loads((cls.fixture/"provenance.json").read_bytes())
        cls.join = json.loads((cls.fixture/"join.json").read_bytes())

    def test_signed_epoch_record_and_same_machine_scope(self):
        provenance, joined = self.provenance, self.join
        self.assertEqual(provenance["profile"],self.profile)
        self.assertEqual(provenance["fixture_case"],"boundary64")
        self.assertEqual(provenance["role"],"genuine")
        self.assertEqual(provenance["physical_machines"],1)
        self.assertEqual(provenance["transport"],"separate processes over loopback")
        for name in ("evidence.tar.gz","join.json"):
            self.assertEqual(sha((self.fixture/name).read_bytes()),provenance["sha256"][name])
        self.assertIs(joined["compared_host_clocks"],False)
        self.assertIs(joined["host_inventory_authenticated"],False)
        self.assertIs(joined["physical_placement_verified"],False)
        client = joined["client"]
        self.assertIs(client["physical_placement_verified"],False)
        self.assertEqual((client["profile"],client["role"],client["readiness"]),(self.profile,"genuine",1))
        self.assertTrue(client["public_pipe_after_sender_fork"])
        with tarfile.open(self.fixture/"evidence.tar.gz") as archive:
            def read(name):
                return archive.extractfile(name).read()
            launch = json.loads(read("service/launch.json"))
            report = json.loads(read("service/result.json"))
            summary = json.loads(read("observer/session/summary.json"))
            self.assertIs(report["passed"],True)
            self.assertEqual(report["remaining_enclaves"],[])
            self.assertEqual(report["launch"],launch)
            self.assertEqual(report["initial_small_hugepages"],report["final_small_hugepages"])
            upstream = summary["upstream_observer"]
            self.assertEqual(upstream,client["upstream_observer"])
            self.assertEqual(upstream["tcp_local"][0],"127.0.0.1")
            self.assertEqual(upstream["tcp_peer"],["127.0.0.1",upstream["configured_port"]])
            self.assertEqual(upstream["configured_host"],"127.0.0.1")
            self.assertEqual(upstream["sample_clock_domain"],"observer-host")
            self.assertEqual(joined["service_epoch"]["host_reported_launch_id"],launch["EnclaveID"])
            instance, number = launch["EnclaveID"].split("-enc")
            module = f"{instance}-enc{int(number,16):016x}"
            self.assertEqual(joined["service_epoch"]["signed_module_id"],module)
            frames = read_frames(read("observer/session/public-frames.bin"))
            self.assertIn(module.encode("ascii"),frames["offer"])
            self.assertEqual(sha(frames["offer"]),client["offer_sha256"])
            self.assertEqual(sha(frames["challenge"]),client["challenge_sha256"])
            pins = candidate(self.profile)
            self.assertEqual(sha(read("observer/session/policy.json")),pins.policy)
            self.assertEqual(joined["enrolled_image_sha256"],pins.image)
            self.assertEqual(client["enrolled_client_sha256"],pins.client)

    @unittest.skipUnless(os.environ.get("V3_OFFER_VERIFIER"),"set V3_OFFER_VERIFIER for full signed epoch replay")
    def test_full_signed_join(self):
        from check_service_host_join import check
        with tempfile.TemporaryDirectory() as tmp, tarfile.open(self.fixture/"evidence.tar.gz") as archive:
            root = Path(tmp)
            for member in archive.getmembers():
                path = Path(member.name)
                self.assertTrue(member.isfile() and not path.is_absolute() and ".." not in path.parts)
                self.assertIn(path.parts[0],("observer","service"))
                target = root/path
                target.parent.mkdir(parents=True,exist_ok=True)
                with target.open("xb") as out:
                    out.write(archive.extractfile(member).read())
            result = check(root/"observer/session",root/"service",Path(os.environ["V3_OFFER_VERIFIER"]),
                           self.profile,"genuine",trace_dir=root/"observer")
            self.assertEqual(result,self.join)


class BalancedStandaloneFixture(StandaloneLoopbackFixture):
    fixture = FIXTURES/"standalone-loopback-v5"
    profile = BALANCED_FRAME_RECIPIENT

    def test_enrolled_gate_and_completed_count(self):
        client = self.join["client"]
        self.assertEqual(client["enrolled_gate_sha256"], BALANCED_GATE)
        self.assertEqual(client["gate_entry_through_exit"], 46_107_135)


class NativeStageStandaloneFixture(BalancedStandaloneFixture):
    fixture = FIXTURES/"standalone-loopback-v6"
    profile = NATIVE_STAGE_RECIPIENT

    def test_native_stage_digest_and_machine_counts(self):
        from check_native_closed_stage import check
        from native_closed_stage import PIN
        client = self.join["client"]
        self.assertEqual(client["enrolled_stage_sha256"],PIN)
        self.assertEqual(client["native_stage_instructions"],check())


class CompletionStageStandaloneFixture(NativeStageStandaloneFixture):
    fixture = FIXTURES/"standalone-loopback-v7"
    profile = COMPLETION_STAGE_RECIPIENT

    def test_actual_completion_marker(self):
        with tarfile.open(self.fixture/"evidence.tar.gz") as archive:
            stage = json.load(archive.extractfile("observer/session/summary.json"))["staged_publication"]
        self.assertNotIn("bytes",stage)
        self.assertIs(stage["native_write_completed"],True)
        self.assertEqual(self.join["client"]["stage_width_source"],"recipient-reads-and-pipe-trace")


class FixedReaderStandaloneFixture(CompletionStageStandaloneFixture):
    fixture = FIXTURES/"standalone-loopback-v8"
    profile = FIXED_READER_RECIPIENT

    def test_four_physical_reads_and_first_eof(self):
        from fixed_pipe_reads import PIN, replay_report
        with tarfile.open(self.fixture/"evidence.tar.gz") as archive:
            report=json.load(archive.extractfile("observer/session/summary.json"))
        self.assertEqual(replay_report(report),b"2 +")
        counts=[len(bytes.fromhex(row["data"])) for row in report["fixed_pipe_physical_reads"]]
        self.assertEqual(counts,[1,2,0,0])
        self.assertEqual(self.join["client"]["fixed_pipe_reader"],
                         dict(sha256=PIN,physical_read_calls=4,first_eof_slot=2,
                              instructions=348 if report["fixed_pipe_binding"]["count_before_wait"] else 288))


    def test_fixed_reader_cannot_substitute_another_pipe_thread_or_probe(self):
        from copy import deepcopy
        from check_public_deadlines import check_details, enrolled_reader
        from dispatcher_reads import check as check_reads
        from native_closed_stage import replay_events
        from writer_retirement import check as check_guard
        with tempfile.TemporaryDirectory() as tmp, tarfile.open(self.fixture/"evidence.tar.gz") as archive:
            capture=Path(tmp)
            for entry in archive:
                name=Path(entry.name)
                if name.parent == Path("observer") and name.name.startswith("checkpoint.timer."):
                    (capture/name.name).write_bytes(archive.extractfile(entry).read())
            report=json.load(archive.extractfile("observer/session/summary.json"))
            parent=json.load(archive.extractfile("observer/session/notification-reader.json"))["pid"]
            gate=report["readiness"]
            reads=check_reads(report["private_output_reads"],b"2 +",gate["start_ns"],gate["observed_ns"])
            guard=check_guard(report["writer_retirement"],gate["deadline_ns"],reads)
            stage=replay_events(report["staged_publication"],self.profile,reads,capture,parent)
            physical=enrolled_reader(self.profile,report,b"2 +",stage,guard)

            def check(record):
                return check_details(capture,parent,stage,guard,reads["cumulative_bytes"],
                                     poll_masks=reads["poll_masks"],fixed_reader=record,
                                     prelaunched_decoder_pid=report["genuine_frame_decoder"]["pid"],
                                     prelaunched_sender_pid=gate["sender_pid"])
            self.assertEqual(check(physical)["fixed_pipe_reader"],self.join["client"]["fixed_pipe_reader"])
            for key in ("fd","tid","slot_base"):
                other=deepcopy(physical)
                other["fixed_pipe_binding"][key]+=1
                with self.subTest(key=key), self.assertRaises(ValueError):
                    check(other)
            with self.assertRaisesRegex(ValueError,"outside its enrolled profile"):
                enrolled_reader(COMPLETION_STAGE_RECIPIENT,physical,b"2 +",stage,guard)
            with self.assertRaisesRegex(ValueError,"before writer and guard teardown"):
                enrolled_reader(self.profile,physical,b"2 +",stage,
                                dict(guard,end_ns=physical["fixed_pipe_binding"]["format_begin_ns"]+1))
            trace=capture/f"checkpoint.timer.{parent}"
            raw=trace.read_text().splitlines()
            b=physical["fixed_pipe_binding"]
            final=f"read({b['fd']:#x}, {b['slot_base']+3*1120:#x}, 0x400)"
            i,=[i for i,r in enumerate(raw) if r.startswith(final)]
            restore=next(j for j in range(i,len(raw)) if raw[j].startswith("rt_sigprocmask(SIG_SETMASK,"))
            trace.write_text("\n".join(raw[:restore]+raw[restore+1:])+"\n")
            with self.assertRaisesRegex(ValueError,"mask and restoration"):
                check(physical)
            raw.insert(i,raw[i])
            trace.write_text("\n".join(raw)+"\n")
            with self.assertRaisesRegex(ValueError,"enrolled recipient pipe and thread"):
                check(physical)


if __name__ == "__main__":
    unittest.main()
