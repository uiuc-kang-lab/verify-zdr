import json
import os
from pathlib import Path
import re
import tarfile
import tempfile
import time
import unittest

from canonical_candidate_profile import COMPLETION_STAGE_RECIPIENT as V7, NATIVE_STAGE_RECIPIENT as V6
from checkpoint_observer import PUBLICATION_DELAY_NS, ReceiptPublication
from native_closed_stage import NativeClosedStage, PIN, check_enrollment, completion_source, replay_events
from test_staged_dispatch import receipt_gated_stage
from test_native_closed_stage import supply


class CompletionStageTest(unittest.TestCase):
    def test_native_completion_does_not_load_width(self):
        class ForbiddenWidth:
            @property
            def used(self):
                raise AssertionError("Python read the native width")
        for n in (0,1,256,1024):
            stage=NativeClosedStage()
            data=b"x"*n
            supply(stage,data)
            # The ctypes pointer continues to own and address the real state.
            stage.state=ForbiddenWidth()
            rd,wr=os.pipe()
            try:
                try:
                    self.assertIsNone(stage.publish_complete(wr))
                finally:
                    os.close(wr)
                self.assertEqual(os.read(rd,1025),data)
                with self.assertRaisesRegex(ValueError,"failed staged publication"):
                    stage.publish_complete(-1)
            finally:
                os.close(rd)

    def test_dispatch_records_only_successful_completion(self):
        for role in ("genuine","cover"):
            for bit,body in ((0,b""),(1,b""),(1,b"2 +"),(0,b"x")):
                receipt=ReceiptPublication(PUBLICATION_DELAY_NS)
                receipt.publish(bytes([bit]),time.monotonic_ns()-PUBLICATION_DELAY_NS)
                with self.subTest(role=role,bit=bit,body=body), receipt_gated_stage(
                        role,time.monotonic_ns()-2*10**9,receipt,time.monotonic()+5,
                        native_stage=True,read_after_close=True,completion_only=True) as (stage,writer):
                    writer.write(body)
                    writer.close()
                    if body and not bit:
                        with self.assertRaisesRegex(ValueError,"positive receipt"):
                            stage.finish()
                        self.assertNotIn("native_write_completed",stage.events)
                    else:
                        _,events=stage.finish()
                        self.assertIs(events["native_write_completed"],True)
                        self.assertEqual(stage.reader.read(),body)
                    self.assertNotIn("bytes",stage.events)

    def test_reject_cross_profile_or_unsupported_evidence(self):
        events={"native_stage_sha256":PIN,"native_write_completed":True}
        for bad in ({},dict(events,bytes=0),dict(events,native_write_completed=1),
                    dict(events,native_write_completed=False),{"native_stage_sha256":PIN}):
            with self.assertRaises(ValueError):
                check_enrollment(bad,V7)
        with self.assertRaises(ValueError):
            check_enrollment(events,V6)
        with self.assertRaisesRegex(ValueError,"raw staging"):
            replay_events(events,V7,{"cumulative_bytes":[]},None,None)
        with self.assertRaisesRegex(ValueError,"endpoint"):
            completion_source(V7,{"duplicated_pipe_guard":True,"public_pipe_after_sender_fork":True})

    def test_signed_genuine_evidence_binds_the_recipient_endpoint(self):
        from check_public_deadlines import check_details
        from dispatcher_reads import check as check_reads
        from writer_retirement import check as check_guard
        fixture=Path(__file__).with_name("framed-recipient-fixture")/"standalone-loopback-v7"
        with tempfile.TemporaryDirectory() as tmp, tarfile.open(fixture/"evidence.tar.gz") as archive:
            root=Path(tmp)
            for entry in archive:
                name=Path(entry.name)
                if not entry.isfile() or name.parts[0]!="observer":
                    continue
                self.assertNotIn("..",name.parts)
                dest=root/name
                dest.parent.mkdir(parents=True,exist_ok=True)
                dest.write_bytes(archive.extractfile(entry).read())
            capture=root/"observer"
            session=capture/"session"
            summary=json.loads((session/"summary.json").read_bytes())
            source=summary["staged_publication"]
            gate=summary["readiness"]
            history=summary["private_output_reads"]
            args=(gate["start_ns"],gate["observed_ns"])
            reads=check_reads(history,b"2 +",*args)
            parent=json.loads((session/"notification-reader.json").read_bytes())["pid"]
            with self.assertRaises(ValueError):
                check_reads(history,b"3 +",*args)
            with self.assertRaises(ValueError):
                replay_events(source,V7,dict(reads,cumulative_bytes=[1,2]),capture,parent)
            trace=capture/f"checkpoint.timer.{source['closed_source_tid']}"
            rows=trace.read_text().splitlines()
            idx,=[i for i,line in enumerate(rows) if line.startswith("write(")]
            fd=int(re.match(r"write\((0x[0-9a-f]+),",rows[idx])[1],16)
            rows[idx]=rows[idx].replace(f"write({fd:#x},","write(0x7fff,")
            close,=[i for i in range(idx+1,len(rows)) if rows[i].startswith(f"close({fd})")]
            rows[close]=rows[close].replace(f"close({fd})","close(32767)")
            trace.write_text("\n".join(rows)+"\n")
            # The raw width, source pointer and descriptor close still agree.
            staged=replay_events(source,V7,reads,capture,parent)
            guard=check_guard(summary["writer_retirement"],gate["deadline_ns"],reads)
            with self.assertRaises(ValueError):
                check_details(capture,parent,staged,guard,reads["cumulative_bytes"],poll_masks=reads["poll_masks"],
                              prelaunched_decoder_pid=summary["genuine_frame_decoder"]["pid"],
                              prelaunched_sender_pid=gate["sender_pid"])

    def test_refused_cover_marker_and_reconstructed_width(self):
        self.check_refused_cover_fixture("completion-stage-refused-cover",V7)

    def test_refused_fixed_reader_completes_four_physical_reads(self):
        from canonical_candidate_profile import FIXED_READER_RECIPIENT
        from fixed_pipe_reads import PIN as reader_pin, replay_report
        addressed,client,replay=self.check_refused_cover_fixture("fixed-reader-refused-cover",FIXED_READER_RECIPIENT)
        self.assertEqual(replay_report(addressed),b"")
        self.assertEqual([r["data"] for r in addressed["fixed_pipe_physical_reads"]],[""]*4)
        count=348 if addressed["fixed_pipe_binding"]["count_before_wait"] else 288
        self.assertEqual(client["fixed_pipe_reader"],
                         dict(sha256=reader_pin,physical_read_calls=4,first_eof_slot=0,instructions=count))
        self.assertEqual(replay["fixed_pipe_reader"],client["fixed_pipe_reader"])

    def check_refused_cover_fixture(self,folder,profile):
        import hashlib
        fixture=Path(__file__).with_name("framed-recipient-fixture")/folder
        provenance=json.loads((fixture/"provenance.json").read_bytes())
        for name,digest in provenance["sha256"].items():
            self.assertEqual(hashlib.sha256((fixture/name).read_bytes()).hexdigest(),digest)
        with tarfile.open(fixture/"cover.tar.gz") as archive:
            summary=json.load(archive.extractfile("cover/session/summary.json"))
            addressed=json.load(archive.extractfile("cover/session/addressed-reference.json"))
        stage=summary["staged_publication"]
        self.assertNotIn("bytes",stage)
        self.assertIs(stage["native_write_completed"],True)
        self.assertEqual([r["data"] for r in addressed["private_output_reads"]],[""])
        replay=json.loads((fixture/"replay.json").read_bytes())
        client=json.loads((fixture/"client.json").read_bytes())
        self.assertEqual((replay["profile"],replay["closed_source_reads"],client["recipient_bytes"]),(profile,[0,0],0))
        self.assertEqual(replay["stage_width_source"],"recipient-reads-and-pipe-trace")
        self.assertEqual(client["stage_width_source"],replay["stage_width_source"])
        return addressed,client,replay
