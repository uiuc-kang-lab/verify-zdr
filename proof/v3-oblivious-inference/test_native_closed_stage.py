import hashlib
import json
import os
import re
import tarfile
from pathlib import Path
import subprocess
import tempfile
import time
import unittest

from canonical_candidate_profile import BALANCED_FRAME_RECIPIENT, NATIVE_STAGE_RECIPIENT
from check_native_closed_stage import check
from checkpoint_observer import PUBLICATION_DELAY_NS, ReceiptPublication
from native_closed_stage import IMAGE, PIN, NativeClosedStage, check_enrollment
from test_staged_dispatch import receipt_gated_stage


def supply(stage, payload):
    reader,writer = os.pipe()
    try:
        written = os.write(writer,payload)
        if written != len(payload):
            raise ValueError("short test source")
    finally:
        os.close(writer)
    try:
        stage.read(reader)
    finally:
        os.close(reader)


class NativeClosedStageTest(unittest.TestCase):
    def test_all_bounded_widths(self):
        data = bytes(range(256))*4
        stage = NativeClosedStage()
        for width in range(1025):
            with self.subTest(width=width):
                supply(stage,data[:width])
                self.assertEqual(stage.forbidden(b"\x00"), int(width != 0))
                self.assertEqual(stage.forbidden(b"\x01"), 0)
                rd,wr = os.pipe()
                try:
                    try:
                        self.assertEqual(stage.publish(wr),width)
                    finally:
                        os.close(wr)
                    self.assertEqual(os.read(rd,1025),data[:width])
                finally:
                    os.close(rd)
        for width in (1025,1026):
            with self.assertRaisesRegex(ValueError,"oversized"):
                supply(stage,b"x"*width)
        self.assertEqual(stage.library.stage_read(-1,stage.pointer),-1)

    def test_terminal_write_returns(self):
        stage = NativeClosedStage()
        for payload in (b"",b"x"):
            supply(stage,payload)
            rd,wr = os.pipe()
            os.close(rd)
            try:
                if payload:
                    with self.assertRaisesRegex(ValueError,"failed staged publication"):
                        stage.publish(wr)
                else:
                    self.assertEqual(stage.publish(wr),0)
            finally:
                os.close(wr)

    def test_receipt_and_output_through_dispatch(self):
        for role in ("genuine","cover"):
            for value,payload in ((0,b""),(1,b""),(1,b"x"),(1,bytes(range(256))),(0,b"x")):
                with self.subTest(role=role,value=value,width=len(payload)):
                    receipt = ReceiptPublication(PUBLICATION_DELAY_NS)
                    receipt.publish(bytes([value]),time.monotonic_ns()-PUBLICATION_DELAY_NS)
                    with receipt_gated_stage(role,time.monotonic_ns()-2*10**9,receipt,time.monotonic()+5,
                                             read_after_close=True,native_stage=True) as (stage,writer):
                        writer.write(payload)
                        writer.close()
                        if value == 0 and payload:
                            with self.assertRaisesRegex(ValueError,"positive receipt"):
                                stage.finish()
                            self.assertNotIn("begin_ns",stage.events)
                            self.assertEqual(stage.reader.read(),b"")
                            continue
                        _,events = stage.finish()
                        self.assertEqual(events["native_stage_sha256"],PIN)
                        self.assertEqual(events["bytes"],len(payload))
                        self.assertEqual(stage.reader.read(),payload)

    def test_refused_native_capture(self):
        from staged_dispatch import check_closed_source_trace
        fixture = IMAGE.parent/"framed-recipient-fixture/native-stage-refused-cover"
        provenance = json.loads((fixture/"provenance.json").read_bytes())
        for name,digest in provenance["sha256"].items():
            self.assertEqual(hashlib.sha256((fixture/name).read_bytes()).hexdigest(),digest)
        result = json.loads((fixture/"replay.json").read_bytes())
        self.assertEqual((result["profile"],result["readiness"]),(NATIVE_STAGE_RECIPIENT,0))
        self.assertEqual(result["native_stage_instructions"],check())
        self.assertEqual(result["closed_source_reads"],[0,0])
        with tempfile.TemporaryDirectory() as tmp, tarfile.open(fixture/"cover.tar.gz") as archive:
            root = Path(tmp)
            for entry in archive:
                path = Path(entry.name)
                self.assertTrue(path.parts and path.parts[0] == "cover" and ".." not in path.parts)
                if entry.isdir():
                    continue
                self.assertTrue(entry.isfile())
                target = root/path
                target.parent.mkdir(parents=True,exist_ok=True)
                target.write_bytes(archive.extractfile(entry).read())
            capture = root/"cover"
            session = capture/"session"
            events = json.loads((session/"summary.json").read_bytes())["staged_publication"]
            check_enrollment(events,NATIVE_STAGE_RECIPIENT)
            self.assertEqual(events["bytes"],0)
            parent = json.loads((session/"notification-reader.json").read_bytes())["pid"]
            check_closed_source_trace(capture,parent,events)
            if verifier := os.environ.get("V3_OFFER_VERIFIER"):
                from check_client_observation import check as check_client
                observed = check_client(session,Path(verifier),NATIVE_STAGE_RECIPIENT,"cover",trace_dir=capture)
                self.assertEqual(observed,json.loads((fixture/"client.json").read_bytes()))
            trace = capture/f"checkpoint.timer.{events['closed_source_tid']}"
            rows = trace.read_text().splitlines()
            prefix = f"read({events['closed_source_fd']:#x}, "
            probes = [i for i,row in enumerate(rows) if row.startswith(prefix) and ", 0x1)" in row]
            self.assertEqual(len(probes),1)
            i = probes[0]
            address = re.match(re.escape(prefix)+r"(0x[0-9a-f]+)",rows[i])[1]
            rows[i] = rows[i].replace(address,hex(int(address,16)+1))
            trace.write_text("\n".join(rows)+"\n")
            with self.assertRaisesRegex(ValueError,"native stage probe address"):
                check_closed_source_trace(capture,parent,events)

    def test_enrolled_instruction_blocks_and_control_edges(self):
        counts = {"stage_read":21,"stage_forbidden":6,"stage_write":9}
        self.assertEqual(check(IMAGE),counts)
        source = IMAGE.with_name("closed_stage.S").read_text()
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            def build(contents):
                (tmp/"stage.S").write_text(contents)
                subprocess.run(["as","--64",tmp/"stage.S","-o",tmp/"stage.o"],check=True)
                subprocess.run(["ld","-shared","-z","noexecstack","--build-id=none","-s","-o",tmp/"stage.elf",tmp/"stage.o"],check=True)
            build(source)
            for elf,out in ((IMAGE,tmp/"enrolled.text"),(tmp/"stage.elf",tmp/"rebuilt.text")):
                subprocess.run(["objcopy","-O","binary","--only-section=.text",elf,out],check=True)
            self.assertEqual((tmp/"enrolled.text").read_bytes(),(tmp/"rebuilt.text").read_bytes())
            for old,new in (("setne %al","sete %al"),("lea 1025(%r8)","lea 1024(%r8)"),("je .Lwrite","jne .Lwrite")):
                self.assertIn(old,source)
                build(source.replace(old,new))
                with self.assertRaisesRegex(ValueError,"instruction or control edge"):
                    check(tmp/"stage.elf")
        for profile,events in ((NATIVE_STAGE_RECIPIENT,{}),(BALANCED_FRAME_RECIPIENT,{"native_stage_sha256":PIN})):
            with self.assertRaises(ValueError):
                check_enrollment(events,profile)
