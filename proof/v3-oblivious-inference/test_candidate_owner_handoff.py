import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time
import unittest

from candidate_owner_handoff import CandidateOwnerReference


class CandidateOwnerTest(unittest.TestCase):
    def make_reference(self, decision=True):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        work = directory.name
        encoder = Path(work)/"fixture-encoder"
        encoder.write_text("#!/usr/bin/env python3\nimport os\nos.write(1,b'V3Q1'+bytes(1048))\n")
        encoder.chmod(0o700)
        ref = CandidateOwnerReference(Path(work)/"notify", 3, None, direct_joined_handoff=True,
                                     encoder=encoder, private_prompt=b"hello" if decision else b"\xff")
        for sock in (ref.port, ref.client_end, ref.socket):
            self.addCleanup(sock.close)
        ref.client_pid = os.getpid()
        with os.fdopen(os.pidfd_open(ref.client_pid), "rb", buffering=0) as process:
            ref.enrolled_inode = os.fstat(process.fileno()).st_ino
        return ref

    def test_encoder_decision_reads_only_a_complete_successful_pipe_record(self):
        from contextlib import ExitStack
        from io import FileIO
        from unittest.mock import patch
        from candidate_owner_handoff import fixed_encoder_decision

        class ShortReader(FileIO):
            def readinto(self, buf):
                return super().readinto(buf[:17])

        for body, status, decision in ((b"V3Q1"+bytes(1048),0,True),(bytes(1052),0,False),
                                       (bytes(1051),0,None),(bytes(1053),0,None),
                                       (b"V3Q1"+bytes(1048),1,None),(b"?"*1052,0,None)):
            with self.subTest(width=len(body),status=status,decision=decision), ExitStack() as stack:
                child = stack.enter_context(subprocess.Popen(
                    [sys.executable,"-c","import os,sys; os.write(1,bytes.fromhex(sys.argv[1])); sys.exit(int(sys.argv[2]))",
                     body.hex(),str(status)],stdout=subprocess.PIPE))
                stack.callback(child.kill)
                with patch("candidate_owner_handoff.FileIO",ShortReader):
                    if decision is None:
                        with self.assertRaises(ValueError):
                            fixed_encoder_decision(child)
                    else:
                        self.assertIs(fixed_encoder_decision(child),decision)

    def test_one_byte_helper_accepts_only_complete_binary_decisions(self):
        from canonical_candidate_profile import UNIFORM_DECODE_RECIPIENT
        from candidate_owner_handoff import ADMISSION_SHA256
        for reply, status in ((b"\0",0),(b"\1",0),(b"",0),(b"\2",0),(b"\0\0",0),(b"\1",1)):
            with self.subTest(reply=reply,status=status):
                ref = self.make_reference()
                ref.candidate_profile = UNIFORM_DECODE_RECIPIENT
                prompt = ref.owner_input
                ref.encoder.write_text(f"#!{sys.executable}\nimport sys\n"
                                       "assert len(sys.argv) == 1\n"
                                       f"assert sys.stdin.buffer.read() == {bytes([len(prompt)])+prompt.ljust(64,bytes(1))!r}\n"
                                       f"sys.stdout.buffer.write({reply!r})\nsys.exit({status})\n")
                with ref.encoder.open("rb") as helper:
                    ref.pinned_reference = (-1, "unused")
                    ref.admission_fd = helper.fileno()
                    ref.client_end.sendall(b"PA\0")
                    if reply in (b"\0",b"\1") and status == 0:
                        self.assertEqual(ref.receive_ticket(), b"\0")
                        self.assertEqual(ref.client_end.recv(1), reply)
                        self.assertEqual(ref.owner_events["admission_helper_sha256"], ADMISSION_SHA256)
                        self.assertNotIn("input_encoder_sha256", ref.owner_events)
                    else:
                        with self.assertRaises(ValueError):
                            ref.receive_ticket()
                        with self.assertRaises(BlockingIOError):
                            ref.client_end.recv(1, socket.MSG_DONTWAIT)

    def test_failed_encoder_leaves_queued_ticket_unread_and_sends_no_decision(self):
        import hashlib
        from unittest.mock import patch
        from canonical_candidate_profile import UNIFORM_DECODE_RECIPIENT

        for width, status in ((1051, 0), (1053, 0), (1052, 1)):
            with self.subTest(width=width, status=status):
                ref = self.make_reference()
                ref.candidate_profile = UNIFORM_DECODE_RECIPIENT
                ref.binary = ref.encoder
                ref.binary.write_text(f"#!{sys.executable}\nimport sys\n"
                                      "sys.stdin.buffer.read()\n"
                                      f"sys.stdout.buffer.write(bytes({width}))\n"
                                      f"sys.exit({status})\n")
                image = ref.binary.read_bytes()
                pin = dict(bytes=len(image), sha256=hashlib.sha256(image).hexdigest())
                ref.client_end.sendall(b"PA\0")
                with patch("candidate_owner_handoff.supervised_evidence", return_value={"reference": pin}):
                    with self.assertRaisesRegex(ValueError, "fixed-width request|encoder failed"):
                        ref.receive_ticket()
                self.assertIsNone(ref.authorized)
                self.assertNotIn("prompt_decision_ns", ref.owner_events)
                self.assertEqual(ref.port.recv(2), b"A\0")
                with self.assertRaises(BlockingIOError):
                    ref.client_end.recv(1, socket.MSG_DONTWAIT)

    def test_fixed_owner_reuses_the_file_snapshot_for_admission_and_model(self):
        import hashlib
        from unittest.mock import patch
        from canonical_candidate_profile import UNIFORM_DECODE_RECIPIENT
        from trusted_mailbox_epoch import preloaded_record
        for raw in (b"", b"x", b"x"*64, b"x"*65, b"x"*80, b"\xff"):
            with self.subTest(length=len(raw)):
                ref=self.make_reference()
                directory=Path(ref.encoder).parent
                ref.candidate_profile=UNIFORM_DECODE_RECIPIENT
                ref.prompt_path=directory/"raw"
                ref.prompt_path.write_bytes(raw)
                expected=preloaded_record(raw)
                # The sealed test encoder admits precisely the expected record.
                ref.binary=directory/"fixed-encoder"
                ref.binary.write_text(f"#!{sys.executable}\nimport sys\n"
                                      f"hit = sys.stdin.buffer.read() == {expected!r}\n"
                                      "sys.stdout.buffer.write((b'V3Q1' if hit else bytes(4))+bytes(1048))\n")
                image=ref.binary.read_bytes()
                pin=dict(bytes=len(image),sha256=hashlib.sha256(image).hexdigest())
                with self.assertRaisesRegex(ValueError,"has not been prepared"):
                    ref.model_input()
                with patch("candidate_owner_handoff.supervised_evidence",return_value={"reference":pin}):
                    ref.client_end.sendall(b"PA\0")
                    ref.client_end.shutdown(socket.SHUT_WR)
                    self.assertEqual(ref.receive_ticket(),b"\0")
                    self.assertEqual(ref.client_end.recv(1),b"\1")
                self.assertLessEqual(ref.owner_events["prompt_query_ns"],ref.owner_events["prompt_reply_start_ns"])
                self.assertLessEqual(ref.owner_events["prompt_reply_start_ns"],ref.owner_events["prompt_decision_ns"])
                ref.prompt_path.write_bytes(b"different")
                self.assertEqual(ref.model_input(),expected)
                self.assertIs(ref.model_input(),ref.owner_record)

    def test_prelaunch_image_serves_admission_and_prepare_after_path_replacement(self):
        from contextlib import ExitStack
        import fcntl
        import hashlib
        from unittest.mock import patch
        from addressed_reference import prepare_record
        from candidate_owner_handoff import pinned_owner_reference
        from canonical_candidate_profile import UNIFORM_DECODE_RECIPIENT
        from mailbox_placement import image_seals

        ref = self.make_reference()
        ref.candidate_profile = UNIFORM_DECODE_RECIPIENT
        ref.binary = ref.encoder
        ref.binary.write_text("#!/usr/bin/python3\nimport sys\n"
                              "assert len(sys.stdin.buffer.read()) == 65\n"
                              "if sys.argv[1] == 'encode-input': out = b'V3Q1' + bytes(1048)\n"
                              "elif sys.argv[1] == 'prepare': out = b'V3A1' + bytes(12)\n"
                              "sys.stdout.buffer.write(out)\n")
        image = ref.binary.read_bytes()
        pin = dict(bytes=len(image), sha256=hashlib.sha256(image).hexdigest())
        with ExitStack() as stack:
            stack.enter_context(patch("candidate_owner_handoff.supervised_evidence", return_value={"reference": pin}))
            ref.pinned_reference = stack.enter_context(pinned_owner_reference(ref.binary, ref.candidate_profile))
            fd, digest = ref.pinned_reference
            self.assertEqual(fcntl.fcntl(fd, fcntl.F_GET_SEALS), image_seals())
            ref.binary.write_text("invalid executable")
            ref.client_end.sendall(b"PA\0")
            self.assertEqual(ref.receive_ticket(), b"\0")
            self.assertEqual(ref.client_end.recv(1), b"\1")
            self.assertEqual(ref.owner_events["input_encoder_sha256"], digest)
            self.assertEqual(ref.acquire_reference(stack), fd)
            self.assertEqual(ref.binary_digest, digest)
            self.assertEqual(prepare_record(ref.binary, ref.weights, ref.model_input(), fd), b"V3A1" + bytes(12))
            with self.assertRaisesRegex(ValueError, "truncated"):
                with pinned_owner_reference(ref.binary, ref.candidate_profile):
                    self.fail("replaced image passed enrollment")
        with self.assertRaises(OSError):
            os.fstat(fd)

    def test_fixed_format_preserves_all_bytes_and_rejects_bad_framing(self):
        from unittest.mock import patch
        from canonical_candidate_profile import UNIFORM_DECODE_RECIPIENT
        from trusted_mailbox_epoch import read_fixed_prompt_file
        ref=self.make_reference()
        ref.candidate_profile=UNIFORM_DECODE_RECIPIENT
        ref.fixed_prompt_file=True
        ref.prompt_path=Path(ref.encoder).parent/"owner-input"
        for bad in (b"",bytes(64),bytes(66),bytes(999)):
            ref.prompt_path.write_bytes(bad)
            with self.assertRaisesRegex(ValueError,"65-byte record"):
                read_fixed_prompt_file(ref.prompt_path)
        record=b"\x01x"+b"z"*63
        ref.prompt_path.write_bytes(record)
        ref.binary=ref.encoder
        import hashlib
        image=ref.binary.read_bytes()
        pin=dict(bytes=len(image),sha256=hashlib.sha256(image).hexdigest())
        with patch("candidate_owner_handoff.supervised_evidence",return_value={"reference":pin}):
            ref.client_end.sendall(b"PA\0")
            ref.client_end.shutdown(socket.SHUT_WR)
            self.assertEqual(ref.receive_ticket(),b"\0")
        self.assertEqual(ref.model_input(),record)
        self.assertEqual(ref.owner_events["input_format"],"fixed-record-v1")

    def test_admission_does_not_consume_queued_ticket(self):
        for bit in (0, 1):
            ref = self.make_reference()
            before = time.monotonic_ns()
            ref.client_end.sendall(b"PA" + bytes([bit]))
            ref.client_end.shutdown(socket.SHUT_WR)
            self.assertEqual(ref.receive_ticket(), bytes([bit]))
            self.assertEqual(ref.client_end.recv(1), b"\1")
            self.assertEqual(ref.ticket_receipt["bit"], bit)
            self.assertEqual(ref.ticket_receipt["inode"], ref.enrolled_inode)
            self.assertLessEqual(before, ref.ticket_receipt["observed_ns"])
            self.assertLessEqual(ref.ticket_receipt["observed_ns"], time.monotonic_ns())
            ref.check_ticket_eof()

    def test_zero_ticket_is_sampled_without_waiting_for_admission_or_eof(self):
        for tail in (b"", b"A", b"AA", b"\0", b"P"):
            ref = self.make_reference()
            ref.client_end.sendall(b"P\0")
            self.assertEqual(ref.receive_ticket(), b"\0")
            self.assertEqual(ref.client_end.recv(1), b"\1")
            if tail:
                ref.client_end.sendall(tail)
            ref.client_end.shutdown(socket.SHUT_WR)
            if tail in (b"", b"A"):
                ref.check_ticket_eof()
            else:
                with self.assertRaises(ValueError):
                    ref.check_ticket_eof()

    def test_invalid_order_and_premature_eof(self):
        for data in (b"", b"A", b"\1", b"P", b"PP", b"PA", b"PAA", b"P\1"):
            with self.subTest(data=data):
                ref = self.make_reference()
                ref.client_end.sendall(data)
                ref.client_end.shutdown(socket.SHUT_WR)
                with self.assertRaises(ValueError):
                    ref.receive_ticket()
                self.assertFalse(hasattr(ref, "ticket_receipt"))

    def test_rejection_and_trailing_bytes(self):
        for tail in (b"", b"A", b"\0"):
            ref = self.make_reference(False)
            ref.client_end.sendall(b"P" + tail)
            ref.client_end.shutdown(socket.SHUT_WR)
            with self.assertRaisesRegex(ValueError, "rejected private prompt"):
                ref.receive_ticket()
            self.assertEqual(ref.client_end.recv(1), b"\0")
            self.assertFalse(hasattr(ref, "ticket_receipt"))
            if tail:
                with self.assertRaises(ValueError):
                    ref.check_ticket_eof()
            else:
                ref.check_ticket_eof()

    def test_zero_ticket_does_not_authorize_a_late_cue_from_child_process(self):
        ref = self.make_reference()
        ref.client_end.sendall(b"P\0")
        self.assertEqual(ref.receive_ticket(), b"\0")
        with subprocess.Popen([sys.executable, "-c", "import os; os.write(0,b'A')"],
                              stdin=ref.client_end) as sender:
            self.assertEqual(sender.wait(), 0)
        ref.client_end.shutdown(socket.SHUT_WR)
        with self.assertRaisesRegex(ValueError, "different process"):
            ref.check_ticket_eof()

    def test_changed_identity_rejected_before_decision(self):
        ref = self.make_reference()
        ref.enrolled_inode += 1
        ref.client_end.sendall(b"P")
        with self.assertRaisesRegex(ValueError, "different process"):
            ref.receive_ticket()
        with self.assertRaises(BlockingIOError):
            ref.client_end.recv(1, socket.MSG_DONTWAIT)
