import json
from pathlib import Path
import re
import tarfile
import tempfile
import unittest

from check_owner_encoder_trace import check, fixed_file_reads, fixed_response_reads


class OwnerEncoderTraceTest(unittest.TestCase):
    def test_fixed_encoder_response_uses_one_allocation_through_eof(self):
        pipe = "pipe2([24, 25], O_CLOEXEC) = 0"
        body = "read(0x18, 0x4000, 0x41d) = 0x41c"
        eof = "read(0x18, 0x441c, 0x1) = 0"
        close = "close(24) = 0"
        for retry in ("",eof.replace("= 0","= -1 EINTR (Interrupted system call)"),
                      eof.replace("= 0","= ? ERESTARTSYS (To be restarted if SA_RESTART is set)")):
            fixed_response_reads([pipe,body,retry,eof,close],7)
        for rows in ([body,eof,close],[pipe,body,eof],[pipe,body,close,eof],
                     [pipe,body,eof,eof,close],[pipe,body,eof.replace("441c","441b"),close],
                     [pipe,body,eof.replace("0x1)","0x2)"),close],
                     [pipe,body,eof.replace("0x18,","0x19,"),close]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                fixed_response_reads(rows,7)

    def test_fixed_file_transfer(self):
        rows = ["close(19) = 0", "read(0x13, 0x4000, 0x1000) = 0x41",
                "read(0x13, 0x4041, 0xfbf) = 0", "close(19) = 0"]
        fixed_file_reads(rows, 7)
        pipe = "pipe2([19, 20], O_CLOEXEC) = 0"
        fixed_file_reads(rows + [pipe], 7, pipe_writer=20)
        for setup in ([], [pipe.replace("20", "21")], [pipe.replace("19", "20")],
                      [pipe.replace("19", "7")], [pipe.replace("= 0", "= -1")]):
            with self.subTest(setup=setup), self.assertRaises(ValueError):
                fixed_file_reads(rows + setup, 7, pipe_writer=20)
        for index, old, new in ((1, "0x41", "0x40"), (2, "0x13", "0x14"),
                                (2, "0x4041", "0x4040"), (2, "= 0", "= 1"), (3, "19", "20")):
            bad = rows.copy()
            bad[index] = bad[index].replace(old, new)
            with self.subTest(index=index, new=new), self.assertRaises(ValueError):
                fixed_file_reads(bad, 7)
        with self.assertRaises(ValueError):
            fixed_file_reads(rows + rows[-1:], 7)

    def test_fixed_reader_owner_terminal_probes_match_created_descriptors(self):
        def terminal(fd):
            return f"ioctl({fd}, TCGETS, 0x1110) = -1 ENOTTY (Inappropriate ioctl for device)"
        rows=["close(19) = 0",terminal(19),"read(0x13, 0x4000, 0x1000) = 0x41",
              "read(0x13, 0x4041, 0xfbf) = 0","close(19) = 0",
              "pipe2([19, 20], O_CLOEXEC) = 0",terminal(20),terminal(19)]
        fixed_file_reads(rows,7,pipe_writer=20,traced_ioctl=True)
        for i in (1,6,7):
            for value in (terminal(99),rows[i].replace("TCGETS","FIONREAD"),rows[i].replace("-1 ENOTTY","0 ENOTTY")):
                with self.subTest(index=i,value=value), self.assertRaises(ValueError):
                    fixed_file_reads(rows[:i]+[value]+rows[i+1:],7,pipe_writer=20,traced_ioctl=True)
        with self.assertRaises(ValueError):
            fixed_file_reads(rows,7,pipe_writer=20)

    def checked_archive(self, case):
        folder = Path(__file__).parent / f"uniform-decode-{case}-fixture"
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        capture = Path(temporary.name)
        (capture / "session").mkdir()
        with tarfile.open(folder / "cover.tar.gz") as archive:
            for member in archive:
                trace = re.fullmatch(r"cover/(checkpoint\.timer\.\d+)", member.name)
                evidence = re.fullmatch(r"cover/(session/(?:candidate-owner|local-ticket|notification-reader)\.json)", member.name)
                if member.isfile() and (trace or evidence):
                    (capture / (trace or evidence)[1]).write_bytes(archive.extractfile(member).read())
        result = check(capture)
        self.assertEqual(result, json.loads((folder / "owner-encoder.json").read_bytes()))
        return capture, result

    def test_fixed_file_archive_and_sibling_exit(self):
        capture, result = self.checked_archive("fixed-file")
        self.assertEqual(result["file_read_returns"], [65, 0])
        child_signal = f"si_pid={result['encoder_pid']}, si_uid=0, si_status=0"
        sibling, = [p for p in capture.glob("checkpoint.timer.*") if child_signal in p.read_text()]
        self.assertNotEqual(sibling.name, f"checkpoint.timer.{result['owner_tid']}")
        source = sibling.read_text()
        sibling.write_text(source.replace(child_signal,child_signal[:-1] + "1"))
        with self.assertRaisesRegex(ValueError, "encoder child exit"):
            check(capture)

    def test_admitted_archive(self):
        _, result = self.checked_archive("admitted")
        self.assertIs(result["admitted"], True)

    def test_refused_archive_and_transfer_mutations(self):
        capture, result = self.checked_archive("refused")
        self.assertIs(result["admitted"], False)
        owner = capture / f"checkpoint.timer.{result['owner_tid']}"
        child = capture / f"checkpoint.timer.{result['encoder_pid']}"
        for trace, original, altered in [
            (owner, ", 0x41) ", ", 0x40) "),
            (owner, "si_status=0,", "si_status=1,"),
            (owner, ", 0xbe4)", ", 0xbe3)"),
            (child, "= 0x41\n", "= 0x40\n"),
            (child, "write(0x1,", "write(0x2,"),
            (child, "= 0x41c\n", "= 0x41b\n"),
            (child, "exit_group(0)", "exit_group(65)"),
        ]:
            with self.subTest(trace=trace.name, change=altered):
                source = trace.read_text()
                self.assertIn(original, source)
                trace.write_text(source.replace(original, altered, 1))
                try:
                    with self.assertRaises(ValueError):
                        check(capture)
                finally:
                    trace.write_text(source)
