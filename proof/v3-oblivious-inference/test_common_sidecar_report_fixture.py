import json
from pathlib import Path
import re
import struct
import tarfile
import tempfile
import unittest

from addressed_reference import GATED_EXIT, read_addressed_report
from check_public_deadlines import check_details


def report_capture(fixture, *, mutate=None):
    with tarfile.open(fixture / "cover.tar.gz") as archive, tempfile.TemporaryDirectory() as temp:
        def read(name):
            return archive.extractfile(f"cover/{name}").read()
        report = json.loads(read("session/addressed-reference.json"))
        summary = json.loads(read("session/summary.json"))
        checkpoint = summary["readiness"]
        gated = report["addressed_exit_sha256"] == GATED_EXIT
        packed = bytes.fromhex(report["sidecar_report_hex"])
        if len(packed)!=49:
            raise ValueError("different completion record width")
        bit, pid, status, gate, begin, end, data = struct.unpack("!BIiQQQ16s",packed)
        root = Path(temp)
        (root/f"checkpoint.timer.{pid}").write_bytes(read(f"checkpoint.timer.{pid}"))
        if "presealed_sidecar_fd" in report:
            reader = read("session/notification-reader.json")
            (root/"session").mkdir()
            (root/"session/notification-reader.json").write_bytes(reader)
            if gated:
                (root/"session/local-ticket.json").write_bytes(read("session/local-ticket.json"))
            for tid in (json.loads(reader)["pid"], report["sidecar_launch_tid"]):
                name = f"checkpoint.timer.{tid}"
                (root/name).write_bytes(read(name))
        path = root/"addressed-reference.json"
        if mutate is not None:
            report["sidecar_report_hex"] = mutate(packed).hex()
        path.write_text(json.dumps(report))
        projected = read_addressed_report(path, checkpoint, capture=root)
        if report.get("prelaunched_sidecar"):
            stage = summary["staged_publication"]
            for tid in (stage["closed_source_tid"], stage["retirement_tid"]):
                name = f"checkpoint.timer.{tid}"
                (root/name).write_bytes(read(name))
            check_details(root, json.loads(reader)["pid"], stage, summary["writer_retirement"],
                          prelaunched_decoder_pid=pid)
        if projected["reported_sidecar_pid"] != pid:
            raise ValueError("different traced decoder")
        rows = (root/f"checkpoint.timer.{pid}").read_text().splitlines()
        width = len(bytes.fromhex(report["answer_hex"]))
        transfers = [row for row in rows if row.startswith(("read(0,", "write(", "writev("))]
        count = hex(width) if width else "0"
        wire_bytes = 17 if gated else 16
        if (len(transfers)!=2 or not re.fullmatch(rf"read\(0, 0x[0-9a-f]+, 0x2000\)\s+= {wire_bytes:#x}",transfers[0])
                or not re.fullmatch(rf"write\(0x1, 0x[0-9a-f]+, {count}\)\s+= {count}",transfers[1])):
            raise ValueError("different decoder transfers")
        return dict(report_bytes=len(packed), receipt=bit, decoder_pid=pid, exit_code=status, gate_ns=gate,
                    begin_ns=begin, end_ns=end, slot_ns=report["sidecar_slot_ns"], record_hex=data.hex(),
                    slot_bytes=len(data), output_bytes=width, answer_hex=report["answer_hex"])


class CommonSidecarReportFixtureTest(unittest.TestCase):
    def test_gated_report_rejects_substituted_frozen_source(self):
        root = Path(__file__).resolve().parent / "native-gate-fixture"
        for case in ("admitted", "refused"):
            with self.subTest(case=case), self.assertRaisesRegex(ValueError, "cutoff snapshot"):
                report_capture(root / case, mutate=lambda raw: raw[:-1] + bytes([raw[-1] ^ 1]))

    def test_both_fixed_width_reports_and_decoder_exits(self):
        root = Path(__file__).resolve().parent / "common-sidecar-report-fixture"
        modules = []
        for case, bit in (("admitted", 1), ("refused", 0)):
            fixture = root / case
            signed = json.loads((fixture/"cover.json").read_bytes())
            report = report_capture(fixture)
            self.assertEqual(report,json.loads((fixture/"completion.json").read_bytes()))
            self.assertTrue(signed["common_sidecar_report"])
            self.assertEqual(signed["sidecar_slot_ns"],report["slot_ns"])
            self.assertEqual((report["receipt"],report["exit_code"],report["report_bytes"]),(bit,0 if bit else 65,49))
            self.assertEqual(signed["closed_source_reads"],[report["output_bytes"],0])
            modules.append(signed["signed_module"])
            for change in (lambda raw:raw[:-1],lambda raw:bytes([1-bit])+raw[1:],
                           lambda raw:raw[:5]+struct.pack("!i",65 if bit else 0)+raw[9:]):
                with self.subTest(case=case), self.assertRaises(ValueError):
                    report_capture(fixture,mutate=change)
        self.assertEqual(len(set(modules)),2)
