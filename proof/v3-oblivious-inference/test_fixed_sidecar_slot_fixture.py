import json
from pathlib import Path
import re
import tarfile
import unittest

from addressed_reference import REFUSED_EXIT_RECORD


def slot_capture(fixture):
    with tarfile.open(fixture / "cover.tar.gz") as archive:
        def read(name):
            return archive.extractfile(f"cover/{name}").read()
        def session(name):
            return json.loads(read(f"session/{name}.json"))

        model = session("addressed-reference")
        summary = session("summary")
        gate = summary["readiness"]
        bit = gate["bit"]
        stamps = model["sidecar_slot_ns"]
        observed, published, taken = stamps
        if not gate["observed_ns"] + gate["publication_delay_ns"] <= observed <= published <= taken:
            raise ValueError("different slot-gate ordering")
        if bit:
            trace = json.loads((fixture / "sidecar.json").read_bytes())
            pid = trace["decoder_pid"]
            record = bytes.fromhex(model["record_hex"])
            if stamps != [model["events"][k] for k in ("client_success_seen_ns","slot_published_ns","slot_taken_ns")]:
                raise ValueError("different authorized slot")
        else:
            refused = model["refusal_work"]
            pid = refused["decoder_pid"]
            record = bytes.fromhex(refused["input_hex"])
            if record != REFUSED_EXIT_RECORD or taken > refused["begin_ns"]:
                raise ValueError("different refused slot or consume order")
        if len(record) != 16:
            raise ValueError("different slot width")
        rows = read(f"checkpoint.timer.{pid}").decode().splitlines()
        transfers = [row for row in rows if row.startswith(("read(0,", "write(", "writev("))]
        if len(transfers) != 2 or not re.fullmatch(r"read\(0, 0x[0-9a-f]+, (?:0x10|0x2000)\)\s+= 0x10",transfers[0]):
            raise ValueError("different sidecar record transfer")
        width = 3 if bit else 0
        if (not re.fullmatch(rf"write\(0x1, 0x[0-9a-f]+, {hex(width) if width else '0'}\)\s+= {hex(width) if width else '0'}",transfers[1])
                or not re.fullmatch(rf"exit_group\({0 if bit else 65}\)\s+= \?",rows[-1])):
            raise ValueError("different sidecar output or exit")
        return dict(receipt=bit, slot_ns=stamps, record_hex=record.hex(), decoder_pid=pid,
                    slot_bytes=len(record), answer_hex=model["answer_hex"], output_bytes=width, exit_code=0 if bit else 65)


class FixedSidecarSlotFixtureTest(unittest.TestCase):
    def test_real_and_dummy_fixed_width_record(self):
        root = Path(__file__).parent / "fixed-sidecar-slot-fixture"
        modules = []
        for case, bit in (("admitted",1),("refused",0)):
            with self.subTest(case=case):
                folder = root / case
                report = slot_capture(folder)
                self.assertEqual(report,json.loads((folder/"slot.json").read_bytes()))
                signed = json.loads((folder/"cover.json").read_bytes())
                self.assertEqual(report["slot_ns"],signed["sidecar_slot_ns"])
                self.assertEqual(report["receipt"],bit)
                self.assertEqual(signed["closed_source_reads"],[report["output_bytes"],0])
                self.assertTrue(signed["sender_exit_read_set"]["readable"])
                self.assertEqual(signed["owner_admission"]["decision_bytes"],1)
                modules.append(signed["signed_module"])
        self.assertEqual(len(set(modules)),2)
